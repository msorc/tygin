package main

import (
	"bytes"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"
	"time"
)

// inheriting is the command bin with files as descriptors 3, 4, ..., passed
// as systemd does. The shell is there because only the process itself knows
// its number.
func inheriting(bin, pid string, files ...*os.File) *exec.Cmd {
	c := exec.Command("sh", "-c", `LISTEN_PID=`+pid+` LISTEN_FDS=$1 exec "$0"`, bin, string(rune('0'+len(files))))
	c.ExtraFiles = files
	return c
}

func inheritTools(t *testing.T) {
	t.Helper()
	if runtime.GOOS == "windows" {
		t.Skip("no sockets there")
	}
	for _, tool := range []string{"z3", "cc", "sh"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skip("needs ", tool)
		}
	}
}

func fileOf(t *testing.T, s interface{ File() (*os.File, error) }) *os.File {
	t.Helper()
	f, err := s.File()
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { f.Close() })
	return f
}

// Each call takes the next socket, and what is no listener is an error.
func TestListenInherited(t *testing.T) {
	inheritTools(t)
	for name, src := range map[string]string{"plain": "", "tasks": "fn nothing() {}\n"} {
		main := `fn main() {
  let next = |i: int| match listen_inherited() {
    Listening(l) => { println(f"{i}: port {local_port(l)}"); close_listener(l); }
    ListenFailed(code) => println(f"{i}: {code}"),
  };
  for i in 1..6 { next(i); }
}
`
		if name == "tasks" {
			main = strings.Replace(main, "fn main() {\n", "fn main() {\n  spawn nothing();\n", 1)
		}
		bin := buildTgn(t, auditSrc(t, src+main), "-O1")
		tcp, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		defer tcp.Close()
		unix, err := net.Listen("unix", filepath.Join(t.TempDir(), "s"))
		if err != nil {
			t.Fatal(err)
		}
		defer unix.Close()
		udp, err := net.ListenPacket("udp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		defer udp.Close()
		conn, err := net.Dial("tcp", tcp.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		defer conn.Close()
		files := []*os.File{fileOf(t, tcp.(*net.TCPListener)), fileOf(t, unix.(*net.UnixListener)), fileOf(t, udp.(*net.UDPConn)), fileOf(t, conn.(*net.TCPConn))}
		run := func(pid string) []string {
			out, err := inheriting(bin, pid, files...).CombinedOutput()
			if err != nil {
				t.Fatalf("%s: %v\n%s", name, err, out)
			}
			return strings.Fields(strings.ReplaceAll(string(out), ": ", ":"))
		}
		_, port, _ := net.SplitHostPort(tcp.Addr().String())
		got := strings.Join(run("$$"), " ")
		if want := regexp.MustCompile("^1:port " + port + ` 2:port 0 3:(\d+) 4:(\d+) 5:2$`).FindStringSubmatch(got); want == nil || want[1] == "2" || want[2] == "2" {
			t.Errorf("%s: %q, want 1:port %s 2:port 0, two errors that are not 2, and 5:2", name, got, port)
		}
		if got := strings.Join(run("1"), " "); got != "1:2 2:2 3:2 4:2 5:2" {
			t.Errorf("%s: sockets of another process: %q", name, got)
		}
	}
}

// A client that comes while the service is down is answered by the next
// process: the socket is open all the time.
func TestRestartKeepsClients(t *testing.T) {
	inheritTools(t)
	bin := buildTgn(t, auditSrc(t, `import "std/http"
import "std/http_server"

fn answer(r: &http_request) -> result[http_response, http_error] =
  if text_eq(r.path, "/stop") {
    abort("asked to")
  } else {
    Ok(http_text(200, f"{process_id()}"))
  }

fn main() {
  match listen_inherited() {
    ListenFailed(code) => println(f"no socket was passed ({code})"),
    Listening(l) => http_run(l, http_options_new(), answer),
  }
}
`), "-O1")
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	sock := fileOf(t, l.(*net.TCPListener))
	client := &http.Client{Timeout: 20 * time.Second, Transport: &http.Transport{DisableKeepAlives: true}}
	get := func(path string) (string, error) {
		r, err := client.Get("http://" + l.Addr().String() + path)
		if err != nil {
			return "", err
		}
		defer r.Body.Close()
		b, err := io.ReadAll(r.Body)
		return string(b), err
	}
	start := func() (*exec.Cmd, *bytes.Buffer) {
		c := inheriting(bin, "$$", sock)
		var errs bytes.Buffer
		c.Stderr = &errs
		if err := c.Start(); err != nil {
			t.Fatal(err)
		}
		return c, &errs
	}

	first, errs := start()
	a, err := get("/")
	if err != nil {
		t.Fatal(err)
	}
	if _, err := get("/stop"); err == nil {
		t.Error("the request that stops the service was answered")
	}
	first.Wait()
	if !strings.Contains(errs.String(), "asked to") {
		t.Errorf("the first process ended with %q", errs)
	}

	type answer struct {
		body string
		err  error
	}
	waiting := make(chan answer, 3)
	for range cap(waiting) {
		go func() {
			b, err := get("/")
			waiting <- answer{b, err}
		}()
	}
	select {
	case r := <-waiting:
		t.Fatalf("answered with no process there: %+v", r)
	case <-time.After(300 * time.Millisecond):
	}
	second, _ := start()
	defer second.Wait()
	defer second.Process.Kill()
	for range cap(waiting) {
		if r := <-waiting; r.err != nil || r.body == "" || r.body == a {
			t.Errorf("a client that waited got %+v (the first process was %s)", r, a)
		}
	}
}
