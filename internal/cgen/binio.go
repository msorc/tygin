package cgen

import (
	"fmt"

	"github.com/msorc/tygin/internal/syntax"
)

// Binary files (check/binio.go): bytes between a tl_file (text.go) and
// the buffer of an arr(u8), and positions. Writes go through the file's
// write buffer like a text's; a read of 4 KiB or more goes straight into
// the array, a smaller one through the read buffer, so a program that
// reads a file number by number does not make a system call for each.

// binBuiltins are the built-ins compiled by binCall.
var binBuiltins = map[string]bool{
	"write_bytes": true, "read_bytes": true, "seek_file": true, "file_pos": true, "file_size": true,
	"lock_file": true, "try_lock_file": true, "unlock_file": true,
}

// binSupport is the C code for them, or "" if the program uses none (it
// follows textC).
func (g *gen) binSupport() string {
	if !g.bin {
		return ""
	}
	return binC
}

func (g *gen) binCall(e *syntax.CallE, args []string) string {
	g.text, g.bin = true, true
	g.counter++
	n := g.counter
	switch e.Name {
	case "write_bytes":
		arr := fmt.Sprintf("({ %s a_%d = %s; ", g.ctype(e.Args[1].Info().RT), n, args[1])
		if len(e.Args) == 2 {
			return arr + fmt.Sprintf("tl_write_bytes(%s, a_%d.data, a_%d.len); })", args[0], n, n)
		}
		return arr + fmt.Sprintf("int64_t i_%d = %s; int64_t j_%d = %s; tl_write_bytes(%s, a_%d.data + i_%d, j_%d - i_%d); })",
			n, args[2], n, args[3], args[0], n, n, n, n)
	case "read_bytes":
		return fmt.Sprintf("({ %s a_%d = %s; int64_t i_%d = %s; int64_t j_%d = %s; int64_t k_%d; "+
			"int e_%d = tl_read_bytes(%s, a_%d.data + i_%d, j_%d - i_%d, &k_%d); e_%d ? %s : k_%d ? %s : %s; })",
			g.ctype(e.Args[1].Info().RT), n, args[1], n, args[2], n, args[3], n,
			n, args[0], n, n, n, n, n,
			n, g.variant("bytes_read", "ReadFailed", fmt.Sprintf("(int64_t)e_%d", n)),
			n, g.variant("bytes_read", "ReadSome", fmt.Sprintf("k_%d", n)), g.variant("bytes_read", "ReadEnd"))
	case "lock_file", "try_lock_file":
		wait := 1
		if e.Name == "try_lock_file" {
			wait = 0
		}
		return fmt.Sprintf("tl_lock_file(%s, %s, %d)", args[0], args[1], wait)
	}
	return fmt.Sprintf("tl_%s(%s)", e.Name, joinArgs(args))
}

const binC = `
/* ---- binary files ---- */
#ifndef _WIN32
#include <sys/stat.h>
#include <sys/file.h>
#endif
/* flock(2) on f: shared or exclusive. A blocking flock would hold up the
   worker, so with tasks the lock is tried without blocking and the task
   sleeps between tries (1 ms, doubling up to 50 ms), letting the worker
   run others; without tasks flock waits. Read-ahead is given back first,
   so what is read under the lock is read after it was taken. */
static bool tl_lock_file(tl_file *f, bool ex, int wait) {
	tl_file_unread(f);
	int op = ex ? LOCK_EX : LOCK_SH;
#ifndef TL_TASKS
	if (wait) {
		while (flock(f->fd, op) != 0)
			if (errno != EINTR) return false;
		return true;
	}
#endif
	int64_t ms = 1;
	for (;;) {
		if (flock(f->fd, op | LOCK_NB) == 0) return true;
		if (errno == EINTR) continue;
		if (!wait || errno != EWOULDBLOCK) return false;
		tl_sleep_ms(ms);
		if (ms < 50) ms *= 2;
	}
}
/* Writes the buffer out, so other holders see it, then releases the lock. */
static bool tl_unlock_file(tl_file *f) {
	bool ok = tl_flush(f);
	while (flock(f->fd, LOCK_UN) != 0)
		if (errno != EINTR) return false;
	return ok;
}
/* One read into p[0..n), n >= 1: 0 with *got bytes (0 at the end), or an
   errno. Bytes already in f's buffer come first. */
static int tl_read_bytes(tl_file *f, uint8_t *p, int64_t n, int64_t *got) {
	*got = 0;
	if (f->start >= f->end) {
		if (f->eof) return f->rerr;
		if (n < (int64_t)sizeof f->buf) {
			if (!tl_file_fill(f)) return f->rerr;
		} else {
			size_t want = n < ((int64_t)1 << 30) ? (size_t)n : (size_t)1 << 30;
			tl_file_reading(f);
#ifdef TL_TLS
			if (f->ssl) {
				long r = tl_tls_read(f, p, (long)want, INT64_MAX);
				if (r > 0) *got = r;
				else f->eof = 1;
				return f->rerr;
			}
#endif
			for (;;) {
				ssize_t r = read(f->fd, p, want);
				if (r > 0) {
					*got = r;
					return 0;
				}
				if (r < 0 && errno == EINTR) continue;
				if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
					TL_WAIT_FD(f->fd, POLLIN);
					continue;
				}
				if (r < 0) f->rerr = errno ? errno : EIO;
				f->eof = 1;
				return f->rerr;
			}
		}
	}
	int64_t k = f->end - f->start;
	if (k > n) k = n;
	memcpy(p, f->buf + f->start, (size_t)k);
	f->start += (long)k;
	*got = k;
	return 0;
}
/* Moves f to byte pos. What was written goes out first, at the old
   place; what was read ahead is dropped. After false f is where it was. */
static bool tl_seek_file(tl_file *f, int64_t pos) {
	if (!tl_flush(f) || (int64_t)(off_t)pos != pos || lseek(f->fd, (off_t)pos, SEEK_SET) < 0) return false;
	f->start = f->end = 0, f->eof = 0, f->rerr = 0;
	return true;
}
/* Where the next read or write of f happens, or -1 (a pipe). */
static int64_t tl_file_pos(tl_file *f) {
	off_t at = lseek(f->fd, 0, SEEK_CUR);
	return at < 0 ? -1 : (int64_t)at - (f->end - f->start) + f->wlen;
}
/* The size of a regular file, bytes still in f's buffer included, or -1. */
static int64_t tl_file_size(tl_file *f) {
#ifdef _WIN32
	LARGE_INTEGER li;
	if (GetFileType(tl_win_handle(f->fd)) != FILE_TYPE_DISK || !GetFileSizeEx(tl_win_handle(f->fd), &li)) return -1;
	int64_t size = li.QuadPart;
#else
	struct stat st;
	if (fstat(f->fd, &st) != 0 || !S_ISREG(st.st_mode)) return -1;
	int64_t size = (int64_t)st.st_size;
#endif
	int64_t end = f->wlen > 0 ? tl_file_pos(f) : 0;
	return end > size ? end : size;
}
`
