package cgen

import (
	"fmt"

	"github.com/msorc/tygin/internal/syntax"
)

// Clocks and randomness. The random state is one atomic 64-bit counter
// hashed by splitmix64, so tasks on any worker can draw from it; it is
// seeded from the OS on first use, or by seed_random.

var stdBuiltins = map[string]bool{
	"now_ms": true, "now_ns": true, "wall_time_s": true, "random_int": true, "random_float": true, "seed_random": true,
	"abort": true, "todo": true, "exit": true,
	"file_info": true, "file_exists": true, "file_perms": true, "chmod": true,
}

func (g *gen) stdCall(e *syntax.CallE, args []string) string {
	if stopsProgram[e.Name] {
		return g.stopCall(e, args) // gradual.go
	}
	g.std = true
	switch e.Name {
	case "now_ms":
		return "tl_now_ms()"
	case "now_ns":
		return "tl_now_ns()"
	case "wall_time_s":
		return "((int64_t)time(NULL))"
	}
	switch e.Name {
	case "file_info":
		g.text = true
		g.counter++
		n := g.counter
		return fmt.Sprintf("({ int64_t sz_%d, kd_%d, mt_%d; int e_%d = tl_file_info(%s, &sz_%d, &kd_%d, &mt_%d); "+
			"e_%d ? %s : %s; })", n, n, n, n, g.cstr(e.Args[0], args[0]), n, n, n, n,
			g.variant("file_stat", "InfoFailed", fmt.Sprintf("(int64_t)e_%d", n)),
			g.variant("file_stat", "Info", fmt.Sprintf("sz_%d", n),
				fmt.Sprintf("(kd_%d == 0 ? %s : kd_%d == 1 ? %s : %s)", n, g.variant("file_kind", "RegularFile"), n,
					g.variant("file_kind", "Directory"), g.variant("file_kind", "OtherFile")),
				fmt.Sprintf("mt_%d", n)))
	case "file_perms":
		g.text = true
		g.counter++
		n := g.counter
		return fmt.Sprintf("({ int64_t md_%d, ui_%d, gi_%d; int e_%d = tl_file_perms(%s, &md_%d, &ui_%d, &gi_%d); e_%d ? %s : %s; })",
			n, n, n, n, g.cstr(e.Args[0], args[0]), n, n, n, n,
			g.variant("perms", "PermsFailed", fmt.Sprintf("(int64_t)e_%d", n)),
			g.variant("perms", "Perms", fmt.Sprintf("md_%d", n), fmt.Sprintf("ui_%d", n), fmt.Sprintf("gi_%d", n)))
	case "chmod":
		g.text = true
		return fmt.Sprintf("(chmod(%s, (mode_t)(%s)) == 0)", g.cstr(e.Args[0], args[0]), args[1])
	case "file_exists":
		g.text = true
		return fmt.Sprintf("(access(%s, F_OK) == 0)", g.cstr(e.Args[0], args[0]))
	}
	return fmt.Sprintf("tl_%s(%s)", e.Name, joinArgs(args))
}

func (g *gen) stdSupport() string {
	if !g.std {
		return ""
	}
	return stdC
}

const stdC = `
#include <stdatomic.h>
#ifdef _WIN32` + winInfo + `#define tl_file_perms(...) ENOSYS
#define chmod(...) (-1)
#else
#include <sys/stat.h>
/* stat(2): 0 and size, kind (0 regular, 1 directory, 2 other), mtime in
   Unix seconds; or the errno. */
static int tl_file_info(const char *path, int64_t *size, int64_t *kind, int64_t *mtime) {
	struct stat st;
	if (stat(path, &st) != 0) return errno ? errno : EIO;
	*size = (int64_t)st.st_size;
	*kind = S_ISREG(st.st_mode) ? 0 : S_ISDIR(st.st_mode) ? 1 : 2;
	*mtime = (int64_t)st.st_mtime;
	return 0;
}
/* stat(2): 0 and the permission bits (07777), owner and group; or the errno. */
static int tl_file_perms(const char *path, int64_t *mode, int64_t *uid, int64_t *gid) {
	struct stat st;
	if (stat(path, &st) != 0) return errno ? errno : EIO;
	*mode = (int64_t)(st.st_mode & 07777);
	*uid = (int64_t)st.st_uid;
	*gid = (int64_t)st.st_gid;
	return 0;
}
#endif
static int64_t tl_now_ms(void) {
	struct timespec ts;
	clock_gettime(CLOCK_MONOTONIC, &ts);
	return (int64_t)ts.tv_sec * 1000 + ts.tv_nsec / 1000000;
}
static int64_t tl_now_ns(void) { /* 2^63 ns are 292 years */
	struct timespec ts;
	clock_gettime(CLOCK_MONOTONIC, &ts);
	return (int64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
static _Atomic uint64_t tl_rng_state;
static atomic_int tl_rng_seeded; /* 0 no, 2 being seeded, 1 yes */
static uint64_t tl_rng_os_seed(void) {
	uint64_t s = 0;
#ifdef _WIN32
	unsigned a = 0, b = 0;
	if (rand_s(&a) == 0 && rand_s(&b) == 0) s = (uint64_t)a << 32 | b;
#else
	FILE *f = fopen("/dev/urandom", "rb");
	if (f) {
		if (fread(&s, sizeof s, 1, f) != 1) s = 0;
		fclose(f);
	}
#endif
	if (!s) {
		struct timespec ts;
		clock_gettime(CLOCK_REALTIME, &ts);
		s = (uint64_t)ts.tv_nsec * 0x9e3779b97f4a7c15ULL ^ (uint64_t)ts.tv_sec;
	}
	return s;
}
static tl_unit tl_seed_random(int64_t s) {
	atomic_store(&tl_rng_state, (uint64_t)s);
	atomic_store(&tl_rng_seeded, 1);
	return 0;
}
static uint64_t tl_rng_next(void) {
	while (atomic_load(&tl_rng_seeded) != 1) {
		int exp = 0;
		if (atomic_compare_exchange_strong(&tl_rng_seeded, &exp, 2)) {
			atomic_store(&tl_rng_state, tl_rng_os_seed());
			atomic_store(&tl_rng_seeded, 1);
		}
	}
	uint64_t z = atomic_fetch_add(&tl_rng_state, 0x9e3779b97f4a7c15ULL) + 0x9e3779b97f4a7c15ULL;
	z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
	z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
	return z ^ (z >> 31);
}
/* Uniform in [lo, hi), lo < hi proved: rejection sampling. */
static int64_t tl_random_int(int64_t lo, int64_t hi) {
	uint64_t span = (uint64_t)hi - (uint64_t)lo;
	uint64_t min = (0 - span) % span, r;
	do r = tl_rng_next(); while (r < min);
	return (int64_t)((uint64_t)lo + r % span);
}
static double tl_random_float(void) { return (double)(tl_rng_next() >> 11) * (1.0 / 9007199254740992.0); }
`
