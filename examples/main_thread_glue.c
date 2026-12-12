/* C side of examples/main_thread.tgn: a context that, like OpenGL's, is
   current on one thread only. */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

struct context { long uploads; };
static _Thread_local struct context *current;

void *tg_context_new(void) {
	struct context *c = calloc(1, sizeof *c);
	if (!c) abort();
	return current = c;
}

int tg_context_ok(void *c) { return current == c; }

int tg_upload(void *c, const float *verts, int64_t n) {
	if (current != c) return false; /* OpenGL would crash or do nothing */
	(void)verts;
	current->uploads += n;
	return true;
}

void tg_context_free(void *c) {
	if (current == c) current = NULL;
	free(c);
}
