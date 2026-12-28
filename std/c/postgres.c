/* The C side of std/postgres.tgn, which speaks the protocol in Tygin: only
 * what happens when a transaction is freed is here, as 'drop' of an extern
 * type is the one way to run something then.
 *
 * free(tx) has no connection to send ROLLBACK on. It leaves a mark, which the
 * connection looks at before its next statement. The mark is shared by the
 * connection and its transactions, which can be freed in any order and by
 * different tasks: it is counted, and all of it is atomic. No handle is ever
 * NULL.
 */
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
	int refs; /* the connection and its transactions */
	int lost; /* a transaction was freed while it was open */
} tgpg_mark;

typedef struct {
	tgpg_mark *mark;
	int open;
} tgpg_tx;

static void *tgpg_alloc(size_t n) {
	void *p = calloc(1, n);
	if (!p) {
		fputs("tygin: out of memory\n", stderr);
		exit(2);
	}
	return p;
}

void *tgpg_mark_new(void) {
	tgpg_mark *m = tgpg_alloc(sizeof *m);
	m->refs = 1;
	return m;
}
void tgpg_mark_free(void *p) {
	tgpg_mark *m = p;
	if (__atomic_sub_fetch(&m->refs, 1, __ATOMIC_ACQ_REL) == 0) free(m);
}
/* Was a transaction lost since the last call? */
bool tgpg_take_lost(void *p) { return __atomic_exchange_n(&((tgpg_mark *)p)->lost, 0, __ATOMIC_ACQ_REL); }

void *tgpg_tx_new(void *p) {
	tgpg_tx *t = tgpg_alloc(sizeof *t);
	t->mark = p;
	t->open = 1;
	__atomic_add_fetch(&t->mark->refs, 1, __ATOMIC_ACQ_REL);
	return t;
}
void tgpg_tx_done(void *p) { ((tgpg_tx *)p)->open = 0; }
void tgpg_tx_free(void *p) {
	tgpg_tx *t = p;
	if (t->open) __atomic_store_n(&t->mark->lost, 1, __ATOMIC_RELEASE);
	tgpg_mark_free(t->mark);
	free(t);
}
