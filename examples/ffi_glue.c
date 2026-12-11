/* C side of examples/ffi.tgn. Tygin passes int as int64_t, u8 as
   uint8_t (i32 as int32_t, ...), bool as bool, str as const char *, a
   text or an array as a pointer and a length, and an extern type as
   void *. */
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

/* floor(sqrt(x)), through libm (the program says link "m"). */
int64_t tg_isqrt(int64_t x) {
	int64_t r = (int64_t)sqrt((double)x);
	while (r > 0 && r * r > x) r--;
	while ((r + 1) * (r + 1) <= x) r++;
	return r;
}

/* A borrowed array: read it, never write or free it. */
int64_t tg_sum(const int64_t *a, int64_t n) {
	int64_t s = 0;
	for (int64_t i = 0; i < n; i++) s += a[i];
	return s;
}

/* An owned array: C now owns the buffer and frees it. */
int64_t tg_sum_free(int64_t *a, int64_t n) {
	int64_t s = tg_sum(a, n);
	free(a);
	return s;
}

/* A borrowed text: n bytes (and a NUL after them). */
int64_t tg_count_byte(const char *t, int64_t n, int64_t b) {
	int64_t k = 0;
	for (int64_t i = 0; i < n; i++) k += (unsigned char)t[i] == b;
	return k;
}

bool tg_is_even(int64_t x) { return x % 2 == 0; }

/* A borrowed array of floats: a contiguous buffer of doubles. */
double tg_dot(const double *a, int64_t n, const double *b, int64_t m) {
	double s = 0;
	for (int64_t i = 0; i < n && i < m; i++) s += a[i] * b[i];
	return s;
}

/* A borrowed arr(u8, n): a buffer of uint8_t. A u32 result is a
   uint32_t. CRC-32 (IEEE), bit by bit. */
uint32_t tg_crc32(const uint8_t *a, int64_t n) {
	uint32_t c = 0xFFFFFFFFu;
	for (int64_t i = 0; i < n; i++) {
		c ^= a[i];
		for (int k = 0; k < 8; k++) c = c & 1 ? (c >> 1) ^ 0xEDB88320u : c >> 1;
	}
	return c ^ 0xFFFFFFFFu;
}

/* An opaque handle: Tygin sees 'extern type counter'. */
struct counter { int64_t value; };

void *tg_counter_new(int64_t start) {
	struct counter *c = malloc(sizeof *c);
	if (!c) abort();
	c->value = start;
	return c;
}

void tg_counter_add(void *c, int64_t k) { ((struct counter *)c)->value += k; }

int64_t tg_counter_get(void *c) { return ((struct counter *)c)->value; }

/* The drop function: free(c) in Tygin calls it. */
void tg_counter_free(void *c) { free(c); }

/* Takes the handle by value: uses it up. */
int64_t tg_counter_finish(void *c) {
	int64_t v = tg_counter_get(c);
	free(c);
	return v;
}
