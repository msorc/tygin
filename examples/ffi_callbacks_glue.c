/* C side of examples/ffi_callbacks.tgn: the kind of API a game library
   has (small structs by value, float vectors, callbacks with a user data
   pointer). An extern struct crosses as a C struct with the same member
   types in the same order; a callback is a plain C function pointer. */
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct { float x, y; } vec2;               /* extern struct vec2 { x: f32, y: f32 } */
typedef struct { vec2 pos, vel; } body;            /* nested by value */
typedef struct { vec2 lo, hi; } rect;
typedef struct { uint8_t r, g, b, a; } color;      /* u8 fields */

/* One step of motion under gravity: a struct in, a struct out. */
body tg_body_step(body b, float dt) {
	b.vel.y -= 9.8f * dt;
	b.pos.x += b.vel.x * dt;
	b.pos.y += b.vel.y * dt;
	return b;
}

/* A borrowed struct is a const pointer. */
bool tg_rect_contains(const rect *r, vec2 p) {
	return r->lo.x <= p.x && p.x <= r->hi.x && r->lo.y <= p.y && p.y <= r->hi.y;
}

/* A borrowed array of structs is a pointer to the first and a length. */
vec2 tg_centroid(const vec2 *ps, int64_t n) {
	vec2 c = {0, 0};
	for (int64_t i = 0; i < n; i++) c.x += ps[i].x, c.y += ps[i].y;
	if (n > 0) c.x /= (float)n, c.y /= (float)n;
	return c;
}

color tg_mix(color a, color b) {
	return (color){(uint8_t)((a.r + b.r) / 2), (uint8_t)((a.g + b.g) / 2), (uint8_t)((a.b + b.b) / 2), 255};
}

/* A callback with a result: C folds an array with a Tygin function. */
int64_t tg_fold(const int64_t *a, int64_t n, int64_t (*f)(int64_t, int64_t), int64_t acc) {
	for (int64_t i = 0; i < n; i++) acc = f(acc, a[i]);
	return acc;
}

/* A callback that receives a struct and returns a bool (C's int). */
int64_t tg_count_inside(const vec2 *ps, int64_t n, int (*keep)(vec2)) {
	int64_t k = 0;
	for (int64_t i = 0; i < n; i++) k += keep(ps[i]) != 0;
	return k;
}

/* A score kept behind an opaque handle (an extern type in Tygin). */
typedef struct { int64_t total, presses; } score;
void *tg_score_new(void) { return calloc(1, sizeof(score)); }
void tg_score_free(void *s) { free(s); }
void tg_score_add(void *s, int64_t k) { ((score *)s)->total += k, ((score *)s)->presses++; }
int64_t tg_score_total(void *s) { return ((score *)s)->total; }
int64_t tg_score_presses(void *s) { return ((score *)s)->presses; }

/* An event loop: it replays a fixed list of key events, calling on_key
   with the user data pointer it was given, the way a window library
   calls its handlers. */
void tg_run_events(void *user, void (*on_key)(void *user, int32_t key, int down)) {
	static const int32_t keys[] = {32, 65, 65, 27};
	static const int downs[] = {1, 1, 0, 1};
	for (int i = 0; i < 4; i++) on_key(user, keys[i], downs[i]);
}

/* A callback over C floats: f32 crosses as float both ways. */
float tg_apply_f32(float (*f)(float), float x) { return f(f(x)); }
