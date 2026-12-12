/* C side of examples/ffi_buffers.tgn. A borrowed array that the extern
   fn names in 'writes' arrives without const: write data[0 .. len - 1]
   with values of the element type, and never free or keep it. */
#include <stdint.h>

/* 'int *w, int *h' of a C library: arrays of one element. */
void tg_image_size(int32_t *w, int64_t wn, int32_t *h, int64_t hn) {
	(void)wn, (void)hn;
	*w = 3;
	*h = 2;
}

void tg_image_read(uint8_t *px, int64_t n, int64_t w, int64_t h) {
	(void)w, (void)h;
	for (int64_t i = 0; i < n; i++) px[i] = i % 4 == 3 ? 255 : (uint8_t)(10 + i);
}

int64_t tg_model_indices(uint32_t *idx, int64_t n) {
	static const uint32_t quad[6] = {0, 1, 2, 2, 1, 3};
	int64_t k = n < 6 ? n : 6;
	for (int64_t i = 0; i < k; i++) idx[i] = quad[i];
	return k;
}

void tg_brighten(uint8_t *px, int64_t n, uint8_t by) {
	for (int64_t i = 0; i < n; i++) px[i] = px[i] > 255 - by ? 255 : (uint8_t)(px[i] + by);
}
