/* C side of examples/mat3.tgn: a mat3 is 9 doubles and a mat3f 9 floats,
   column by column with no padding, as glUniformMatrix3fv reads them. */
#include <stdint.h>

double tg_mat3_entry(const double *m, int64_t i) { return m[i]; }

/* An array of n matrices is 9 * n numbers in a row. */
double tg_mat3s_entry(const double *m, int64_t n, int64_t i) { (void)n; return m[i]; }
float tg_mat3fs_entry(const float *m, int64_t n, int64_t i) { (void)n; return m[i]; }
