/* Direct check of "no delay": for every odd n in [3, N) the first descent below n (odd steps, j_A)
   occurs exactly at the first j with 2^{V_j} > 3^j (j_T).  V_j = total number of halvings in the
   first j odd-to-odd steps.  2^V > 3^j is tested as V > j*log2(3) in long double; the smallest
   relative gap at the sizes used is >1e-6, far above the rounding error (~1e-15).
   Build: gcc -O2 -fopenmp -o no_delay_check no_delay_check.c   Run: ./no_delay_check 1050000000 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
    unsigned long long N = argc > 1 ? strtoull(argv[1], 0, 10) : 3000000ULL;
    const long double L = 1.58496250072115618145373894394781L;
    unsigned long long bad = 0, maxj = 0, maxn = 0;
    #pragma omp parallel for schedule(dynamic, 1<<20) reduction(+:bad)
    for (long long n = 3; n < (long long)N; n += 2) {
        uint64_t m = (uint64_t)n; int V = 0, j = 0, jT = 0;
        for (;;) {
            uint64_t t = 3*m + 1; int v = __builtin_ctzll(t);
            m = t >> v; V += v; j++;
            if (!jT && (long double)V > j * L) jT = j;
            if (m < (uint64_t)n) break;
        }
        if (jT != j) { bad++; printf("DIFF n=%lld jT=%d jA=%d\n", n, jT, j); }
        if (j > (long long)maxj) {
            #pragma omp critical
            { if (j > (long long)maxj) { maxj = j; maxn = n; } }
        }
    }
    printf("checked odd n in [3,%llu): differences = %llu; largest j_A = %llu (n=%llu)\n", N, bad, maxj, maxn);
    return 0;
}
