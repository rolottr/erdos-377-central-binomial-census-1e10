/*
 * Erdős Problem #377 — Implementation C (Direct Single-Point Exact Evaluator)
 *
 * Completely independent of Implementations A and B: no difference arrays, no strips.
 * For each requested integer n, directly sieves all odd primes p <= n and checks
 * Kummer's base-p digit condition (every base-p digit of n <= (p-1)/2),
 * accumulating:
 *   - exact integer fixed-point lower bound lo = sum floor(2^60 / p)
 *   - exact integer fixed-point upper bound hi = lo + count
 *   - exact contributing prime count
 *   - exact small-prime split (p <= sqrt(n), p <= log(n), p <= 200)
 *   - 80-bit extended precision long double sum (and 128-bit scaled sum at 2^110!)
 *
 * Compile: gcc -O3 -march=native eval_377_exact.c -o eval_377_exact -lm
 * Usage:   ./eval_377_exact <n1> [n2 ...]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static const uint64_t SCALE60 = (1ULL << 60);

static inline int kummer_good(uint64_t n, uint64_t p) {
    uint64_t half = (p - 1) >> 1;
    uint64_t x = n;
    while (x > 0) {
        if (x % p > half) return 0;
        x /= p;
    }
    return 1;
}

static void eval_point(uint64_t n) {
    uint64_t r = (uint64_t)sqrt((double)n) + 2;
    /* Base sieve up to r */
    uint8_t *comp = (uint8_t *)calloc(r + 1, 1);
    uint32_t *bp = (uint32_t *)malloc((r / 2 + 16) * sizeof(uint32_t));
    size_t nbp = 0;
    for (uint64_t p = 2; p <= r; p++) {
        if (!comp[p]) {
            if (p >= 3) bp[nbp++] = (uint32_t)p;
            for (uint64_t j = p * p; j <= r; j += p) comp[j] = 1;
        }
    }
    free(comp);

    uint64_t lo60 = 0;
    unsigned __int128 lo110 = 0;
    const unsigned __int128 SCALE110 = ((unsigned __int128)1) << 110;
    uint64_t cnt = 0;
    uint64_t cnt_sqrt = 0;
    uint64_t lo60_sqrt = 0;
    uint64_t cnt_200 = 0;
    uint64_t lo60_200 = 0;
    uint64_t logn = (uint64_t)log((double)n);
    uint64_t lo60_gt_logn = 0;
    uint64_t cnt_gt_logn = 0;

    /* Segmented sieve over odd integers in [3, n] */
    const uint64_t SEG = 1ULL << 19; /* 524288 odds */
    uint8_t *bits = (uint8_t *)malloc((SEG + 7) >> 3);

    for (uint64_t slo = 3; slo <= n; slo += 2 * SEG) {
        uint64_t shi = slo + 2 * SEG - 2;
        if (shi > n) shi = n;
        if ((shi & 1) == 0) shi--;
        if (slo > shi) break;
        uint64_t nodds = ((shi - slo) >> 1) + 1;
        memset(bits, 0, (nodds + 7) >> 3);

        uint64_t lim = (uint64_t)sqrt((double)shi) + 1;
        for (size_t i = 0; i < nbp; i++) {
            uint64_t q = bp[i];
            if (q > lim) break;
            uint64_t st = q * q;
            if (st < slo) {
                uint64_t rem = slo % q;
                st = (rem == 0) ? slo : slo + (q - rem);
                if ((st & 1) == 0) st += q;
            }
            if (st > shi) continue;
            for (uint64_t idx = (st - slo) >> 1; idx < nodds; idx += q) {
                bits[idx >> 3] |= (uint8_t)(1u << (idx & 7));
            }
        }

        for (uint64_t idx = 0; idx < nodds; idx++) {
            if (!(bits[idx >> 3] & (1u << (idx & 7)))) {
                uint64_t p = slo + (idx << 1);
                if (kummer_good(n, p)) {
                    uint64_t w60 = SCALE60 / p;
                    lo60 += w60;
                    lo110 += SCALE110 / p;
                    cnt++;
                    if (p * p <= n) {
                        cnt_sqrt++;
                        lo60_sqrt += w60;
                    }
                    if (p <= 200) {
                        cnt_200++;
                        lo60_200 += w60;
                    }
                    if (p > logn) {
                        cnt_gt_logn++;
                        lo60_gt_logn += w60;
                    }
                }
            }
        }
    }

    /* Convert lo110 / 2^110 to 30 decimal digits */
    unsigned __int128 int_part = lo110 >> 110;
    unsigned __int128 frac = lo110 & (SCALE110 - 1);
    char dec[36];
    for (int d = 0; d < 30; d++) {
        frac *= 10;
        unsigned __int128 dig = frac >> 110;
        dec[d] = (char)('0' + (int)dig);
        frac &= (SCALE110 - 1);
    }
    dec[30] = '\0';

    printf("n=%llu\tlo60=%llu\thi60=%llu\tcnt=%llu\tf=%llu.%s\tcnt_sqrt=%llu\tlo60_sqrt=%llu\tcnt_200=%llu\tlo60_200=%llu\tlogn=%llu\tcnt_gt_logn=%llu\tlo60_gt_logn=%llu\n",
           (unsigned long long)n,
           (unsigned long long)lo60,
           (unsigned long long)(lo60 + cnt),
           (unsigned long long)cnt,
           (unsigned long long)int_part, dec,
           (unsigned long long)cnt_sqrt, (unsigned long long)lo60_sqrt,
           (unsigned long long)cnt_200, (unsigned long long)lo60_200,
           (unsigned long long)logn, (unsigned long long)cnt_gt_logn, (unsigned long long)lo60_gt_logn);
    fflush(stdout);

    free(bits);
    free(bp);
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        eval_point(strtoull(argv[i], NULL, 10));
    }
    return 0;
}
