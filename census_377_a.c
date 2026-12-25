/*
 * Erdős Problem #377 — Implementation A (q-indexed segmented difference-array sweep)
 *
 * Computes exact 64-bit integer-scaled interval bounds for
 *     f(n) = sum_{p <= n, p does not divide C(2n, n)} 1/p
 * over 1 <= n <= N using Kummer's base-p carry criterion:
 *     p | C(2n, n)  iff  p = 2, or some base-p digit of n is > (p-1)/2.
 *
 * Exact difference identity for every odd prime p >= 3:
 *     p enters f(n) at n = m*p         for each base-p good integer m >= 1,
 *     p exits  f(n) at n = m*p+(p+1)/2 for each base-p good integer m >= 1.
 *
 * Integer scaling S = 2^60:
 *     w_lo(p) = floor(2^60 / p), so
 *     sum w_lo(p) <= 2^60 * f(n) <= sum w_lo(p) + pi(n)
 * (since p >= 3 never divides 2^60, 0 < 2^60/p - w_lo(p) < 1).
 *
 * Compile: gcc -O3 -march=native -fopenmp census_377_a.c -o census_377_a -lm
 * Usage:   ./census_377_a <N> [strip_width] [cand_thresh_fp] [out_prefix]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <omp.h>

static const uint64_t SCALE = (1ULL << 60);

/* Basic prime sieve up to limit, returns array of odd primes >= 3 */
static uint32_t *sieve_odd_primes(uint64_t limit, size_t *out_count) {
    if (limit < 3) { *out_count = 0; return NULL; }
    size_t half = (size_t)((limit - 1) / 2); /* index i represents 2*i + 3 */
    uint8_t *is_comp = (uint8_t *)calloc((half + 8) >> 3, 1);
    if (!is_comp) { fprintf(stderr, "OOM sieve_odd_primes\n"); exit(1); }
    uint64_t r = (uint64_t)sqrt((double)limit) + 1;
    for (uint64_t p = 3; p <= r; p += 2) {
        size_t idx = (size_t)((p - 3) >> 1);
        if (!(is_comp[idx >> 3] & (1u << (idx & 7)))) {
            uint64_t start = (p * p - 3) >> 1;
            for (uint64_t j = start; j < half; j += p) {
                is_comp[j >> 3] |= (uint8_t)(1u << (j & 7));
            }
        }
    }
    size_t cnt = 0;
    for (size_t i = 0; i < half; i++) {
        if (!(is_comp[i >> 3] & (1u << (i & 7)))) cnt++;
    }
    uint32_t *primes = (uint32_t *)malloc(cnt * sizeof(uint32_t));
    if (!primes) { fprintf(stderr, "OOM primes\n"); exit(1); }
    size_t k = 0;
    for (size_t i = 0; i < half; i++) {
        if (!(is_comp[i >> 3] & (1u << (i & 7)))) {
            primes[k++] = (uint32_t)(2 * i + 3);
        }
    }
    free(is_comp);
    *out_count = cnt;
    return primes;
}

/* First integer m >= m0 whose base-p digits are all <= half = (p-1)/2 */
static uint64_t first_good(uint64_t m0, uint64_t p, uint64_t half) {
    if (m0 == 0) return 0;
    uint64_t digs[64];
    int len = 0;
    uint64_t tmp = m0;
    while (tmp > 0) {
        digs[len++] = tmp % p;
        tmp /= p;
    }
    digs[len] = 0;
    int bad = -1;
    for (int i = len - 1; i >= 0; i--) {
        if (digs[i] > half) { bad = i; break; }
    }
    if (bad < 0) return m0;
    for (int i = 0; i <= bad; i++) digs[i] = 0;
    int pos = bad + 1;
    while (1) {
        digs[pos]++;
        if (pos == len) { len++; digs[len] = 0; }
        if (digs[pos] <= half) break;
        digs[pos] = 0;
        pos++;
    }
    uint64_t res = 0;
    for (int i = len - 1; i >= 0; i--) res = res * p + digs[i];
    return res;
}

static inline uint64_t next_good(uint64_t m, uint64_t p, uint64_t half) {
    uint64_t base = 1;
    uint64_t q = m;
    while (1) {
        uint64_t d = q % p;
        if (d < half) return m + base;
        m -= d * base;
        q /= p;
        base *= p;
    }
}

/* Lower bound in sorted uint32_t array */
static size_t lower_bound_u32(const uint32_t *arr, size_t n, uint64_t val) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if ((uint64_t)arr[mid] < val) lo = mid + 1;
        else hi = mid;
    }
    return lo;
}

typedef struct {
    uint64_t n;
    int64_t score;
} Peak;

#define TOP_K 64
typedef struct {
    Peak arr[TOP_K];
    int count;
} TopList;

static void top_insert(TopList *tl, uint64_t n, int64_t score) {
    if (tl->count == TOP_K && score <= tl->arr[TOP_K - 1].score) return;
    int pos = tl->count < TOP_K ? tl->count++ : TOP_K - 1;
    while (pos > 0 && score > tl->arr[pos - 1].score) {
        tl->arr[pos] = tl->arr[pos - 1];
        pos--;
    }
    tl->arr[pos].n = n;
    tl->arr[pos].score = score;
}

/* Segmented prime sieve for odd primes in [lo, hi] (lo >= 3, hi <= 10^11) */
typedef struct {
    uint64_t lo, hi; /* inclusive range of primes */
    uint64_t q;      /* quotient */
    int is_exit;     /* 0 = entry at q*p, 1 = exit at q*p + (p+1)/2 */
} PrimeJob;

static void process_prime_range_sieve(
    uint64_t p_lo, uint64_t p_hi,
    const uint32_t *base_primes, size_t n_base,
    uint64_t L, uint64_t R, uint64_t q, int is_exit,
    int64_t *diff
) {
    if (p_lo > p_hi) return;
    if ((p_lo & 1) == 0) p_lo++;
    if ((p_hi & 1) == 0) p_hi--;
    if (p_lo > p_hi) return;

    const uint64_t SEG_ODDS = 1ULL << 19; /* 524288 odds = 64 KB bitset (fits in L2) */
    uint8_t *bits = (uint8_t *)malloc((SEG_ODDS + 7) >> 3);
    if (!bits) { fprintf(stderr, "OOM seg bits\n"); exit(1); }

    for (uint64_t seg_lo = p_lo; seg_lo <= p_hi; seg_lo += 2 * SEG_ODDS) {
        uint64_t seg_hi = seg_lo + 2 * SEG_ODDS - 2;
        if (seg_hi > p_hi) seg_hi = p_hi;
        uint64_t n_odds = ((seg_hi - seg_lo) >> 1) + 1;
        memset(bits, 0, (n_odds + 7) >> 3);

        uint64_t r = (uint64_t)sqrt((double)seg_hi) + 1;
        for (size_t i = 0; i < n_base; i++) {
            uint64_t bp = base_primes[i];
            if (bp > r) break;
            uint64_t start = bp * bp;
            if (start < seg_lo) {
                uint64_t rem = seg_lo % bp;
                start = rem == 0 ? seg_lo : seg_lo + (bp - rem);
                if ((start & 1) == 0) start += bp;
            }
            if (start > seg_hi) continue;
            uint64_t idx = (start - seg_lo) >> 1;
            for (; idx < n_odds; idx += bp) {
                bits[idx >> 3] |= (uint8_t)(1u << (idx & 7));
            }
        }

        if (!is_exit) {
            for (uint64_t idx = 0; idx < n_odds; idx++) {
                if (!(bits[idx >> 3] & (1u << (idx & 7)))) {
                    uint64_t p = seg_lo + (idx << 1);
                    uint64_t pos = q * p;
                    if (pos >= L && pos < R) {
                        int64_t w = (int64_t)(SCALE / p);
                        __atomic_fetch_add(&diff[pos - L], w, __ATOMIC_RELAXED);
                    }
                }
            }
        } else {
            for (uint64_t idx = 0; idx < n_odds; idx++) {
                if (!(bits[idx >> 3] & (1u << (idx & 7)))) {
                    uint64_t p = seg_lo + (idx << 1);
                    uint64_t pos = q * p + ((p + 1) >> 1);
                    if (pos >= L && pos < R) {
                        int64_t w = (int64_t)(SCALE / p);
                        __atomic_fetch_sub(&diff[pos - L], w, __ATOMIC_RELAXED);
                    }
                }
            }
        }
    }
    free(bits);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <N> [strip_width] [cand_thresh_fp] [out_prefix]\n", argv[0]);
        return 1;
    }
    uint64_t N = strtoull(argv[1], NULL, 10);
    uint64_t W = (argc >= 3) ? strtoull(argv[2], NULL, 10) : 250000000ULL;
    if (W > N) W = N;
    /* Default candidate threshold: 1.14 * 2^60 */
    int64_t cand_thresh = (argc >= 4) ? strtoll(argv[3], NULL, 10) : (int64_t)(1.14 * (double)SCALE);
    const char *out_prefix = (argc >= 5) ? argv[4] : "out_377_a";

    double t0 = omp_get_wtime();

    /* Small/medium prime cutoff:
     * For p >= P_SIMPLE where (p-1)/2 >= N/p  (i.e. p*(p-1) >= 2*N),
     * EVERY 1 <= q <= N/p is automatically base-p good!
     */
    uint64_t P_SIMPLE = (uint64_t)sqrt(2.0 * (double)N) + 10;
    uint64_t P_CACHE = 400000000ULL; /* cache primes up to 4e8 (~85 MB uint32_t) */
    if (P_CACHE > N) P_CACHE = N;
    if (P_CACHE < P_SIMPLE) P_CACHE = P_SIMPLE;

    size_t n_cached = 0;
    uint32_t *cached_primes = sieve_odd_primes(P_CACHE, &n_cached);
    /* base primes up to sqrt(N)+10 are a prefix of cached_primes */
    uint64_t sqrtN = (uint64_t)sqrt((double)N) + 10;
    size_t n_base = lower_bound_u32(cached_primes, n_cached, sqrtN + 1);
    size_t n_small = lower_bound_u32(cached_primes, n_cached, P_SIMPLE);

    fprintf(stderr, "[A] N=%llu W=%llu P_SIMPLE=%llu P_CACHE=%llu cached=%zu small=%zu base=%zu (sieve %.2fs)\n",
            (unsigned long long)N, (unsigned long long)W,
            (unsigned long long)P_SIMPLE, (unsigned long long)P_CACHE,
            n_cached, n_small, n_base, omp_get_wtime() - t0);

    int64_t *diff = (int64_t *)malloc(W * sizeof(int64_t));
    if (!diff) { fprintf(stderr, "OOM diff\n"); return 1; }

    /* Track current m for each small prime p < P_SIMPLE */
    uint64_t *small_m = (uint64_t *)malloc(n_small * sizeof(uint64_t));
    for (size_t i = 0; i < n_small; i++) small_m[i] = 1;

    char cand_path[256], sum_path[256];
    snprintf(cand_path, sizeof(cand_path), "%s_candidates.tsv", out_prefix);
    snprintf(sum_path, sizeof(sum_path), "%s_summary.txt", out_prefix);
    FILE *fcand = fopen(cand_path, "w");
    fprintf(fcand, "n\tfixed_score\tapprox_f\n");

    TopList global_top = {0};
    int64_t cur = 0;
    int64_t max_score = -1;
    uint64_t max_n = 0;
    uint64_t cnt_ge_100 = 0, cnt_ge_105 = 0, cnt_ge_110 = 0, cnt_ge_115 = 0, cnt_ge_117 = 0;
    const int64_t T100 = (int64_t)(1.00 * (double)SCALE);
    const int64_t T105 = (int64_t)(1.05 * (double)SCALE);
    const int64_t T110 = (int64_t)(1.10 * (double)SCALE);
    const int64_t T115 = (int64_t)(1.15 * (double)SCALE);
    const int64_t T117 = (int64_t)(1.17 * (double)SCALE);

    /* Decade checkpoints */
    uint64_t dec_targets[] = {1000, 10000, 100000, 1000000, 10000000, 100000000, 1000000000ULL, 10000000000ULL};
    int n_dec = 8;
    int dec_idx = 0;
    int64_t dec_scores[8] = {0};
    uint64_t dec_max_n[8] = {0};
    int64_t dec_max_s[8] = {0};
    uint64_t xor_hash = 0;

    /* Record progression */
    uint64_t rec_n[256];
    int64_t rec_s[256];
    int n_rec = 0;

    for (uint64_t L = 1; L <= N; L += W) {
        uint64_t R = L + W;
        if (R > N + 1) R = N + 1;
        uint64_t len = R - L;
        memset(diff, 0, len * sizeof(int64_t));

        /* 1. Small primes p < P_SIMPLE (full multi-digit Kummer runs) */
        for (size_t i = 0; i < n_small; i++) {
            uint64_t p = cached_primes[i];
            uint64_t half = (p - 1) >> 1;
            uint64_t exit_off = (p + 1) >> 1;
            int64_t w = (int64_t)(SCALE / p);
            uint64_t m = small_m[i];
            /* If previous strip ended between entry and exit, exit might fall in [L, R) */
            while (1) {
                uint64_t ent = m * p;
                if (ent >= R) break;
                if (ent >= L) diff[ent - L] += w;
                uint64_t ext = ent + exit_off;
                if (ext >= L && ext < R) diff[ext - L] -= w;
                if (ext >= R) {
                    /* Keep this m so next strip handles its exit! */
                    break;
                }
                m = next_good(m, p, half);
            }
            small_m[i] = m;
        }

        /* 2. Medium cached primes P_SIMPLE <= p <= P_CACHE (indexed by q) */
        uint64_t q_max_mid = (R - 1) / P_SIMPLE;
        #pragma omp parallel for schedule(dynamic, 32)
        for (uint64_t q = 1; q <= q_max_mid; q++) {
            /* Entries: q*p in [L, R-1] => p in [ceil(L/q), floor((R-1)/q)] */
            uint64_t p_lo = (L + q - 1) / q;
            uint64_t p_hi = (R - 1) / q;
            if (p_lo < P_SIMPLE) p_lo = P_SIMPLE;
            if (p_hi > P_CACHE) p_hi = P_CACHE;
            if (p_lo <= p_hi) {
                size_t idx = lower_bound_u32(cached_primes, n_cached, p_lo);
                for (; idx < n_cached; idx++) {
                    uint64_t p = cached_primes[idx];
                    if (p > p_hi) break;
                    uint64_t pos = q * p;
                    int64_t w = (int64_t)(SCALE / p);
                    __atomic_fetch_add(&diff[pos - L], w, __ATOMIC_RELAXED);
                }
            }
            /* Exits: q*p + (p+1)/2 in [L, R-1] <=> (2q+1)*p in [2L-1, 2R-3] */
            uint64_t d2 = 2 * q + 1;
            uint64_t e_lo = (2 * L - 1 + d2 - 1) / d2;
            uint64_t e_hi = (2 * R - 3) / d2;
            if (e_lo < P_SIMPLE) e_lo = P_SIMPLE;
            if (e_hi > P_CACHE) e_hi = P_CACHE;
            if (e_lo <= e_hi) {
                size_t idx = lower_bound_u32(cached_primes, n_cached, e_lo);
                for (; idx < n_cached; idx++) {
                    uint64_t p = cached_primes[idx];
                    if (p > e_hi) break;
                    uint64_t pos = q * p + ((p + 1) >> 1);
                    int64_t w = (int64_t)(SCALE / p);
                    __atomic_fetch_sub(&diff[pos - L], w, __ATOMIC_RELAXED);
                }
            }
        }

        /* 3. Large uncached primes p > P_CACHE (only if R - 1 > P_CACHE) */
        if (R - 1 > P_CACHE) {
            uint64_t q_max_big = (R - 1) / (P_CACHE + 1);
            PrimeJob *jobs = (PrimeJob *)malloc((2 * q_max_big + 4) * sizeof(PrimeJob));
            size_t njobs = 0;
            for (uint64_t q = 1; q <= q_max_big; q++) {
                uint64_t p_lo = (L + q - 1) / q;
                uint64_t p_hi = (R - 1) / q;
                if (p_lo <= P_CACHE) p_lo = P_CACHE + 1;
                if (p_lo <= p_hi) {
                    jobs[njobs++] = (PrimeJob){p_lo, p_hi, q, 0};
                }
                uint64_t d2 = 2 * q + 1;
                uint64_t e_lo = (2 * L - 1 + d2 - 1) / d2;
                uint64_t e_hi = (2 * R - 3) / d2;
                if (e_lo <= P_CACHE) e_lo = P_CACHE + 1;
                if (e_lo <= e_hi) {
                    jobs[njobs++] = (PrimeJob){e_lo, e_hi, q, 1};
                }
            }
            #pragma omp parallel for schedule(dynamic, 1)
            for (size_t j = 0; j < njobs; j++) {
                process_prime_range_sieve(jobs[j].lo, jobs[j].hi,
                                          cached_primes, n_base,
                                          L, R, jobs[j].q, jobs[j].is_exit, diff);
            }
            free(jobs);
        }

        /* Prefix sum scan over [L, R) */
        for (uint64_t i = 0; i < len; i++) {
            uint64_t n = L + i;
            cur += diff[i];
            /* Mix into deterministic rolling checksum */
            xor_hash ^= (uint64_t)cur * 0x9e3779b97f4a7c15ULL + (n ^ (xor_hash >> 17));
            if (cur >= T100) {
                cnt_ge_100++;
                if (cur >= T105) cnt_ge_105++;
                if (cur >= T110) cnt_ge_110++;
                if (cur >= T115) cnt_ge_115++;
                if (cur >= T117) cnt_ge_117++;
            }
            if (cur > max_score) {
                max_score = cur;
                max_n = n;
                if (n_rec < 256) {
                    rec_n[n_rec] = n;
                    rec_s[n_rec] = cur;
                    n_rec++;
                }
            }
            if (cur >= cand_thresh) {
                top_insert(&global_top, n, cur);
                fprintf(fcand, "%llu\t%lld\t%.15f\n",
                        (unsigned long long)n, (long long)cur, (double)cur / (double)SCALE);
            }
            if (dec_idx < n_dec && n == dec_targets[dec_idx]) {
                dec_scores[dec_idx] = cur;
                dec_max_n[dec_idx] = max_n;
                dec_max_s[dec_idx] = max_score;
                dec_idx++;
            }
        }
        fprintf(stderr, "[A] strip [%llu, %llu) done (%.2fs) max=(%llu, %lld=%.12f) end_cur=%lld\n",
                (unsigned long long)L, (unsigned long long)R, omp_get_wtime() - t0,
                (unsigned long long)max_n, (long long)max_score, (double)max_score / (double)SCALE,
                (long long)cur);
    }

    fclose(fcand);
    FILE *fsum = fopen(sum_path, "w");
    fprintf(fsum, "impl\tA\n");
    fprintf(fsum, "N\t%llu\n", (unsigned long long)N);
    fprintf(fsum, "max_n\t%llu\n", (unsigned long long)max_n);
    fprintf(fsum, "max_fixed_score\t%lld\n", (long long)max_score);
    fprintf(fsum, "max_approx_f\t%.15f\n", (double)max_score / (double)SCALE);
    fprintf(fsum, "final_cur_at_N\t%lld\n", (long long)cur);
    fprintf(fsum, "xor_hash\t%016llx\n", (unsigned long long)xor_hash);
    fprintf(fsum, "cnt_ge_100\t%llu\n", (unsigned long long)cnt_ge_100);
    fprintf(fsum, "cnt_ge_105\t%llu\n", (unsigned long long)cnt_ge_105);
    fprintf(fsum, "cnt_ge_110\t%llu\n", (unsigned long long)cnt_ge_110);
    fprintf(fsum, "cnt_ge_115\t%llu\n", (unsigned long long)cnt_ge_115);
    fprintf(fsum, "cnt_ge_117\t%llu\n", (unsigned long long)cnt_ge_117);
    fprintf(fsum, "records\t");
    for (int i = 0; i < n_rec; i++) {
        fprintf(fsum, "%s%llu:%lld", i ? "," : "", (unsigned long long)rec_n[i], (long long)rec_s[i]);
    }
    fprintf(fsum, "\n");
    for (int i = 0; i < dec_idx; i++) {
        fprintf(fsum, "decade_%llu\tf_N=%lld\tmax_n=%llu\tmax_s=%lld\n",
                (unsigned long long)dec_targets[i], (long long)dec_scores[i],
                (unsigned long long)dec_max_n[i], (long long)dec_max_s[i]);
    }
    fprintf(fsum, "top_peaks:\n");
    for (int i = 0; i < global_top.count; i++) {
        fprintf(fsum, "  #%d\tn=%llu\tscore=%lld\tapprox=%.15f\n",
                i + 1, (unsigned long long)global_top.arr[i].n,
                (long long)global_top.arr[i].score,
                (double)global_top.arr[i].score / (double)SCALE);
    }
    fclose(fsum);
    fprintf(stderr, "[A] DONE in %.2fs. Summary in %s\n", omp_get_wtime() - t0, sum_path);

    free(small_m);
    free(diff);
    free(cached_primes);
    return 0;
}
