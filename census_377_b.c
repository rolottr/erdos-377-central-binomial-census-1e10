/*
 * Erdős Problem #377 — Implementation B (Independent Verification Engine)
 *
 * Independent architecture vs Implementation A:
 *   - Different strip geometry (W = 200,000,000, 50 strips for 10^10)
 *   - Independent wheel-6 (6k +/- 1) segmented prime generator, P_CACHE = 10^8
 *   - Recursive base-p digit DFS for small primes p < P_SIMPLE (no next_good carry)
 *   - Tracks BOTH w_lo(p) = floor(2^60 / p) AND exact active prime count cnt(n),
 *     yielding the tight per-n exact interval:
 *         lo(n) < 2^60 * f(n) < lo(n) + cnt(n) = hi(n)
 *   - Emits exact same rolling xor_hash over lo(n) for 100% n-by-n cross-check with A.
 *
 * Compile: gcc -O3 -march=native -fopenmp census_377_b.c -o census_377_b -lm
 * Usage:   ./census_377_b <N> [strip_width] [cand_thresh_fp] [out_prefix]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>

static const uint64_t SCALE = (1ULL << 60);

/* Independent prime sieve up to limit (byte-array Eratosthenes) */
static uint32_t *sieve_primes_simple(uint64_t limit, size_t *out_n) {
    if (limit < 3) { *out_n = 0; return NULL; }
    uint8_t *comp = (uint8_t *)calloc(limit + 1, 1);
    if (!comp) { fprintf(stderr, "OOM comp\n"); exit(1); }
    for (uint64_t p = 2; p * p <= limit; p++) {
        if (!comp[p]) {
            for (uint64_t j = p * p; j <= limit; j += p) comp[j] = 1;
        }
    }
    size_t cnt = 0;
    for (uint64_t p = 3; p <= limit; p += 2) if (!comp[p]) cnt++;
    uint32_t *arr = (uint32_t *)malloc(cnt * sizeof(uint32_t));
    if (!arr) { fprintf(stderr, "OOM arr\n"); exit(1); }
    size_t k = 0;
    for (uint64_t p = 3; p <= limit; p += 2) if (!comp[p]) arr[k++] = (uint32_t)p;
    free(comp);
    *out_n = cnt;
    return arr;
}

/* Recursive base-p digit DFS emitting all good m >= 1 whose [m*p, m*p+(p+1)/2] hits [L, R) */
typedef struct {
    uint64_t p, half, exit_off;
    uint64_t L, R;
    int64_t w;
    int64_t *diff;
    int32_t *cdiff;
    uint64_t pows[64];
    uint64_t max_tail[64]; /* max value formed by digits 0..k */
} DfsCtx;

static void dfs_good(const DfsCtx *ctx, int pos, uint64_t prefix) {
    /* Range of m reachable from (pos, prefix): [prefix, prefix + max_tail[pos]] */
    uint64_t m_min = prefix;
    uint64_t m_max = prefix + ctx->max_tail[pos];
    /* Interval of [m*p, m*p + exit_off] */
    if (m_min * ctx->p >= ctx->R) return;
    if (m_max * ctx->p + ctx->exit_off < ctx->L) return;

    if (pos == 0) {
        uint64_t d_start = (prefix == 0) ? 1 : 0;
        for (uint64_t d = d_start; d <= ctx->half; d++) {
            uint64_t m = prefix + d;
            uint64_t ent = m * ctx->p;
            if (ent >= ctx->R) break;
            if (ent >= ctx->L) {
                ctx->diff[ent - ctx->L] += ctx->w;
                ctx->cdiff[ent - ctx->L] += 1;
            }
            uint64_t ext = ent + ctx->exit_off;
            if (ext >= ctx->L && ext < ctx->R) {
                ctx->diff[ext - ctx->L] -= ctx->w;
                ctx->cdiff[ext - ctx->L] -= 1;
            }
        }
        return;
    }
    uint64_t step = ctx->pows[pos];
    for (uint64_t d = 0; d <= ctx->half; d++) {
        dfs_good(ctx, pos - 1, prefix + d * step);
    }
}

static void emit_small_prime_dfs(uint64_t p, uint64_t L, uint64_t R, int64_t *diff, int32_t *cdiff) {
    uint64_t max_m = (R - 1) / p;
    if (max_m == 0) return;
    DfsCtx ctx;
    ctx.p = p;
    ctx.half = (p - 1) >> 1;
    ctx.exit_off = (p + 1) >> 1;
    ctx.L = L;
    ctx.R = R;
    ctx.w = (int64_t)(SCALE / p);
    ctx.diff = diff;
    ctx.cdiff = cdiff;
    int top = 0;
    ctx.pows[0] = 1;
    ctx.max_tail[0] = ctx.half;
    while (ctx.pows[top] <= max_m / p) {
        top++;
        ctx.pows[top] = ctx.pows[top - 1] * p;
        ctx.max_tail[top] = ctx.max_tail[top - 1] + ctx.half * ctx.pows[top];
    }
    dfs_good(&ctx, top, 0);
}

static size_t bsearch_ge(const uint32_t *a, size_t n, uint64_t x) {
    size_t l = 0, r = n;
    while (l < r) {
        size_t m = l + ((r - l) >> 1);
        if (a[m] < x) l = m + 1; else r = m;
    }
    return l;
}

/* Wheel-6 segmented sieve for primes in [p_lo, p_hi] (p_lo >= 5) */
typedef struct {
    uint64_t lo, hi, q;
    int is_exit;
} JobB;

static void sieve_wheel6_job(
    JobB jb, const uint32_t *bp, size_t n_bp,
    uint64_t L, uint64_t R, int64_t *diff, int32_t *cdiff
) {
    uint64_t p_lo = jb.lo, p_hi = jb.hi;
    if (p_lo < 5) p_lo = 5;
    if (p_lo > p_hi) return;
    /* Align to odd */
    if ((p_lo & 1) == 0) p_lo++;
    if ((p_hi & 1) == 0) p_hi--;
    if (p_lo > p_hi) return;

    const uint64_t SEG = 1ULL << 18; /* 262144 bytes (byte array, distinct from bitset in A) */
    uint8_t *mark = (uint8_t *)malloc(SEG);
    if (!mark) { fprintf(stderr, "OOM mark\n"); exit(1); }

    for (uint64_t slo = p_lo; slo <= p_hi; slo += 2 * SEG) {
        uint64_t shi = slo + 2 * SEG - 2;
        if (shi > p_hi) shi = p_hi;
        uint64_t cnt = ((shi - slo) >> 1) + 1;
        memset(mark, 0, cnt);

        /* Pre-mark multiples of 3 */
        uint64_t m3 = slo % 3;
        uint64_t s3 = (m3 == 0) ? slo : slo + (3 - m3);
        if ((s3 & 1) == 0) s3 += 3;
        if (s3 <= shi) {
            for (uint64_t idx = (s3 - slo) >> 1; idx < cnt; idx += 3) mark[idx] = 1;
        }

        uint64_t lim = (uint64_t)sqrt((double)shi) + 1;
        for (size_t i = 1; i < n_bp; i++) { /* skip p=3 since already marked */
            uint64_t q = bp[i];
            if (q > lim) break;
            uint64_t st = q * q;
            if (st < slo) {
                uint64_t rem = slo % q;
                st = (rem == 0) ? slo : slo + (q - rem);
                if ((st & 1) == 0) st += q;
            }
            if (st > shi) continue;
            for (uint64_t idx = (st - slo) >> 1; idx < cnt; idx += q) mark[idx] = 1;
        }

        if (!jb.is_exit) {
            for (uint64_t idx = 0; idx < cnt; idx++) {
                if (!mark[idx]) {
                    uint64_t p = slo + (idx << 1);
                    uint64_t pos = jb.q * p;
                    if (pos >= L && pos < R) {
                        int64_t w = (int64_t)(SCALE / p);
                        __atomic_fetch_add(&diff[pos - L], w, __ATOMIC_RELAXED);
                        __atomic_fetch_add(&cdiff[pos - L], 1, __ATOMIC_RELAXED);
                    }
                }
            }
        } else {
            for (uint64_t idx = 0; idx < cnt; idx++) {
                if (!mark[idx]) {
                    uint64_t p = slo + (idx << 1);
                    uint64_t pos = jb.q * p + ((p + 1) >> 1);
                    if (pos >= L && pos < R) {
                        int64_t w = (int64_t)(SCALE / p);
                        __atomic_fetch_sub(&diff[pos - L], w, __ATOMIC_RELAXED);
                        __atomic_fetch_sub(&cdiff[pos - L], 1, __ATOMIC_RELAXED);
                    }
                }
            }
        }
    }
    free(mark);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <N> [strip_width] [cand_thresh_fp] [out_prefix]\n", argv[0]);
        return 1;
    }
    uint64_t N = strtoull(argv[1], NULL, 10);
    uint64_t W = (argc >= 3) ? strtoull(argv[2], NULL, 10) : 200000000ULL;
    if (W > N) W = N;
    int64_t cand_thresh = (argc >= 4) ? strtoll(argv[3], NULL, 10) : (int64_t)(1.14 * (double)SCALE);
    const char *out_prefix = (argc >= 5) ? argv[4] : "out_377_b";

    double t0 = omp_get_wtime();

    uint64_t P_SIMPLE = (uint64_t)sqrt(2.0 * (double)N) + 25;
    uint64_t P_CACHE = 100000000ULL; /* 1e8 cached primes (~23 MB) - distinct from A's 4e8 */
    if (P_CACHE > N) P_CACHE = N;
    if (P_CACHE < P_SIMPLE) P_CACHE = P_SIMPLE;

    size_t n_cached = 0;
    uint32_t *cached = sieve_primes_simple(P_CACHE, &n_cached);
    uint64_t sqrtN = (uint64_t)sqrt((double)N) + 10;
    size_t n_base = bsearch_ge(cached, n_cached, sqrtN + 1);
    size_t n_small = bsearch_ge(cached, n_cached, P_SIMPLE);

    fprintf(stderr, "[B] N=%llu W=%llu P_SIMPLE=%llu P_CACHE=%llu cached=%zu small=%zu (sieve %.2fs)\n",
            (unsigned long long)N, (unsigned long long)W,
            (unsigned long long)P_SIMPLE, (unsigned long long)P_CACHE,
            n_cached, n_small, omp_get_wtime() - t0);

    int64_t *diff = (int64_t *)malloc(W * sizeof(int64_t));
    int32_t *cdiff = (int32_t *)malloc(W * sizeof(int32_t));
    if (!diff || !cdiff) { fprintf(stderr, "OOM diff/cdiff\n"); return 1; }

    int64_t cur = 0;
    int64_t cur_cnt = 0;
    int64_t max_lo = -1, max_hi = -1;
    uint64_t max_n = 0, max_hi_n = 0;
    int64_t max_cnt = 0;
    uint64_t max_cnt_n = 0;
    uint64_t xor_hash = 0;

    uint64_t cnt_ge_100 = 0, cnt_ge_105 = 0, cnt_ge_110 = 0, cnt_ge_115 = 0, cnt_ge_117 = 0;
    const int64_t T100 = (int64_t)(1.00 * (double)SCALE);
    const int64_t T105 = (int64_t)(1.05 * (double)SCALE);
    const int64_t T110 = (int64_t)(1.10 * (double)SCALE);
    const int64_t T115 = (int64_t)(1.15 * (double)SCALE);
    const int64_t T117 = (int64_t)(1.17 * (double)SCALE);

    char sum_path[256];
    snprintf(sum_path, sizeof(sum_path), "%s_summary.txt", out_prefix);

    for (uint64_t L = 1; L <= N; L += W) {
        uint64_t R = L + W;
        if (R > N + 1) R = N + 1;
        uint64_t len = R - L;
        memset(diff, 0, len * sizeof(int64_t));
        memset(cdiff, 0, len * sizeof(int32_t));

        /* 1. Small primes via independent recursive base-p DFS */
        for (size_t i = 0; i < n_small; i++) {
            emit_small_prime_dfs(cached[i], L, R, diff, cdiff);
        }

        /* 2. Medium cached primes [P_SIMPLE, P_CACHE] */
        uint64_t q_max_mid = (R - 1) / P_SIMPLE;
        #pragma omp parallel for schedule(dynamic, 32)
        for (uint64_t q = 1; q <= q_max_mid; q++) {
            uint64_t plo = (L + q - 1) / q;
            uint64_t phi = (R - 1) / q;
            if (plo < P_SIMPLE) plo = P_SIMPLE;
            if (phi > P_CACHE) phi = P_CACHE;
            if (plo <= phi) {
                size_t idx = bsearch_ge(cached, n_cached, plo);
                for (; idx < n_cached && cached[idx] <= phi; idx++) {
                    uint64_t p = cached[idx];
                    uint64_t pos = q * p;
                    int64_t w = (int64_t)(SCALE / p);
                    __atomic_fetch_add(&diff[pos - L], w, __ATOMIC_RELAXED);
                    __atomic_fetch_add(&cdiff[pos - L], 1, __ATOMIC_RELAXED);
                }
            }
            uint64_t d2 = 2 * q + 1;
            uint64_t elo = (2 * L - 1 + d2 - 1) / d2;
            uint64_t ehi = (2 * R - 3) / d2;
            if (elo < P_SIMPLE) elo = P_SIMPLE;
            if (ehi > P_CACHE) ehi = P_CACHE;
            if (elo <= ehi) {
                size_t idx = bsearch_ge(cached, n_cached, elo);
                for (; idx < n_cached && cached[idx] <= ehi; idx++) {
                    uint64_t p = cached[idx];
                    uint64_t pos = q * p + ((p + 1) >> 1);
                    int64_t w = (int64_t)(SCALE / p);
                    __atomic_fetch_sub(&diff[pos - L], w, __ATOMIC_RELAXED);
                    __atomic_fetch_sub(&cdiff[pos - L], 1, __ATOMIC_RELAXED);
                }
            }
        }

        /* 3. Large uncached primes > P_CACHE */
        if (R - 1 > P_CACHE) {
            uint64_t q_max_big = (R - 1) / (P_CACHE + 1);
            JobB *jobs = (JobB *)malloc((2 * q_max_big + 4) * sizeof(JobB));
            size_t nj = 0;
            for (uint64_t q = 1; q <= q_max_big; q++) {
                uint64_t plo = (L + q - 1) / q;
                uint64_t phi = (R - 1) / q;
                if (plo <= P_CACHE) plo = P_CACHE + 1;
                if (plo <= phi) jobs[nj++] = (JobB){plo, phi, q, 0};
                uint64_t d2 = 2 * q + 1;
                uint64_t elo = (2 * L - 1 + d2 - 1) / d2;
                uint64_t ehi = (2 * R - 3) / d2;
                if (elo <= P_CACHE) elo = P_CACHE + 1;
                if (elo <= ehi) jobs[nj++] = (JobB){elo, ehi, q, 1};
            }
            #pragma omp parallel for schedule(dynamic, 1)
            for (size_t j = 0; j < nj; j++) {
                sieve_wheel6_job(jobs[j], cached, n_base, L, R, diff, cdiff);
            }
            free(jobs);
        }

        for (uint64_t i = 0; i < len; i++) {
            uint64_t n = L + i;
            cur += diff[i];
            cur_cnt += cdiff[i];
            xor_hash ^= (uint64_t)cur * 0x9e3779b97f4a7c15ULL + (n ^ (xor_hash >> 17));
            int64_t hi = cur + cur_cnt;
            if (cur >= T100) {
                cnt_ge_100++;
                if (cur >= T105) cnt_ge_105++;
                if (cur >= T110) cnt_ge_110++;
                if (cur >= T115) cnt_ge_115++;
                if (cur >= T117) cnt_ge_117++;
            }
            if (cur > max_lo) { max_lo = cur; max_n = n; }
            if (hi > max_hi) { max_hi = hi; max_hi_n = n; }
            if (cur_cnt > max_cnt) { max_cnt = cur_cnt; max_cnt_n = n; }
        }
        fprintf(stderr, "[B] strip [%llu, %llu) done (%.2fs) max_lo=(%llu, %lld) max_hi=(%llu, %lld) end_cnt=%lld\n",
                (unsigned long long)L, (unsigned long long)R, omp_get_wtime() - t0,
                (unsigned long long)max_n, (long long)max_lo,
                (unsigned long long)max_hi_n, (long long)max_hi, (long long)cur_cnt);
    }

    FILE *fsum = fopen(sum_path, "w");
    fprintf(fsum, "impl\tB\n");
    fprintf(fsum, "N\t%llu\n", (unsigned long long)N);
    fprintf(fsum, "max_n\t%llu\n", (unsigned long long)max_n);
    fprintf(fsum, "max_fixed_score\t%lld\n", (long long)max_lo);
    fprintf(fsum, "max_hi_n\t%llu\n", (unsigned long long)max_hi_n);
    fprintf(fsum, "max_hi_score\t%lld\n", (long long)max_hi);
    fprintf(fsum, "max_active_primes\t%lld\t(at n=%llu)\n", (long long)max_cnt, (unsigned long long)max_cnt_n);
    fprintf(fsum, "final_cur_at_N\t%lld\n", (long long)cur);
    fprintf(fsum, "final_cnt_at_N\t%lld\n", (long long)cur_cnt);
    fprintf(fsum, "xor_hash\t%016llx\n", (unsigned long long)xor_hash);
    fprintf(fsum, "cnt_ge_100\t%llu\n", (unsigned long long)cnt_ge_100);
    fprintf(fsum, "cnt_ge_105\t%llu\n", (unsigned long long)cnt_ge_105);
    fprintf(fsum, "cnt_ge_110\t%llu\n", (unsigned long long)cnt_ge_110);
    fprintf(fsum, "cnt_ge_115\t%llu\n", (unsigned long long)cnt_ge_115);
    fprintf(fsum, "cnt_ge_117\t%llu\n", (unsigned long long)cnt_ge_117);
    fclose(fsum);
    fprintf(stderr, "[B] DONE in %.2fs. Summary in %s\n", omp_get_wtime() - t0, sum_path);

    free(cdiff);
    free(diff);
    free(cached);
    return 0;
}
