# Erdős #377 — a census through $10^{10}$ and local bounds in Lean

**[Erdős Problem #377](https://www.erdosproblems.com/377) remains open.** Does one constant $C>0$ bound the sum

$$f(n) = \sum_{\substack{p \le n,\ p\ \mathrm{prime} \\ p \nmid \binom{2n}{n}}} \frac1p$$

for every natural number $n$? The sum includes the endpoint $p=n$, and $f(0)=0$.

**v0.2.0** adds [18 Lean theorems](lean/erdos377/Erdos377.lean) and
[two finite verification scripts](gate0/README.md) to the v0.1.0 census.
The census determines the unique maximizer on $[1,10^{10}]$.
The formal results control intervals of arbitrary origin and describe how large values
would persist. Neither gives a pointwise upper bound independent of $n$.

Author of this release and formalization — Nicolas Fernando Martini (<nmartini.dev@gmail.com>).

## What the Lean proofs establish

Write $D_p=\{n\ge 0:p\nmid\binom{2n}{n}\}$ and
$c_p(X,H)=|D_p\cap[X,X+H)|$. For a fixed finite set $S$ of primes put
$m_S(n)=\sum_{p\in S,\ n\in D_p}1/p$. This sum allows $p>n$, unlike $f(n)$.

* **Initial interval.** For every prime, including 2, `count_le_initial` gives
  $c_p(X,H)\le c_p(0,H)$. Summing with weights $1/p$ gives `mass_le_initial`
  for any fixed $S$. The interval at zero includes zero.
* **Moving prime cutoff.** With $f_{\le H}$ the part of $f$ from primes at most $H$,
  `prefix_transfer` proves
  $\sum_{i<H} f_{\le H}(X+i)\le\sum_{i<H} f(i)+\pi(H)$.
  For each prime the extra terms with $i<p$ cost at most one.
* **Small primes.** If $H\ge2$, $K\ge1$ and $p^K\le H$ for every $p\in S$,
  `local_mass` gives

  $$\frac{1}{H}\sum_{i=0}^{H-1}m_S(X+i)\le 4(K+1)(2/3)^K.$$

  For $H\ge2$ and $X+H-1\le H^k$, `full_interval` bounds the mean of the full
  $f$ by $16/3+2k$.
* **Persistence.** By `unbounded_iff_common_blocks`, unboundedness is equivalent
  to the following property. For every $H$ and real $B$, some block of $H+1$
  consecutive integers has a common set of contributing primes above $4H$ with
  reciprocal sum greater than $B$. By `bounded_of_syndetic`, a single value at
  most $B$ in every such block for fixed $B,H$ would suffice for boundedness.
  Establishing that hypothesis remains open.

The proofs use the [Formal Conjectures definition](https://github.com/google-deepmind/formal-conjectures/blob/74635a50604aacabd0de543ea82523603fde8436/FormalConjectures/ErdosProblems/377.lean)
and do not depend on the census or the analytic claims below.

## Census through $10^{10}$

For $1\le n\le10^{10}$ (upper limit <!-- const:N_LIMIT -->10000000000<!-- /const -->),
the unique maximizer is

$$n = 1{,}293{,}081{,}501,\qquad f(n) = 1.18050255776491964763582\ldots$$

This exceeds $f(3250)$, the maximum through $10^8$, by $0.00125965197\ldots$.

### Rigorous integer-scaled interval certification ($S = 2^{60}$)

Writing $w_{\mathrm{lo}}(p) = \lfloor 2^{60}/p \rfloor$, every odd prime $p \ge 3$ satisfies
$w_{\mathrm{lo}}(p) < 2^{60}/p < w_{\mathrm{lo}}(p) + 1$, so for every $n \le 10^{10}$ with $c(n)$
contributing primes ($0<c(n) \le \pi(10^{10}) = 455{,}052{,}511$),

$$W_{\mathrm{lo}}(n) \;<\; 2^{60}\, f(n) \;<\; W_{\mathrm{lo}}(n) + c(n) \;\le\; W_{\mathrm{lo}}(n) + \pi(10^{10}).$$

| Rank | $n$ | $W_{\mathrm{lo}}(n)$ | $c(n)$ | $f(n)$ (first 23 decimal places) |
|---|---|---|---|---|
| **#1** | **<!-- const:MAX_N -->1293081501<!-- /const -->** | <!-- const:MAX_LO60 -->1361026785070822887<!-- /const --> | <!-- const:MAX_CNT -->39480473<!-- /const --> | **<!-- const:MAX_F_23 -->1.18050255776491964763582<!-- /const -->...** |
| #2 (prior $10^8$ max) | <!-- const:RUNNER_N -->3250<!-- /const --> | <!-- const:RUNNER_LO60 -->1359574505245523668<!-- /const --> | `271` | `1.17924290579448139699650...` |
| #3 | `19723377` | `1344512879520316444` | `760989` | `1.16617902792886473222539...` |
| #4 | `19723375` | `1342299760193851889` | `760988` | `1.16425945290348671015724...` |
| #5 | `1293081526` | `1341063285425028572` | `39480468` | `1.16318698201581260565717...` |
| #6 | `1293081525` | `1340698109194788951` | `39480467` | `1.16287024212607991403179...` |
| #7 | `2128801` | `1334982612994377554` | `95476` | `1.15791283939114482284599...` |
| #8 | `2128305` | `1328312727088004704` | `95462` | `1.15212763555920891176829...` |
| #9 | `2128302` | `1328151568650736088` | `95463` | `1.15198785289696810982159...` |
| #10 | `2128306` | `1328108773780067387` | `95462` | `1.15195073426356791603343...` |

* **Separation margin:** $W_{\mathrm{lo}}(1{,}293{,}081{,}501) - (W_{\mathrm{lo}}(3250) + \pi(10^{10})) =$ <!-- const:WORST_GAP -->1452279370246708<!-- /const -->,
  which is more than **$3.19 \times 10^6$ times** the worst-case integer rounding allowance $\pi(10^{10})$
  (and more than $5 \times 10^{12}$ times the exact allowance $c(3250) = 271$).
* **Positive prefix-record sequence on $1 \le n \le 10^{10}$:**
  `3, 7, 9, 10, 27, 120, 121, 255, 364, 756, 3160, 3250, 1293081501`
  (reproducing all 12 baseline records through $10^8$, with no record in $(3250, 10^9]$ and a single
  new record at $1{,}293{,}081{,}501$ in $(10^9, 10^{10}]$).
* **Anatomy of $n = 1{,}293{,}081{,}501$:** Unlike $3250$ (which avoids carries at $3, 5, 7, 13, 19, 23, \dots$),
  $n = 1{,}293{,}081{,}501$ does **not** avoid carries at $p = 7, 11, 13, 17$. Instead it avoids carries at
  `3, 5, 19, 29, 31, 83, 101, 103, 109, 131, 179` ($\le 200$, sum $0.70676$) and at
  <!-- const:CNT_SQRT_REC -->1048<!-- /const --> primes $\le \sqrt{n}$, while benefiting from a large
  $p > \lfloor\log n\rfloor = 20$ tail ($0.59454$, exceeding $\gamma_0 \approx 0.50783$ by $+0.0867$).
* **High-value distribution on $1 \le n \le 10^{10}$:**
  $W_{\mathrm{lo}}(n) \ge 1.00 \cdot 2^{60}$: <!-- const:CNT_GE_100 -->1428<!-- /const -->;
  $\ge 1.05$: <!-- const:CNT_GE_105 -->180<!-- /const -->;
  $\ge 1.10$: <!-- const:CNT_GE_110 -->37<!-- /const -->;
  $\ge 1.12$: <!-- const:CNT_GE_112 -->21<!-- /const -->;
  $\ge 1.15$: <!-- const:CNT_GE_115 -->12<!-- /const -->;
  $\ge 1.17$: <!-- const:CNT_GE_117 -->2<!-- /const --> ($n = 3250$ and $n = 1{,}293{,}081{,}501$).

## Census method and cross-checks

For positive $n$ and prime $p$, Kummer's theorem gives $p \nmid \binom{2n}{n}$ iff $p \ge 3$ is odd and every base-$p$ digit of $n$
lies in $\{0, \dots, (p-1)/2\}$. Call such an integer $n$ good in base $p$. Then $f(n) - f(n-1)$ has the exact sparse difference representation

$$f(n) - f(n-1) \;=\; \sum_{p \ge 3 \text{ prime}} \frac{1}{p} \Bigl(\mathbf{1}_{n = mp,\; m \ge 1 \text{ good}} - \mathbf{1}_{n = mp + \frac{p+1}{2},\; m \ge 1 \text{ good}}\Bigr).$$

The two full scans and a pointwise check use these programs.

1. **Implementation A (`census_377_a.c`):** strip width $2.5 \times 10^8$, $P_{\text{cache}} = 4 \times 10^8$,
   iterative `next_good` carry enumeration for $p < \sqrt{2N}$, bitset segmented prime sieve (202 s on 2 cores).
2. **Implementation B (`census_377_b.c`):** strip width $2.0 \times 10^8$, $P_{\text{cache}} = 10^8$,
   recursive base-$p$ digit DFS for $p < \sqrt{2N}$, independent byte-array wheel-6 sieve, tracking
   exact active prime counts $c(n)$ alongside $W_{\mathrm{lo}}(n)$ (284 s on 2 cores).
   The two scans give the same 64-bit rolling
   checksum <!-- const:XOR_HASH -->ab9d9efbad7d9742<!-- /const -->, the same endpoint `final_cur_at_N`, and
   matching threshold counts.
3. **Implementation C (`eval_377_exact.c`):** direct single-point Kummer prime sieve (no difference
   arrays, no strips), computing $W_{\mathrm{lo}}$, $W_{\mathrm{hi}}$, $c(n)$, and $2^{110}$-scaled
   decimal approximations on all 32 archived peaks and records.
4. **Pure-Python `verify.py` (< 2 s, stdlib only):** checks the archived result digests, A/B/C consistency,
   the full exact census on $1 \le n \le 10{,}000$, literal `math.comb(6500, 3250) % p` against all
   primes $p \le 3250$, and all primes $p \le \sqrt{1{,}293{,}081{,}501}$ directly from scratch.

### Artifact SHA-256 digests

* `results/run1e10_a_summary.txt`: <!-- const:SUMMARY_A_SHA256 -->900ba48554cb29dcf6c6d347fb8b0e639faed3cbcc8129ebeedd6c15db63879f<!-- /const -->
* `results/run1e10_b_summary.txt`: <!-- const:SUMMARY_B_SHA256 -->82c928eb570d63ee3fa2437b5cef8a5312be48d9948a716ee130e087415db569<!-- /const -->
* `results/exact_points.tsv`: <!-- const:EXACT_POINTS_SHA256 -->040915ee7ea4f65fe92f7b788f251bae60f8631690a28e29be5725d022b92ffa<!-- /const -->

## Reproduce the checks

Use Bash, Python 3.10+ (standard library), GNU coreutils and [Elan](https://github.com/leanprover/elan).
Run from the repository root. The first Lean run downloads the pinned toolchain and Mathlib cache.

```sh
sha256sum -c SHA256SUMS
./verify.sh
./verify_gate0.sh
./verify_lean.sh
```

* `verify.sh` checks the archived results, recomputes the small census through
  $10^4$, checks individual points and runs six negative controls. It does not rerun
  the two exhaustive C scans. The Lean proofs are independent of those scans.
* `verify_gate0.sh` runs both finite checks, compares regenerated constants and
  script hashes, and tests both rejection and acceptance.
* `verify_lean.sh` builds the project with Lean 4.34.1 and
  [Mathlib at d13f23b](https://github.com/leanprover-community/mathlib4/commit/d13f23b723b8a846827a245b89c10fc7d3f11612),
  replays the local module with `leanchecker` and checks the axiom output of all
  18 public theorems against `[propext, Classical.choice, Quot.sound]`.

## Prior work and scope

* [Erdős, Graham, Ruzsa and Straus (1975)](https://fanchung.ucsd.edu/ron/papers/75_03_prime_factors.pdf),
  *On the prime factors of $\binom{2n}{n}$*, Math. Comp. **29**, 83–92,
  give first and second moment results with limiting mean
  $\gamma_0=\sum_{j\ge2}2^{-j}\log j$. The
  [Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-13-000005)
  covers `limit.i`, `limit.ii` and the density-one variant `ae`.
* The [Erdős Problem a Day report](https://erdosproblemaday.com/report/377)
  records the maximum at 3250 through $10^8$.
* [Ryota Mori, version 2](https://doi.org/10.5281/zenodo.24242760) reports
  $f(n)\le5\log\log\log n+O(1)$. A
  [separate summation by ElonSG](https://github.com/lean4human/L4H-20261214-234919-256D-NondividingPrimeReciprocalsAreUniformlyBounded/issues/2#issuecomment-7721786261)
  uses Mori's Proposition 2 to bound the part above $\log n$.
* [Javi Lopez](https://github.com/Javilop/erdos-377-prime-windows) states that at most
  $O_\varepsilon(X^\varepsilon)$ positive integers $n\le X$ have $f(n)>1.184024400$
  (Theorem 2), and that the contribution from $\log n<p\le n$ tends to $\gamma_0$
  along all integers (Theorem 3). His Lean checks cover finite tests. Even with this
  tail estimate, uniform control of the primes $p\le\log n$ is still needed.

## Licensing

The original census retains its [MIT licence](LICENCE). The additions are
[MIT licensed](LICENSE) except for the sum definition copied from Formal Conjectures,
copyright 2025 The Formal Conjectures Authors, under [Apache 2.0](lean/LICENSE-APACHE).
