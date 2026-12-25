# Erdős Problem #377 — exact dual-verified census through $10^{10}$ and new global maximizer $n = 1{,}293{,}081{,}501$

> **Scope, up front.** This is a **partial computational result**. Erdős Problem
> [#377](https://www.erdosproblems.com/377) is **open** and asks whether there is an absolute
> constant $C > 0$ such that
> $$f(n) := \sum_{\substack{p \le n \\ p \nmid \binom{2n}{n}}} \frac{1}{p} \le C \qquad \text{for all } n \ge 1.$$
> Nothing here proves or disproves uniform boundedness for all $n$. What is certified here is an
> exact, triple-verified exhaustive census over $1 \le n \le 10^{10}$ (100× past the July 2026
> $10^8$ frontier), overturning the previous global record $n = 3250$ and establishing a new unique
> exact maximizer $n = 1{,}293{,}081{,}501$ on $[1, 10^{10}]$.

## Main result

**Theorem (exact certified maximum through $10^{10}$).** Over all integers
$1 \le n \le \text{<!-- const:N_LIMIT -->10000000000<!-- /const -->}$, the function $f(n)$ attains its unique
exact maximum at

$$n \;=\; \text{<!-- const:MAX_N -->1293081501<!-- /const -->}, \qquad f(n) \;=\; \text{<!-- const:MAX_F_23 -->1.18050255776491964763582<!-- /const -->}\ldots$$

strictly exceeding the previously certified $10^8$ maximum $f(3250) = 1.17924290579448139699650\ldots$
by $+0.00125965197\ldots$, while remaining below the December 2026 asymptotic exceptional-set
threshold $1.184024400$ of Lopez (`7bd8ga`).

### Rigorous integer-scaled interval certification ($S = 2^{60}$)

Writing $w_{\mathrm{lo}}(p) = \lfloor 2^{60}/p \rfloor$, every odd prime $p \ge 3$ satisfies
$w_{\mathrm{lo}}(p) < 2^{60}/p < w_{\mathrm{lo}}(p) + 1$, so for every $n \le 10^{10}$ with $c(n)$
contributing primes ($c(n) \le \pi(10^{10}) = 455{,}052{,}511$),
$$W_{\mathrm{lo}}(n) \;<\; 2^{60}\, f(n) \;<\; W_{\mathrm{lo}}(n) + c(n) \;\le\; W_{\mathrm{lo}}(n) + \pi(10^{10}).$$

| Rank | $n$ | $W_{\mathrm{lo}}(n)$ | $c(n)$ | $f(n)$ (exact to 23 digits) |
|---|---|---|---|---|
| **#1 (new record)** | **`<!-- const:MAX_N -->1293081501<!-- /const -->`** | `<!-- const:MAX_LO60 -->1361026785070822887<!-- /const -->` | `<!-- const:MAX_CNT -->39480473<!-- /const -->` | **`<!-- const:MAX_F_23 -->1.18050255776491964763582<!-- /const -->...`** |
| #2 (prior $10^8$ max) | `<!-- const:RUNNER_N -->3250<!-- /const -->` | `<!-- const:RUNNER_LO60 -->1359574505245523668<!-- /const -->` | `271` | `1.17924290579448139699650...` |
| #3 | `19723377` | `1344512879520316444` | `760989` | `1.16617902792886473222539...` |
| #4 | `19723375` | `1342299760193851889` | `760988` | `1.16425945290348671015724...` |
| #5 | `1293081526` | `1341063285425028572` | `39480468` | `1.16318698201581260565717...` |
| #6 | `1293081525` | `1340698109194788951` | `39480467` | `1.16287024212607991403179...` |
| #7 | `2128801` | `1334982612994377554` | `95476` | `1.15791283939114482284599...` |
| #8 | `2128305` | `1328312727088004704` | `95462` | `1.15212763555920891176829...` |
| #9 | `2128302` | `1328151568650736088` | `95463` | `1.15198785289696810982159...` |
| #10 | `2128306` | `1328108773780067387` | `95462` | `1.15195073426356791603343...` |

* **Separation margin:** $W_{\mathrm{lo}}(1{,}293{,}081{,}501) - (W_{\mathrm{lo}}(3250) + \pi(10^{10})) = \text{<!-- const:WORST_GAP -->1452279370246708<!-- /const -->} > 0$,
  which is more than **$3.19 \times 10^6$ times** the worst-case integer rounding allowance $\pi(10^{10})$
  (and more than $5 \times 10^{12}$ times the exact allowance $c(3250) = 271$).
* **Complete prefix-record sequence on $1 \le n \le 10^{10}$:**
  `3, 7, 9, 10, 27, 120, 121, 255, 364, 756, 3160, 3250, 1293081501`
  (reproducing all 12 baseline records through $10^8$, with no record in $(3250, 10^9]$ and a single
  new record at $1{,}293{,}081{,}501$ in $(10^9, 10^{10}]$).
* **Anatomy of $n = 1{,}293{,}081{,}501$:** Unlike $3250$ (which avoids carries at $3, 5, 7, 13, 19, 23, \dots$),
  $n = 1{,}293{,}081{,}501$ does **not** avoid carries at $p = 7, 11, 13, 17$. Instead it avoids carries at
  `3, 5, 19, 29, 31, 83, 101, 103, 109, 131, 179` ($\le 200$, sum $0.70676$) and at
  <!-- const:CNT_SQRT_REC -->1048<!-- /const --> primes $\le \sqrt{n}$, while benefiting from a large
  $p > \log n = 20$ tail ($0.59454$, exceeding $\gamma_0 \approx 0.50783$ by $+0.0867$).
* **High-value distribution on $1 \le n \le 10^{10}$:**
  $W_{\mathrm{lo}}(n) \ge 1.00 \cdot 2^{60}$: <!-- const:CNT_GE_100 -->1428<!-- /const -->;
  $\ge 1.05$: <!-- const:CNT_GE_105 -->180<!-- /const -->;
  $\ge 1.10$: <!-- const:CNT_GE_110 -->37<!-- /const -->;
  $\ge 1.12$: <!-- const:CNT_GE_112 -->21<!-- /const -->;
  $\ge 1.15$: <!-- const:CNT_GE_115 -->12<!-- /const -->;
  $\ge 1.17$: <!-- const:CNT_GE_117 -->2<!-- /const --> ($n = 3250$ and $n = 1{,}293{,}081{,}501$).

## Method & triple independent verification

By Kummer's theorem, $p \nmid \binom{2n}{n}$ iff $p \ge 3$ is odd and every base-$p$ digit of $n$
lies in $\{0, \dots, (p-1)/2\}$. Consequently $f(n) - f(n-1)$ has the exact sparse difference representation
$$f(n) - f(n-1) \;=\; \sum_{p \ge 3 \text{ prime}} \frac{1}{p} \Bigl(\mathbf{1}_{n = mp,\; m \ge 1 \text{ good}} - \mathbf{1}_{n = mp + \frac{p+1}{2},\; m \ge 1 \text{ good}}\Bigr),$$
whose total number of events across all $n \le N$ is $O(N)$. Three independent C implementations
plus a pure-Python verifier confirm the result:

1. **Implementation A (`census_377_a.c`):** strip width $2.5 \times 10^8$, $P_{\text{cache}} = 4 \times 10^8$,
   iterative `next_good` carry enumeration for $p < \sqrt{2N}$, bitset segmented prime sieve (202 s on 2 cores).
2. **Implementation B (`census_377_b.c`):** strip width $2.0 \times 10^8$, $P_{\text{cache}} = 10^8$,
   recursive base-$p$ digit DFS for $p < \sqrt{2N}$, independent byte-array wheel-6 sieve, tracking
   exact active prime counts $c(n)$ alongside $W_{\mathrm{lo}}(n)$ (284 s on 2 cores).
   **A and B agree bit-for-bit across all $10^{10}$ integers**, producing identical 64-bit rolling
   checksum `<!-- const:XOR_HASH -->ab9d9efbad7d9742<!-- /const -->`, identical endpoint `final_cur_at_N`, and
   identical threshold counts.
3. **Implementation C (`eval_377_exact.c`):** direct single-point Kummer prime sieve (no difference
   arrays, no strips), computing $W_{\mathrm{lo}}$, $W_{\mathrm{hi}}$, $c(n)$, and $2^{110}$-scaled
   30-digit values on all 32 archived peaks/records, matching A and B identically.
4. **Pure-Python `verify.py` (< 2 s, stdlib only):** verifies all SHA-256 digests, A/B/C consistency,
   the full exact census on $1 \le n \le 10{,}000$, literal `math.comb(6500, 3250) % p` against all
   primes $p \le 3250$, and all primes $p \le \sqrt{1{,}293{,}081{,}501}$ directly from scratch.

### Artifact SHA-256 digests

* `results/run1e10_a_summary.txt`: `<!-- const:SUMMARY_A_SHA256 -->900ba48554cb29dcf6c6d347fb8b0e639faed3cbcc8129ebeedd6c15db63879f<!-- /const -->`
* `results/run1e10_b_summary.txt`: `<!-- const:SUMMARY_B_SHA256 -->82c928eb570d63ee3fa2437b5cef8a5312be48d9948a716ee130e087415db569<!-- /const -->`
* `results/exact_points.tsv`: `<!-- const:EXACT_POINTS_SHA256 -->040915ee7ea4f65fe92f7b788f251bae60f8631690a28e29be5725d022b92ffa<!-- /const -->`

## Verify

Python 3.9+ standard library only (< 2 s):

```sh
./verify.sh                     # full verification + 6-case planted-fault self-test
python3 verify.py               # digests, A/B/C agreement, 10^4 scratch census, comb(6500,3250), sqrt(max_n)
python3 verify.py --self-test   # 6 planted faults rejected (exit 10 + VIOLATION:), control CONTROL_OK
```

## Prior work and credits

* Erdős, Graham, Ruzsa, Straus (1975): introduced $f(n)$, Kummer base-$p$ criterion, and average $\gamma_0$.
* erdosproblemaday.com working report (`report/377`, 2026-07-28): certified exact
  $\max_{1 \le n \le 10^8} f(n) = f(3250) = 1.1792429057944813969965\ldots$ (`W_lo = 1359574505245523668`
  at $S = 2^{60}$, 271 contributing primes, 12 prefix records) — reproduced here identically.
* Javi Lopez (erdosproblemaday.com submission `7bd8ga`, 2026-12-23, `Javilop/erdos-377-prime-windows`):
  proved at most $O_\varepsilon(X^\varepsilon)$ integers $n \le X$ have $f(n) > 1.184024400$.
* Palomar entry `PALOMAR-2026-12-13-000005`: formalizes the `ae` and `limit` variants; the main
  uniform question `erdos_377` remains open.

## Licence

MIT (see `LICENCE`).
