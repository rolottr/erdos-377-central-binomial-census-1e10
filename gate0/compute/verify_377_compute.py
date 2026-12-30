#!/usr/bin/env python3
"""Deterministic Gate-0 verifier for Erdős Problem #377.

Pure Python standard library only. Uses exact integer and Fraction arithmetic
for all pass/fail decisions, prints human-readable float comparisons alongside
integer-scaled (S = 2^60) and exact rational bounds, emits constants.json, and
implements a direction-aware --self-test (exit 10 + VIOLATION: on planted fault,
exit 0 + CONTROL_OK on positive control).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

SCALE_BITS = 60
SCALE = 1 << SCALE_BITS
VIOLATION_EXIT = 10


class VerificationViolation(Exception):
    """Raised when an exact mathematical verification check fails."""


def sieve_odd_primes(limit: int) -> List[int]:
    if limit < 3:
        return []
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0] = is_p[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [p for p in range(3, limit + 1, 2) if is_p[p]]


def is_carry_free(n: int, p: int) -> bool:
    """Exact Kummer test: p does not divide C(2n, n) iff all base-p digits <= (p-1)//2."""
    half = (p - 1) // 2
    x = n
    while x > 0:
        x, rem = divmod(x, p)
        if rem > half:
            return False
    return True


def v_p_central_binom(n: int, p: int) -> int:
    """Exact p-adic valuation of C(2n, n) via base-p carry count."""
    x = n
    carry = 0
    carries = 0
    while x > 0 or carry > 0:
        d = 2 * (x % p) + carry
        if d >= p:
            carries += 1
            carry = 1
        else:
            carry = 0
        x //= p
    return carries


def next_D(x: int, p: int) -> int:
    """Smallest integer >= x whose base-p digits all lie in {0, ..., (p-1)//2}."""
    half = (p - 1) // 2
    digs: List[int] = []
    t = x
    while t > 0:
        t, rem = divmod(t, p)
        digs.append(rem)
    length = len(digs)
    bad = -1
    for i in range(length - 1, -1, -1):
        if digs[i] > half:
            bad = i
            break
    if bad < 0:
        return x
    for i in range(bad + 1):
        digs[i] = 0
    pos = bad + 1
    while True:
        if pos == length:
            digs.append(1)
            length += 1
            break
        digs[pos] += 1
        if digs[pos] <= half:
            break
        digs[pos] = 0
        pos += 1
    res = 0
    for i in range(length - 1, -1, -1):
        res = res * p + digs[i]
    return res


def sweep_next_D(primes_set: Sequence[int], limit: int) -> Tuple[List[int], int]:
    """Exhaustively enumerate all n in [1, limit) in intersection_{p in S} D_p."""
    hits: List[int] = []
    steps = 0
    x = 1
    while x < limit:
        prev = x
        for p in primes_set:
            x = next_D(x, p)
            steps += 1
            if x >= limit:
                return hits, steps
        if x == prev:
            hits.append(x)
            x += 1
    return hits, steps


def c0_exact(H: int, p: int) -> int:
    """Exact count of integers n in [0, H) belonging to D_p (including 0)."""
    if H <= 0:
        return 0
    half = (p - 1) // 2
    digs: List[int] = []
    t = H
    while t > 0:
        t, rem = divmod(t, p)
        digs.append(rem)
    digs.reverse()
    ans = 0
    L = len(digs)
    for i, d in enumerate(digs):
        rem = L - 1 - i
        if d > half:
            ans += (half + 1) * ((half + 1) ** rem)
            return ans
        ans += d * ((half + 1) ** rem)
    return ans


def verify_kummer_vs_comb(limit_n: int = 120) -> Dict[str, int]:
    """Verify base-p Kummer digit test matches exact math.comb(2n, n) divisibility."""
    primes = sieve_odd_primes(limit_n)
    pairs_checked = 0
    for n in range(1, limit_n + 1):
        c2n = math.comb(2 * n, n)
        if c2n % 2 != 0:
            raise VerificationViolation(f"kummer_two_divides_failed: n={n}")
        for p in primes:
            if p > n:
                break
            cf = is_carry_free(n, p)
            not_div = (c2n % p) != 0
            if cf != not_div:
                raise VerificationViolation(
                    f"kummer_mismatch: n={n}, p={p}, cf={cf}, not_div={not_div}"
                )
            vp = v_p_central_binom(n, p)
            if (vp == 0) != cf:
                raise VerificationViolation(f"valuation_mismatch: n={n}, p={p}, vp={vp}")
            pairs_checked += 1
    return {"limit_n": limit_n, "pairs_checked": pairs_checked}


def verify_exact_record_3250(
    min_f_threshold: Fraction = Fraction(1179242905, 1000000000),
) -> Dict[str, object]:
    """Exact rational and 2^60-scaled verification of n=3250 and landmark carry-free sets."""
    n = 3250
    primes = sieve_odd_primes(n)
    exact_total = Fraction(0, 1)
    exact_le_log = Fraction(0, 1)
    exact_b1 = Fraction(0, 1)
    exact_b2 = Fraction(0, 1)
    exact_b3 = Fraction(0, 1)
    w_lo_total = 0
    cnt = 0
    # Integer cutoffs for n = 3250: floor(log 3250) = 8, isqrt(3250) = 57, floor(3250^(1/3)) = 14
    n12 = math.isqrt(n)
    n13 = 14
    if not (n13**3 <= n < (n13 + 1) ** 3):
        raise VerificationViolation(f"cube_root_cutoff_error: n={n}, n13={n13}")
    log_cut = 8
    for p in primes:
        if is_carry_free(n, p):
            inv = Fraction(1, p)
            exact_total += inv
            w_lo_total += SCALE // p
            cnt += 1
            if p <= log_cut:
                exact_le_log += inv
            elif p > n12:
                exact_b1 += inv
            elif p > n13:
                exact_b2 += inv
            else:
                exact_b3 += inv

    # Verify exact rational lies inside [w_lo_total / 2^60, (w_lo_total + cnt) / 2^60]
    lo_frac = Fraction(w_lo_total, SCALE)
    hi_frac = Fraction(w_lo_total + cnt, SCALE)
    if not (lo_frac < exact_total < hi_frac):
        raise VerificationViolation(
            f"scaled_interval_failure: n=3250, lo={float(lo_frac):.12f}, exact={float(exact_total):.12f}"
        )
    if exact_total < min_f_threshold:
        raise VerificationViolation(
            f"record_3250_below_threshold: exact={float(exact_total):.12f} < {float(min_f_threshold):.12f}"
        )
    if exact_le_log != Fraction(71, 105):
        raise VerificationViolation(f"record_3250_small_primes_mismatch: {exact_le_log}")

    # Verify exact small-prime carry-free signatures on the 3 landmark high-f(n) integers
    primes_200 = sieve_odd_primes(200)
    expected_200 = {
        1293081501: [3, 5, 19, 29, 31, 83, 101, 103, 109, 131, 179],
        45775397187: [3, 5, 7, 53, 71, 97, 107],
        25005505715017002: [3, 5, 7, 47],
    }
    for cand, exp_list in expected_200.items():
        got = [p for p in primes_200 if is_carry_free(cand, p)]
        if got != exp_list:
            raise VerificationViolation(
                f"landmark_signature_mismatch: n={cand}, got={got}, expected={exp_list}"
            )
    # Extend the last digit signature to primes up to 1000.
    primes_1000 = sieve_odd_primes(1000)
    got_25e15_1000 = [p for p in primes_1000 if is_carry_free(25005505715017002, p)]
    if got_25e15_1000 != [3, 5, 7, 47, 211, 643, 719, 811, 821]:
        raise VerificationViolation(f"landmark_25e15_1000_mismatch: got={got_25e15_1000}")

    # Exact integer power check: prod_{p <= 8} p^{v_p} < C(6500, 3250)^(1/1000)
    small_prod = 1
    for p in [2, 3, 5, 7]:
        small_prod *= p ** v_p_central_binom(n, p)
    c2n_exact = math.comb(2 * n, n)
    if not (small_prod**1000 < c2n_exact):
        raise VerificationViolation("legendre_ratio_violation")

    return {
        "cnt_3250": cnt,
        "w_lo_3250": w_lo_total,
        "f_3250_float": float(exact_total),
        "b1_3250_float": float(exact_b1),
        "b2_3250_float": float(exact_b2),
        "b3_3250_float": float(exact_b3),
        "small_prod_3250": small_prod,
    }


def verify_domination_and_ratio(
    primes: Sequence[int] = (3, 5, 7, 11),
    max_H: int = 120,
    max_X: int = 900,
    ratio_bound: Fraction = Fraction(4, 3),
) -> Dict[str, object]:
    """Verify exact domination c_p(X, H) <= c_p(0, H) and sharp ratio < 4/3."""
    dom_checks = 0
    worst_ratio = Fraction(0, 1)
    worst_witness = (0, 0, 0)
    for p in primes:
        N = max_X + max_H
        pref = [0] * (N + 1)
        for x in range(N):
            pref[x + 1] = pref[x] + (1 if is_carry_free(x, p) else 0)
        for H in range(1, max_H + 1):
            c0 = pref[H]
            if c0 != c0_exact(H, p):
                raise VerificationViolation(f"c0_formula_mismatch: p={p}, H={H}")
            for X in range(1, max_X + 1):
                cX = pref[X + H] - pref[X]
                if cX > c0:
                    raise VerificationViolation(
                        f"domination_violation: p={p}, X={X}, H={H}, cX={cX} > c0={c0}"
                    )
                dom_checks += 1

        # Check sharp ratio c_p(0, H) < ratio_bound * H * ((p+1)/(2p))^k for k = floor(log_p H) >= 1
        lim_H = min(p**4, 15000)
        c = 0
        cur_pk = 1
        cur_k = 0
        base = Fraction(p + 1, 2 * p)
        factor = Fraction(1, 1)
        for H in range(1, lim_H + 1):
            if is_carry_free(H - 1, p):
                c += 1
            if H >= cur_pk * p:
                cur_pk *= p
                cur_k += 1
                factor *= base
            if cur_k >= 1:
                ratio = Fraction(c, H) / factor
                if ratio >= ratio_bound:
                    raise VerificationViolation(
                        f"sharp_ratio_violation: p={p}, H={H}, k={cur_k}, "
                        f"ratio={float(ratio):.8f} >= {float(ratio_bound):.8f}"
                    )
                if ratio > worst_ratio:
                    worst_ratio = ratio
                    worst_witness = (p, H, cur_k)

        # Verify extremal family H = (3*p^k + 1)//2 for k = 1..6 has exact ratio 4*p^k/(3*p^k + 1)
        for ek in range(1, 7):
            H_ext = (3 * (p**ek) + 1) // 2
            c_ext = c0_exact(H_ext, p)
            r_ext = Fraction(c_ext, H_ext) / (base**ek)
            exp_r = Fraction(4 * (p**ek), 3 * (p**ek) + 1)
            if r_ext != exp_r:
                raise VerificationViolation(
                    f"extremal_ratio_identity_failed: p={p}, k={ek}, got={r_ext}, exp={exp_r}"
                )
            if r_ext >= ratio_bound:
                raise VerificationViolation(
                    f"extremal_ratio_exceeds_bound: p={p}, k={ek}, r={float(r_ext):.8f}"
                )

    return {
        "dom_checks": dom_checks,
        "worst_ratio_num": worst_ratio.numerator,
        "worst_ratio_den": worst_ratio.denominator,
        "worst_ratio_float": float(worst_ratio),
        "worst_witness": worst_witness,
    }


def verify_interval_mean(
    k_max: int = 10,
    coeff_bound: Fraction = Fraction(4, 1),
) -> Dict[str, object]:
    """Check sampled means for odd primes p <= 2000: sum_{p^K <= H} c_p(0,H)/(H*p) <= 4*(K+1)*(2/3)^K."""
    primes = sieve_odd_primes(2000)
    worst_ratio = Fraction(0, 1)
    worst_k1_val = Fraction(0, 1)
    checked_pairs = 0
    for K in range(1, k_max + 1):
        bound = coeff_bound * (K + 1) * (Fraction(2, 3) ** K)
        test_Hs = set()
        for p in primes[:12]:
            v = p**K
            if v <= 10**9:
                test_Hs.add(v)
                test_Hs.add(v + 1)
                test_Hs.add((3 * v + 1) // 2)
                test_Hs.add(2 * v)
        for e in range(1, 10):
            if 10**e >= 3**K:
                test_Hs.add(10**e)
        if K == 1:
            for h in [10, 50, 181, 500]:
                test_Hs.add(h)
        for H in sorted(test_Hs):
            s = Fraction(0, 1)
            for p in primes:
                if p**K > H:
                    break
                s += Fraction(c0_exact(H, p), H * p)
            if s > bound:
                raise VerificationViolation(
                    f"interval_mean_violation: K={K}, H={H}, sum={float(s):.6f} > {float(bound):.6f}"
                )
            ratio = s / bound
            if ratio > worst_ratio:
                worst_ratio = ratio
            if K == 1 and s > worst_k1_val:
                worst_k1_val = s
            checked_pairs += 1
    return {
        "checked_pairs": checked_pairs,
        "worst_k1_float": float(worst_k1_val),
        "worst_ratio_float": float(worst_ratio),
    }


def verify_nextD_vs_bruteforce(bf_limit: int = 25000) -> Dict[str, int]:
    """Cross-check next_D alternating projection against brute force on [1, bf_limit)."""
    bf = [
        n
        for n in range(1, bf_limit)
        if is_carry_free(n, 3) and is_carry_free(n, 5) and is_carry_free(n, 7)
    ]
    nd, steps = sweep_next_D((3, 5, 7), bf_limit)
    if bf != nd:
        raise VerificationViolation(
            f"nextD_bruteforce_mismatch: len_bf={len(bf)}, len_nd={len(nd)}"
        )
    return {"bf_limit": bf_limit, "hits": len(bf), "steps": steps}


def enumerate_minimal_sets_p31() -> List[Tuple[int, ...]]:
    """Return all minimal subsets S of odd primes <= 31 with exact v(S) > 71/105."""
    P = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    thresh = Fraction(71, 105)
    m = len(P)
    res: List[Tuple[int, ...]] = []
    for mask in range(1, 1 << m):
        subset = tuple(P[i] for i in range(m) if (mask >> i) & 1)
        v = sum((Fraction(1, p) for p in subset), Fraction(0, 1))
        if v <= thresh:
            continue
        if all(v - Fraction(1, p) <= thresh for p in subset):
            res.append(subset)
    return res


def verify_exhaustive_nextD_sweeps(
    d357_pow3: int = 65,
    min_set_pow10: int = 100,
    d35711_pow10: int = 300,
    max_allowed_min_set_n: int = 2128932,
) -> Dict[str, int]:
    """Independent pure-Python exhaustive next_D sweeps certifying finite intersections."""
    # 1. Exhaustive D_3 cap D_5 cap D_7 up to 3^65 (~1.03e31)
    lim_d357 = 3**d357_pow3
    hits_d357, steps_d357 = sweep_next_D((3, 5, 7), lim_d357)
    if len(hits_d357) != 163:
        raise VerificationViolation(
            f"d357_count_mismatch: got={len(hits_d357)}, expected=163"
        )
    # Since a < e, proving n < a^q suffices to show q > log n.
    a = sum(Fraction(1, math.factorial(k)) for k in range(19))
    if a**101 < lim_d357:
        raise VerificationViolation("prime cutoff too small")
    lower = {q: a**q for q in sieve_odd_primes(100) if q > 7}
    for n in hits_d357:
        for q, bound in lower.items():
            if n >= bound and is_carry_free(n, q):
                raise VerificationViolation(
                    f"could not exclude fourth prime below log: n={n}, q={q}"
                )

    # 2. Exhaustive D_3 cap D_5 cap D_7 cap D_11 up to 10^300
    hits_35711, steps_35711 = sweep_next_D((3, 5, 7, 11), 10**d35711_pow10)
    if hits_35711 != [1, 3160]:
        raise VerificationViolation(f"d35711_unexpected_hits: {hits_35711}")

    # 3. Exhaustive sweep over ALL 57 minimal subsets of primes <= 31 with v(S) > 71/105 up to 10^min_set_pow10
    min_sets = enumerate_minimal_sets_p31()
    if len(min_sets) != 57:
        raise VerificationViolation(f"minimal_set_count_mismatch: {len(min_sets)}")
    lim_ms = 10**min_set_pow10
    global_max_n = 0
    total_ms_steps = 0
    for S in min_sets:
        hits_S, st_S = sweep_next_D(S, lim_ms)
        total_ms_steps += st_S
        if hits_S and hits_S[-1] > global_max_n:
            global_max_n = hits_S[-1]
        for h in hits_S:
            if h > max_allowed_min_set_n:
                raise VerificationViolation(
                    f"minimal_set_exceeds_max_n: S={S}, n={h} > {max_allowed_min_set_n}"
                )

    return {
        "d357_hits_3_65": len(hits_d357),
        "d357_steps_3_65": steps_d357,
        "d35711_hits_1e300": len(hits_35711),
        "d35711_max_n_1e300": hits_35711[-1],
        "d35711_steps_1e300": steps_35711,
        "minimal_sets_count": len(min_sets),
        "minimal_sets_pow10": min_set_pow10,
        "minimal_sets_global_max_n": global_max_n,
        "minimal_sets_steps": total_ms_steps,
    }


def run_all_checks() -> Dict[str, object]:
    """Run all exact deterministic verification stages and return structured summary."""
    r_kum = verify_kummer_vs_comb(120)
    r_rec = verify_exact_record_3250()
    r_dom = verify_domination_and_ratio()
    r_avg = verify_interval_mean()
    r_bf = verify_nextD_vs_bruteforce(25000)
    r_exh = verify_exhaustive_nextD_sweeps()
    return {
        "kummer": r_kum,
        "record": r_rec,
        "domination": r_dom,
        "interval_mean": r_avg,
        "bruteforce": r_bf,
        "exhaustive": r_exh,
    }


def build_constants(summary: Dict[str, object], script_path: Path) -> Dict[str, object]:
    script_sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
    rec = summary["record"]
    dom = summary["domination"]
    avg = summary["interval_mean"]
    bf = summary["bruteforce"]
    exh = summary["exhaustive"]
    kum = summary["kummer"]
    return {
        "script": script_path.name,
        "script_sha256": script_sha,
        "constants": {
            "KUMMER_PAIRS_CHECKED": str(kum["pairs_checked"]),
            "RECORD_3250_CNT": str(rec["cnt_3250"]),
            "RECORD_3250_W_LO60": str(rec["w_lo_3250"]),
            "RECORD_3250_F_12": f"{rec['f_3250_float']:.12f}",
            "RECORD_3250_B1_6": f"{rec['b1_3250_float']:.6f}",
            "RECORD_3250_B2_6": f"{rec['b2_3250_float']:.6f}",
            "RECORD_3250_B3_6": f"{rec['b3_3250_float']:.6f}",
            "DOMINATION_CHECKS": str(dom["dom_checks"]),
            "SHARP_RATIO_MAX_8": f"{dom['worst_ratio_float']:.8f}",
            "INTERVAL_MEAN_K1_MAX_6": f"{avg['worst_k1_float']:.6f}",
            "INTERVAL_MEAN_WORST_RATIO_4": f"{avg['worst_ratio_float']:.4f}",
            "BF_LIMIT": str(bf["bf_limit"]),
            "BF_HITS": str(bf["hits"]),
            "D357_HITS_3_65": str(exh["d357_hits_3_65"]),
            "D357_STEPS_3_65": str(exh["d357_steps_3_65"]),
            "D35711_HITS_1E300": str(exh["d35711_hits_1e300"]),
            "D35711_MAX_N_1E300": str(exh["d35711_max_n_1e300"]),
            "MINIMAL_SETS_COUNT": str(exh["minimal_sets_count"]),
            "MINIMAL_SETS_PY_EXP10": str(exh["minimal_sets_pow10"]),
            "MINIMAL_SETS_MAX_N": str(exh["minimal_sets_global_max_n"]),
        },
    }


def run_self_test() -> int:
    """Direction-aware self-test: planted faults exit 10 + VIOLATION:, control exits 0 + CONTROL_OK."""
    planted_cases = [
        (
            "tightened_ratio_bound_6_5",
            lambda: verify_domination_and_ratio(
                primes=(3, 5), max_H=30, max_X=100, ratio_bound=Fraction(6, 5)
            ),
        ),
        (
            "tightened_record_3250_threshold",
            lambda: verify_exact_record_3250(
                min_f_threshold=Fraction(1180000000, 1000000000)
            ),
        ),
        (
            "tightened_minimal_set_max_n",
            lambda: verify_exhaustive_nextD_sweeps(
                d357_pow3=65,
                min_set_pow10=12,
                d35711_pow10=30,
                max_allowed_min_set_n=2128931,
            ),
        ),
    ]
    for name, fn in planted_cases:
        failed_as_expected = False
        try:
            fn()
        except VerificationViolation as exc:
            failed_as_expected = True
            print(f"VIOLATION: planted_case={name} detail={exc}")
        if not failed_as_expected:
            print(f"SELF_TEST_ERROR: planted case {name} unexpectedly passed")
            return 1

    # Positive control on the real verification functions with restored bounds
    try:
        verify_domination_and_ratio(
            primes=(3, 5), max_H=30, max_X=100, ratio_bound=Fraction(4, 3)
        )
        verify_exact_record_3250(min_f_threshold=Fraction(1179242905, 1000000000))
        verify_exhaustive_nextD_sweeps(
            d357_pow3=65,
            min_set_pow10=12,
            d35711_pow10=30,
            max_allowed_min_set_n=2128932,
        )
    except VerificationViolation as exc:
        print(f"SELF_TEST_ERROR: positive control failed: {exc}")
        return 1

    print("CONTROL_OK")
    return 0


def run_planted_violation_mode() -> int:
    """Direct planted-violation entrypoint exiting with dedicated code 10 + VIOLATION:."""
    try:
        verify_domination_and_ratio(
            primes=(3, 5), max_H=30, max_X=100, ratio_bound=Fraction(6, 5)
        )
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        return VIOLATION_EXIT
    return 1


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Gate-0 verifier for Erdos #377 compute packet.")
    parser.add_argument("--self-test", action="store_true", help="Run planted-violation + positive-control self-test.")
    parser.add_argument("--plant-violation", action="store_true", help="Exit 10 with VIOLATION: on a planted fault.")
    parser.add_argument("--write-constants", type=str, default="", help="Write constants.json to path.")
    args = parser.parse_args(argv)

    if args.plant_violation:
        return run_planted_violation_mode()
    if args.self_test:
        return run_self_test()

    try:
        summary = run_all_checks()
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        return VIOLATION_EXIT

    rec = summary["record"]
    dom = summary["domination"]
    avg = summary["interval_mean"]
    bf = summary["bruteforce"]
    exh = summary["exhaustive"]
    kum = summary["kummer"]

    print("ERDOS_377_COMPUTE_GATE0_PASS")
    print(
        f"kummer_vs_comb: limit_n={kum['limit_n']} pairs_checked={kum['pairs_checked']}"
    )
    print(
        f"record_3250: cnt={rec['cnt_3250']} w_lo60={rec['w_lo_3250']} "
        f"w_lo60_float={rec['w_lo_3250'] / SCALE:.12f} exact_f={rec['f_3250_float']:.12f} "
        f"B1={rec['b1_3250_float']:.6f} B2={rec['b2_3250_float']:.6f} B3={rec['b3_3250_float']:.6f}"
    )
    print(
        f"domination: checks={dom['dom_checks']} "
        f"max_ratio={dom['worst_ratio_num']}/{dom['worst_ratio_den']} ({dom['worst_ratio_float']:.8f} < 4/3=1.33333333) "
        f"witness={dom['worst_witness']}"
    )
    print(
        f"interval_mean: pairs={avg['checked_pairs']} "
        f"K1_max={avg['worst_k1_float']:.6f} worst_ratio={avg['worst_ratio_float']:.4f}"
    )
    print(
        f"nextD_bruteforce_check: limit={bf['bf_limit']} hits={bf['hits']} steps={bf['steps']}"
    )
    print(
        f"exhaustive_d357_3_65: hits={exh['d357_hits_3_65']} steps={exh['d357_steps_3_65']} fourth_prime_le_log=0"
    )
    print(
        f"exhaustive_d35711_1e300: hits={exh['d35711_hits_1e300']} "
        f"max_n={exh['d35711_max_n_1e300']} steps={exh['d35711_steps_1e300']}"
    )
    print(
        f"exhaustive_minimal_sets_p31: sets={exh['minimal_sets_count']} "
        f"limit=10^{exh['minimal_sets_pow10']} max_n={exh['minimal_sets_global_max_n']} "
        f"steps={exh['minimal_sets_steps']}"
    )

    if args.write_constants:
        out_path = Path(args.write_constants)
        payload = build_constants(summary, Path(__file__).resolve())
        out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
