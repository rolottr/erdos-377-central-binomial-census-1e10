"""Finite consistency checks for interval estimates. No dependence on precomputed prime tables."""
import hashlib
import json
import math
from fractions import Fraction as Q
from pathlib import Path
import sys

COEFF = 4
RHO = Q(2, 3)
MAX_H = 64
MAX_X = 64


def need(ok, message):
    if not ok:
        print("VIOLATION:", message)
        raise SystemExit(10)


def primes(h):
    return [p for p in range(2, h + 1) if all(p % d for d in range(2, math.isqrt(p) + 1))]


def digits(n, p):
    while n:
        n, r = divmod(n, p)
        if 2*r >= p:
            return False
    return True


def expand(i, b, p):
    result, place = 0, 1
    while i:
        i, r = divmod(i, b)
        result += r * place
        place *= p
    return result


def test_carries():
    for n in range(257):
        binom = math.comb(2*n, n)
        product = 1
        for p in primes(2*n):
            power, v = p, 0
            while power <= 2*n:
                v += int(2*(n % power) >= power)
                power *= p
            need(digits(n, p) == (v == 0) == bool(binom % p), f"Kummer {p=} {n=}")
            product *= p**v
        need(product == binom, f"Legendre {n=}")
    for n, expected in [(0, 0), (1, 0), (3, Q(1, 3)), (10, Q(71, 105))]:
        need(sum(Q(1, p) for p in primes(n) if digits(n, p)) == expected, f"value {n=}")
    for p in primes(31)[1:]:
        b = (p+1)//2
        enc = [expand(i, b, p) for i in range(257)]
        need(all(digits(n, p) for n in enc), f"encode {p=}")
        need(all(a < c for a, c in zip(enc, enc[1:])), f"increasing {p=}")
        for i in range(129):
            for j in range(129):
                need(enc[i] + enc[j] <= enc[i+j], f"carry gain {i=} {j=} {p=}")
    for p in primes(31):
        for j in range(1, 10):
            m = p**j
            need(digits(m, p) == (p > 2) and not digits((p-1)*m, p), f"CRT {p=} {j=}")
    need(sum(digits(n, 5) for n in range(8)) * 25 > 8*3*6, "ratio at H=8, p=5")
    need([p for p in primes(199) if digits(45775397187, p)] == [3,5,7,53,71,97,107],
         "benchmark digit set")


def test_budget(h, ps):
    lower = 1
    for p in ps:
        k = h//p
        need(h <= 2*p*k, f"floor {p=} {h=}")
        lower *= p**k
    need(lower <= math.factorial(h) <= h**h, f"factorial {h=}")
    for k in range(1, h.bit_length()+1):
        need(sum(Q(1,p) for p in ps if p**k >= h) <= 2*k, f"power tail {h=} {k=}")


def test_interval(x, h, ps, coeff=COEFF):
    totals = [Q(0)] * (h.bit_length()+1)
    for p in ps:
        k, m = 1, p
        while m*p <= h:
            k, m = k+1, m*p
        good = [i for i in range(h) if digits(x+i, p)]
        count = len(good)
        need(count == len({(i//m, (x+i)%m) for i in good}), f"injectivity {p=} {x=} {h=}")
        need(count <= sum(digits(i,p) for i in range(h)), f"prefix {x=} {h=} {p=}")
        need(count <= (h//m+1)*((p+1)//2)**k, f"box {p=} {x=} {h=}")
        need(count <= 2*h*RHO**k, f"density {p=} {x=} {h=}")
        for depth in range(1,k+1):
            need((k+1)*RHO**k <= (depth+1)*RHO**depth, f"monotone {k=} {depth=}")
            totals[depth] += Q(count,p)
    for depth, mass in enumerate(totals[1:], 1):
        bound = coeff*h*(depth+1)*RHO**depth
        need(mass <= bound, f"mean {x=} {h=} {depth=} {mass=} > {bound=}")
    return totals[1]/h


def self_test():
    try:
        test_interval(3, 3, primes(3), 0)
    except SystemExit as exc:
        if exc.code != 10:
            raise
    else:
        raise SystemExit("plant undetected")
    test_interval(3, 3, primes(3))
    print("CONTROL_OK")


def test_blocks():
    ps = primes(640)
    good = [{p for p in ps if p <= n and digits(n, p)} for n in range(641)]
    unit = math.prod(ps)
    reciprocal = {p: unit//p for p in ps}
    values = [sum(reciprocal[p] for p in row) for row in good]
    full = [0]
    for value in values:
        full.append(full[-1]+value)
    for h in range(33):
        cutoff = sum(reciprocal[p] for p in ps if p <= 4*h)
        for n in range(513):
            above = {p for p in good[n] if 4*h < p}
            right = {p for p in above if n % p < h}
            left = above - right
            for i in range(h+1):
                need(right <= good[n+i] and left <= good[max(0,n-i)], f"common {n=} {h=} {i=}")
            a = sum(reciprocal[p] for p in right)
            b = sum(reciprocal[p] for p in left)
            need(values[n] <= cutoff + 2*max(a,b), f"block {n=} {h=}")
            need(values[n] <= cutoff + min(values[n:n+h+1]) + min(values[max(0,n-h):n+1]),
                 f"syndetic {n=} {h=}")
    for h in range(2,65):
        small = primes(h)
        prefix = sum(values[:h])
        origin = sum(reciprocal[p]*sum(digits(i,p) for i in range(h)) for p in small)
        need(origin <= prefix+unit*len(small), f"correction {h=}")
        fixed = [sum(reciprocal[p] for p in row if p<=h) for row in good]
        cumulative = [0]
        for term in fixed:
            cumulative.append(cumulative[-1]+term)
        for x in range(513):
            need(cumulative[x+h]-cumulative[x] <= origin, f"transfer {x=} {h=}")
            k = 1
            while h**k < x+h-1:
                k += 1
            need(3*(full[x+h]-full[x]) <= unit*h*(16+6*k), f"whole mean {x=} {h=} {k=}")


def main():
    if "--plant" in sys.argv:
        test_interval(3, 3, primes(3), 0)
        return
    if "--self-test" in sys.argv:
        self_test()
        return
    test_carries()
    test_blocks()
    peak = Q(0)
    for h in range(2, MAX_H + 1):
        ps = primes(h)
        test_budget(h, ps)
        for x in range(MAX_X + 1):
            peak = max(peak, test_interval(x,h,ps))
    for h in [80,81,82,124,125,126,255,256,257,728,729,730,1024]:
        ps = primes(h)
        test_budget(h,ps)
        for x in [0,3250,45775397187,3**128-1,10**100+1]:
            test_interval(x,h,ps)
    for k in [1,2,4,8,16,32]:
        bound = COEFF*(k+1)*RHO**k
        print(f"K={k} mean bound={bound} decimal={float(bound):.10g}")
    print(f"box K=1 peak={peak} decimal={float(peak):.9f} slack={float(COEFF*2*RHO-peak):.9f}")
    constants = {"coeff": str(COEFF), "rho": str(RHO), "maxH": str(MAX_H), "maxX": str(MAX_X)}
    if "--constants" in sys.argv:
        data = {"script": "verify.py", "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                "constants": constants}
        Path(__file__).with_name("constants.json").write_text(json.dumps(data, sort_keys=True, indent=2)+"\n")
    print("All finite probes passed")


if __name__ == "__main__":
    main()
