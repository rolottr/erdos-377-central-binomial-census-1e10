# Finite checks for Erdős #377

Run `./verify_gate0.sh` at the repository root. The script runs both self-tests,
checks that deliberately false inequalities produce exit code 10 and `VIOLATION:`,
then recomputes each `constants.json` in a temporary directory. The messages
from the deliberate failures are expected.

[Local checks](local/verify.py) compare the base-$p$ carry criterion with
literal binomial coefficients through $n=256$. They test interval counts and
reciprocal sums for $2\le H\le64$, $0\le X\le64$, plus selected prime powers,
large shifts, persistence and cutoff corrections.

[Digit searches](compute/verify_377_compute.py) recheck $n=3250$, compare
432,000 shifted counts with their initial intervals, and sample 410 pairs
$(H,K)$ using odd primes up to 2000 satisfying $p^K\le H$.

For a prime set $S$, a hit is a positive integer $n$ with **no** carry in $n+n$
in each base $p\in S$. This test allows $p>n$. Given a candidate, `next_D`
rounds up to the least admissible integer in one base by advancing the prefix
above its highest invalid digit and clearing the suffix. This skips no common hit.
Cycling through the bases either advances the candidate or finds a hit.
The script checks this enumeration against brute force below 25,000 for $3,5,7$.

| Bases | Exclusive upper limit | Result |
|---|---:|---|
| 3, 5, 7 | $3^{65}$ | 163 hits. None has a further carry-free prime $7<q\le\log n$. |
| 3, 5, 7, 11 | $10^{300}$ | 1 and 3160 |
| Each of the 57 inclusion-minimal sets of odd primes through 31 with $\sum_{p\in S}1/p>71/105$ | $10^{100}$ | Largest hit across all sets is 2,128,932. |

The logarithmic cutoff uses the rational lower bound $a=\sum_{k=0}^{18}1/k!<e$.
The script checks $a^{101}\ge3^{65}$ and for each additional carry-free prime
$q\le100$ verifies $n<a^q$. All three searches have finite limits.
