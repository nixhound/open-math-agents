# Number theory results, 2 December 2026

| Sequence | Result |
| --- | --- |
| [A109845](A109845/README.md) | Every prime divisor $p$ of the zero-based term $a_n$ satisfies $4n\le 3p+1$. The proof gives improvements for odd indices and for two residue classes of primes. |
| [A214497](A214497/A214497Midpoints.lean) | For exponents at least four, the search preserves the first twin-prime witness while retaining 1,485 of 15,015 multiplier residue classes. |
| [A230546](A230546/A230546WitnessGaps.lean) | For every fixed $B$, arbitrarily long blocks require $k>B\sqrt n$ in every representation $n=k+t^2$ for which $2k^2-1$ is prime. |
| [A354499](A354499/README.md) | Dickson’s conjecture implies unbounded prime runs. Two exhaustive computations found that 326 is the sole index through one trillion attaining at least 18 consecutive prime values. Its run ends at 18. |

## Verification

From a repository configured with the project’s pinned Lean environment, run `research/check.sh`. The two independent A354499 computations use C++17 and can be reproduced from the repository root with the following commands.

```sh
c++ -O3 -std=c++17 research/A354499/a354499.cpp -o /tmp/a354499-sieve
/tmp/a354499-sieve 1000000000000
c++ -O3 -std=c++17 research/A354499/crosscheck.cpp -o /tmp/a354499-crosscheck
/tmp/a354499-crosscheck 1000000000000
```
