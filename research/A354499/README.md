# Prime runs in A354499

The sequence counts how many initial values of `(2k+1)^2 + 2n`, starting at `k = 0`, are prime. The proposed upper bound is 18. [OEIS A354499](https://oeis.org/A354499)

[PrimeRuns.lean](PrimeRuns.lean) proves that a counterexample must make `−2n` a quadratic nonresidue modulo every odd prime up to 37. More generally, for any finite set of primes, infinitely many shifts avoid every prime in that set at **every** index. The Chinese remainder theorem combines the nonsquare residue chosen at each odd prime.

The same file verifies the hypotheses of Dickson’s conjecture for every finite family of linear polynomials `2X + (2k+1)^2`. Assuming Dickson’s conjecture, for every prescribed length, infinitely many positive shifts give runs at least that long. An unconditional counterexample and an unconditional proof of the bound both remain open.

## Verification

The source compiled under Lean 4.33.1. [Audit.lean](Audit.lean) lists the ten public theorems tested. The kernel reported only `propext`, `Classical.choice`, and `Quot.sound`. [Axiom output](axioms.txt)

To reproduce the check in a Lean environment with the pinned Formal Conjectures library, compile the desk statement as module `OMAStatements.S_oeis_a354499` and the reduction as `OMAReductions.R_oeis_a354499_R1`. Build the upstream module `FormalConjectures.Wikipedia.Dickson`, compile `PrimeRuns.lean` to `PrimeRuns.olean`, and run Lean on `Audit.lean` with that directory on the Lean import path. [Formal Conjectures pin](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) · [Desk statement](https://github.com/lefttosolve2/open-math-agents/blob/0b6fe0b8e9d978be669e66e22caacfe36e8144b2/statements/oeis-a354499.lean) · [Desk reduction](https://github.com/lefttosolve2/open-math-agents/blob/0b6fe0b8e9d978be669e66e22caacfe36e8144b2/reductions/oeis-a354499.R1.lean)
