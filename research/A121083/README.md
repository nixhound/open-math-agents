# A121083 finite counting formula

TripleCount.lean proves three results about the desk definition of [A121083](https://oeis.org/A121083). The gcd of the three coordinates is automatically one. The sequence at index n exactly counts pairs (a,d) between 1 and N = 10ⁿ for which e = ⌊(a²+2)/d⌋ satisfies d·e = a²+2, d ≡ e (mod 2), 2a+d ≤ e and e+d ≤ 2N. The mutually inverse maps take d = c−b and recover b = (e−d)/2, c = (e+d)/2. Restricting to d = 1 gives the unconditional lower bound ⌊(⌊√(2N−3)⌋+1)/2⌋, with truncated natural subtraction at N = 1.

The Lean file does not establish the proposed limit. Ratcliffe and Tschantz's 1997 [paper](https://doi.org/10.1006/jfan.1997.3129) treats the corresponding Lorentzian representation count in Euclidean balls. Its general result warrants checking the specialized coefficient before treating the OEIS limit as a new mathematical result.

## Verify from the repository root

```bash
build=$(mktemp -d)
mkdir -p "$build/OMAStatements"
cp statements/oeis-a121083.lean "$build/OMAStatements/S_oeis_a121083.lean"
cd .oma/formal-conjectures
lake env lean -R "$build" -o "$build/OMAStatements/S_oeis_a121083.olean" "$build/OMAStatements/S_oeis_a121083.lean"
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean ../research/astra-new2/TripleCount.lean' _ "$build"
```

The first command invoking Lean compiles the original desk statement with its proof hole. Each of the three downstream theorems audits to propext, Classical.choice and Quot.sound.
