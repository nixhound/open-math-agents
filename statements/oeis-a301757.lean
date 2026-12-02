import Mathlib

/-!
# Optimal determinant values for a 3 × 3 matrix

Source: https://oeis.org/A301757 (Hugo Pfoertner).
The candidate entries are listed in https://oeis.org/A301372. The original optimization
problem in https://oeis.org/A098072 allows all matrices of nonnegative integers.
Credit: @nixhound
-/

namespace OMA.S_oeis_a301757

/-- The entries in A301372, placed in row order before permutation. -/
def candidate : Matrix (Fin 3) (Fin 3) ℕ := !![0, 1, 20; 54, 61, 87; 89, 97, 99]

/-- All signed determinant values obtained by permuting the nine entry positions. -/
def detValues (A : Matrix (Fin 3) (Fin 3) ℕ) : Set ℤ :=
  Set.range fun σ : Equiv.Perm (Fin 3 × Fin 3) =>
    Matrix.det fun i j : Fin 3 => (A (σ (i, j)).1 (σ (i, j)).2 : ℤ)

/-- The candidate realizes the maximum of 10080 distinct determinants, including 5040
positive values. The conjectured minimum possible largest entry of a maximizing matrix is 99. -/
theorem main :
    (detValues candidate).ncard = 10080 ∧
    {d ∈ detValues candidate | 0 < d}.ncard = 5040 ∧
    ∀ A : Matrix (Fin 3) (Fin 3) ℕ,
      (detValues A).ncard ≤ 10080 ∧ ((detValues A).ncard = 10080 → ∃ i j, 99 ≤ A i j) := by
  sorry

end OMA.S_oeis_a301757
