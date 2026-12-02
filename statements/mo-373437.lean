import Mathlib

/-!
# A metric on the six-sphere with curvature signature (6,9)

Source: https://mathoverflow.net/questions/373437
Credit: @nixhound

Use the two stereographic charts of the standard smooth six-sphere. Their transition
on the punctured coordinate space is inversion in the unit sphere. The curvature form
on two-vectors uses the sign convention in which the round sphere has positive curvature.
-/

namespace OMA.S_mo_373437

open scoped BigOperators ContDiff

abbrev I := Fin 6
abbrev E := I → ℝ
abbrev MetricCoeffs := E → Matrix I I ℝ
abbrev PairIndex := {p : I × I // p.1 < p.2}

/-- The ith coordinate direction. -/
def axis (i : I) : E := Pi.single i 1

noncomputable def partialDeriv (i : I) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (axis i)

/-- The transition between stereographic projections from opposite poles. -/
noncomputable def inversion (x : E) : E := fun i => x i / ∑ j, (x j)^2

def smoothMetric (g : MetricCoeffs) : Prop :=
  (∀ i j : I, ContDiff ℝ ∞ (fun x => g x i j)) ∧ ∀ x, (g x).PosDef

/-- The coefficients of the Levi-Civita connection, with upper index k. -/
noncomputable def christoffel (g : MetricCoeffs) (x : E) (k i j : I) : ℝ :=
  (∑ l, (g x)⁻¹ k l * (partialDeriv i (fun y => g y j l) x +
    partialDeriv j (fun y => g y i l) x - partialDeriv l (fun y => g y i j) x)) / 2

/-- On exterior basis elements (i,j) and (k,l), the entry is g(R(eᵢ,eⱼ)eₗ,eₖ). -/
noncomputable def curvature (g : MetricCoeffs) (x : E) : Matrix PairIndex PairIndex ℝ :=
  fun a b =>
    let (i, j) := a.val
    let (k, l) := b.val
    ∑ m, g x k m * (partialDeriv i (fun y => christoffel g y m j l) x -
      partialDeriv j (fun y => christoffel g y m i l) x +
      ∑ h, (christoffel g x m i h * christoffel g x h j l -
        christoffel g x m j h * christoffel g x h i l))

/-- Congruence to six positive and nine negative squares. Both spaces have dimension 15,
so the nonsingular diagonal on the right forces the change of basis to be invertible. -/
def hasSignature (g : MetricCoeffs) (x : E) : Prop :=
  ∃ P : Matrix PairIndex (Fin 6 ⊕ Fin 9) ℝ,
    P.transpose * curvature g x * P = Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))

theorem main :
    ∃ g h : MetricCoeffs, smoothMetric g ∧ smoothMetric h ∧
      (∀ x : E, x ≠ 0 → ∀ i j : I, g x i j =
        ∑ a, ∑ b, h (inversion x) a b * (fderiv ℝ inversion x (axis i)) a *
          (fderiv ℝ inversion x (axis j)) b) ∧
      (∀ x, hasSignature g x) ∧ (∀ x, hasSignature h x) := by
  sorry

end OMA.S_mo_373437
