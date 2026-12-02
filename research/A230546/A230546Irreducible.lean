import Mathlib

/-! Irreducibility of the candidate polynomial for every input of OEIS A230546. -/
namespace A230546.IrreducibleQuartic
open Polynomial

private theorem factor_unit (f : ℤ[X]) (hc : IsUnit f.leadingCoeff)
    (hm : IsUnit (f.map (Int.castRingHom (ZMod 2)))) : IsUnit f := by
  have hd := natDegree_eq_zero_of_isUnit hm
  rw [natDegree_map_eq_of_isUnit_leadingCoeff _ hc] at hd
  have he : f = C f.leadingCoeff := by simpa [leadingCoeff, hd] using eq_C_of_natDegree_eq_zero hd
  exact he ▸ hc.map C

/-- The factorization obstruction works for any polynomial whose leading
coefficient is 2 and whose reduction modulo 2 is a unit. -/
theorem irreducible_of_leading_two (f : ℤ[X]) (h : f.leadingCoeff = 2)
    (hm : IsUnit (f.map (Int.castRingHom (ZMod 2)))) : Irreducible f := by
  constructor
  · intro hu
    have hl := hu.map (leadingCoeffHom (R := ℤ))
    change IsUnit f.leadingCoeff at hl
    rw [h] at hl
    exact (by norm_num : Prime (2:ℤ)).not_isUnit hl
  · intro a b hab
    rw [hab, leadingCoeff_mul] at h
    rw [hab, Polynomial.map_mul, IsUnit.mul_iff] at hm
    have hp : Irreducible (2:ℤ) := (by norm_num : Prime (2:ℤ)).irreducible
    rcases hp.isUnit_or_isUnit h.symm with ha | hb
    · exact Or.inl (factor_unit a ha hm.1)
    · exact Or.inr (factor_unit b hb hm.2)

/-- For every integer input, the quartic in the square-root variable is irreducible. -/
theorem candidate_irreducible (n : ℤ) :
    Irreducible (C (2:ℤ) * (X^2-C n)^2 - 1) := by
  apply irreducible_of_leading_two
  · have hm := (monic_X_pow_sub_C n (by decide : 2 ≠ 0)).pow 2
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one]
    rw [degree_one, degree_C_mul (by decide : (2:ℤ) ≠ 0)]
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_pow, natDegree_X_pow_sub_C]
    decide
  · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_one]
    rw [show (Int.castRingHom (ZMod 2)) 2 = 0 by decide, C_0, zero_mul, zero_sub]
    exact isUnit_one.neg

end A230546.IrreducibleQuartic
#print axioms A230546.IrreducibleQuartic.candidate_irreducible
