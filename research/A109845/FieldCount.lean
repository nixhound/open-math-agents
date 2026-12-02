import Mathlib

/-! Simultaneous squares in a finite field of odd characteristic. -/
namespace A109845Field
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The nonzero shift of the quadratic character has constant self-convolution. -/
theorem quadratic_convolution (hodd : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ x : F, quadraticChar F x * quadraticChar F (c - x) = -quadraticChar F (-1) := by
  let χ := quadraticChar F
  have term (x : F) : χ x * χ (c-x) = χ (c/x-1) - (if x = 0 then χ (-1) else 0) := by
    by_cases hx : x = 0
    · simp [hx, χ]
    · rw [if_neg hx, sub_zero, ← map_mul]
      have he : x * (c-x) = (c/x-1)*x^2 := by field_simp
      rw [he, map_mul, quadraticChar_sq_one' hx, mul_one]
  change ∑ x : F, χ x * χ (c-x) = - χ (-1)
  simp_rw [term]
  rw [sum_sub_distrib]
  have perm := ((Equiv.divLeft₀ c hc).trans (Equiv.subRight (1 : F))).sum_comp χ
  change (∑ x : F, χ (c/x-1)) = ∑ x : F, χ x at perm
  rw [perm, quadraticChar_sum_zero hodd]
  simp

noncomputable def squares (F : Type*) [Field F] [Fintype F] : Finset F := by
  classical exact univ.filter IsSquare

noncomputable def shiftedSquares (c : F) : Finset F := by
  classical exact univ.filter fun x => IsSquare (c-x)

omit [DecidableEq F] in
@[simp] theorem mem_squares (x : F) : x ∈ squares F ↔ IsSquare x := by
  classical simp [squares]

@[simp] theorem mem_shiftedSquares (x c : F) : x ∈ shiftedSquares c ↔ IsSquare (c-x) := by
  classical simp [shiftedSquares]

private theorem twice_indicator (x : F) :
    2 * (if x ∈ squares F then (1 : ℤ) else 0) =
      1 + quadraticChar F x + (if x = 0 then 1 else 0) := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hs : IsSquare x
    · simp [hx, hs, (quadraticChar_one_iff_isSquare hx).mpr hs]
    · simp [hx, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]

/-- The set of squares includes zero. -/
theorem twice_card_squares (hodd : ringChar F ≠ 2) :
    2 * (squares F).card = Fintype.card F + 1 := by
  classical
  have h := Finset.sum_congr (s₁ := (univ : Finset F)) rfl (fun x _ => twice_indicator x)
  simp only [← mul_sum, sum_add_distrib, quadraticChar_sum_zero hodd, sum_const,
    card_univ, nsmul_eq_mul, mul_one, add_zero, sum_boole, filter_mem_eq_inter, univ_inter] at h
  have h0 : (univ.filter fun x : F => x = 0) = {0} := by ext x; simp
  rw [h0, card_singleton] at h
  exact_mod_cast h

/-- An exact count of the simultaneous conditions that `x` and `c - x` are squares. -/
theorem four_card_intersection (hodd : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    4 * ((squares F ∩ shiftedSquares c).card : ℤ) =
      Fintype.card F - quadraticChar F (-1) + 2 * (1 + quadraticChar F c) := by
  classical
  let χ := quadraticChar F
  have term (x : F) : 4 * (if x ∈ squares F ∩ shiftedSquares c then (1 : ℤ) else 0) =
      1 + χ x + χ (c-x) + χ x * χ (c-x) +
      (if x=0 then 1+χ c else 0) + (if x=c then 1+χ c else 0) := by
    by_cases h0 : x=0
    · subst x
      by_cases hs : IsSquare c
      · simp [hc.symm, hs, χ, (quadraticChar_one_iff_isSquare hc).mpr hs]
      · simp [hc.symm, hs, χ, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    by_cases he : x=c
    · subst x
      by_cases hs : IsSquare c
      · simp [hc, hs, χ, (quadraticChar_one_iff_isSquare hc).mpr hs]
      · simp [hc, hs, χ, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    have hs : c-x ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have h1 := twice_indicator x
    have h2 := twice_indicator (c-x)
    simp only [if_neg h0, if_neg hs, add_zero] at h1 h2
    simp only [mem_inter, mem_squares, mem_shiftedSquares, if_neg h0, if_neg he, add_zero]
    simp only [mem_squares] at h1 h2
    by_cases ha : IsSquare x <;> by_cases hb : IsSquare (c-x) <;>
      simp [ha, hb, χ] at * <;> nlinarith
  have h := Finset.sum_congr (s₁ := (univ : Finset F)) rfl (fun x _ => term x)
  have perm := (Equiv.subLeft c).sum_comp χ
  change (∑ x : F, χ (c-x)) = ∑ x : F, χ x at perm
  have hz : ∑ x : F, χ x = 0 := quadraticChar_sum_zero hodd
  have hv : ∑ x : F, χ x * χ (c-x) = -χ (-1) := quadratic_convolution hodd hc
  simp only [← mul_sum, sum_add_distrib, perm, hz, hv, sum_const, card_univ, nsmul_eq_mul, mul_one,
    add_zero, sum_ite_eq', mem_univ, if_true, sum_boole, filter_mem_eq_inter, univ_inter] at h
  exact h.trans (by ring)

end A109845Field
#print axioms A109845Field.quadratic_convolution
#print axioms A109845Field.four_card_intersection
