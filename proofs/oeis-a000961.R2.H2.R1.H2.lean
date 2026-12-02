import OMAReductions.R_oeis_a000961_R2_H2_R1

/-! A finite product exceeds the product of its decremented factors by at
most the sum of all the products with one factor omitted. -/

open Finset

private theorem product_bound (T : Finset ℕ) (positive : ∀ r ∈ T, 1 ≤ r) :
    (∏ r ∈ T, (r : ℤ)) ≤ (∏ r ∈ T, ((r : ℤ) - 1)) +
      ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have pos r (hr : r ∈ T) := positive r (mem_insert_of_mem hr)
    have hprod : (∏ r ∈ T, ((r : ℤ) - 1)) ≤ ∏ r ∈ T, (r : ℤ) :=
      prod_le_prod (fun r hr => by have := pos r hr; omega) (fun _ _ => by omega)
    have erase (r) (hr : r ∈ T) : (∏ q ∈ (insert x T).erase r, (q : ℤ)) =
        x * ∏ q ∈ T.erase r, (q : ℤ) := by
      have hxr : r ≠ x := fun e => hx (e ▸ hr)
      rw [erase_insert_of_ne hxr.symm, prod_insert]
      exact fun h => hx (mem_of_mem_erase h)
    rw [prod_insert hx, prod_insert hx, sum_insert hx, erase_insert hx,
      sum_congr rfl erase, ← mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left (ih pos) (Nat.cast_nonneg (α := ℤ) x), hprod]

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ primes
  exact product_bound T fun r hr => (primes r hr).1.one_le
