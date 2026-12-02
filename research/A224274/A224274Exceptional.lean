import OMAStatements.S_oeis_a224274
import Mathlib.Data.Nat.Choose.Lucas

namespace A224274Exceptional
open OMA.S_oeis_a224274

/-- A residue class obstruction derived from the fourth binary digit in Lucas's theorem. -/
theorem even_of_mod16 {n : ℕ} (hn : 0 < n) (h : n % 16 = 10 ∨ n % 16 = 14) :
    2 ∣ a n := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hn4 : 0 < 4*n := by omega
  have heq : a n = (4*n-1).choose (n-1) := by
    simp [a, Nat.choose_mul_right hn.ne']
  have hl := Choose.choose_modEq_choose_mul_prod_range_choose (p := 2) (n := 4*n-1) (k := n-1) 4
  have top : (4*n-1)/2^3%2 = 0 := by omega
  have bot : (n-1)/2^3%2 = 1 := by omega
  simp only [Finset.prod_range_succ] at hl
  norm_num only [show 2^3=8 by decide] at top bot
  norm_num only [show 2^3=8 by decide] at hl
  rw [top, bot] at hl
  norm_num at hl
  have hd : 2 ∣ (4*n-1).choose (n-1) := by
    exact Int.natCast_dvd_natCast.mp ((Int.modEq_zero_iff_dvd).mp hl)
  simpa only [heq] using hd

/-- The outstanding cofactor 26 is obstructed at 2 for every exponent of 11. -/
theorem eleven_twenty_six (e : ℕ) :
    ¬ a (26*11^e) ≡ 1 [MOD (26*11^e)^3] := by
  have hr : (26*11^e)%16=10 ∨ (26*11^e)%16=14 := by
    induction e with
    | zero => left; decide
    | succ e ih =>
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_mod]
      rcases ih with h|h <;> simp [h]
  have hn : 0 < 26*11^e := by positivity
  have hdiv := even_of_mod16 hn hr
  intro hc
  have hd2 : 2 ∣ (26*11^e)^3 :=
    (show 2 ∣ 26*11^e by exact dvd_mul_of_dvd_left (by decide) _).trans (dvd_pow_self _ (by decide))
  have hm := hc.of_dvd hd2
  have h1 : 2 ∣ 1 := (hm.dvd_iff dvd_rfl).mp hdiv
  norm_num at h1

end A224274Exceptional

#print axioms A224274Exceptional.eleven_twenty_six
