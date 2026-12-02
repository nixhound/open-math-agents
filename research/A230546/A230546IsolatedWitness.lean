import Mathlib

/-! Simultaneous isolation of explicit representations for OEIS A230546. -/
namespace A230546.IsolatedWitness

open Finset

private def q (c j : ℕ) : ℕ := 2 * ((c : ℤ) - (j : ℤ)^2).natAbs ^ 2 - 1
private def period (B : ℕ) := ∏ c ∈ Icc 6 7, ∏ j ∈ range (B+1), q c j

private theorem dist_large {c : ℕ} (hc : c ∈ Icc 6 7) (j : ℕ) :
    2 ≤ ((c : ℤ) - (j : ℤ)^2).natAbs := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hc
  by_cases hj : j ≤ 2
  · interval_cases c <;> interval_cases j <;> decide
  · have hs := Nat.pow_le_pow_left (show 3 ≤ j by omega) 2
    norm_num at hs
    have hs' : (9:ℤ) ≤ (j:ℤ)^2 := by exact_mod_cast hs
    have h : (c:ℤ) - (j:ℤ)^2 ≤ -2 := by omega
    omega

private theorem q_large {c : ℕ} (hc : c ∈ Icc 6 7) (j : ℕ) : 1 < q c j := by
  have h := Nat.pow_le_pow_left (dist_large hc j) 2
  norm_num at h
  unfold q
  omega

private theorem excludes {T t c j k x : ℕ} (hc : c ∈ Icc 6 7) (hT : q c j ∣ T)
    (hx : q c j ∣ x) (ht : t = x+j ∨ t+j=x) (hs : k + t^2 = T^2+c)
    (hp : (2*k^2-1).Prime) : k = ((c : ℤ) - (j : ℤ)^2).natAbs := by
  let w := ((c : ℤ) - (j : ℤ)^2).natAbs
  let p := q c j
  have hw : 2 ≤ w := dist_large hc j
  have hp' : 1 < p := q_large hc j
  have hz : (T : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff T p).mpr hT
  have hxz : (x : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x p).mpr hx
  have hts : (t : ZMod p)^2 = (j : ZMod p)^2 := by
    rcases ht with rfl | hh
    · simp [hxz]
    · have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hh
      push_cast at hcast
      rw [hxz] at hcast
      linear_combination ((t:ZMod p)-j) * hcast
  have h := congrArg (fun n : ℕ => (n : ZMod p)) hs
  push_cast at h
  rw [hz,hts] at h
  have hk : (k : ZMod p) = (c:ZMod p) - (j:ZMod p)^2 := by linear_combination h
  have hws : (w:ZMod p)^2 = ((c:ZMod p)-(j:ZMod p)^2)^2 := by
    have hh : (w : ℤ)^2 = ((c : ℤ)-(j:ℤ)^2)^2 := by simp [w, sq_abs]
    exact_mod_cast congrArg (fun n : ℤ => (n : ZMod p)) hh
  have hww : 1 ≤ 2*w^2 := by nlinarith [Nat.mul_le_mul hw hw]
  have hkk : 1 ≤ 2*k^2 := by have := hp.two_le; omega
  have h0 := ZMod.natCast_self p
  change ((2*w^2-1 : ℕ): ZMod p) = 0 at h0
  have hdvd : p ∣ 2*k^2-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sub hkk, Nat.cast_sub hww, Nat.cast_one, Nat.cast_mul, Nat.cast_two,
      Nat.cast_pow, hws, hk] using h0
  have he := hp.eq_one_or_self_of_dvd p hdvd
  change 2*w^2-1 = 1 ∨ 2*w^2-1 = 2*k^2-1 at he
  have hd : 2*w^2-1 > 1 := hp'
  have hsq : w^2=k^2 := by omega
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hsq.symm

/-- For every grid denominator `Q`, radius `B`, and threshold `N`, two
consecutive inputs `(Q*U)²+6` and `(Q*U)²+7` both have explicit prime
representations. In every radius-`B` window about a grid point `i*U`, the
only possible square root in a representation is the displayed root `Q*U`.
The window conclusion holds for all grid points simultaneously. -/
theorem isolated_on_rational_grids (Q B N : ℕ) (hQ : 0 < Q) :
    ∃ U : ℕ, N < U ∧ 2*B < U ∧ ∀ c ∈ Icc 6 7,
      (2*c^2-1).Prime ∧ ∀ k t : ℕ, k+t^2=(Q*U)^2+c → (2*k^2-1).Prime →
        (∃ i j : ℕ, j ≤ B ∧ (t=i*U+j ∨ t+j=i*U)) → k=c ∧ t=Q*U := by
  let P := period B
  have hP : 0 < P := by
    apply prod_pos
    intro c hc
    apply prod_pos
    intro j _
    exact lt_trans Nat.zero_lt_one (q_large hc j)
  let U := (N+2*B+B^2+9)*P
  let T := Q*U
  have hU : N+2*B+B^2+9 ≤ U := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N+2*B+B^2+9) hP
  have hUT : U ≤ T := by simpa [T] using Nat.mul_le_mul_right U hQ
  refine ⟨U, by omega, by omega, ?_⟩
  intro c hc
  obtain ⟨hcl,hcu⟩ := mem_Icc.mp hc
  constructor
  · interval_cases c <;> norm_num
  intro k t hs hp ⟨i,j,hj,ht⟩
  change k+t^2 = T^2+c at hs
  have hdiv : q c j ∣ P :=
    (dvd_prod_of_mem (q c) (mem_range.mpr (by omega : j < B+1))).trans
      (dvd_prod_of_mem (fun c => ∏ j ∈ range (B+1), q c j) hc)
  have hdU : q c j ∣ U := hdiv.trans (dvd_mul_left _ _)
  have he := excludes hc (hdU.trans (dvd_mul_left _ Q)) (hdU.trans (dvd_mul_left _ i)) ht hs hp
  have hjB := Nat.pow_le_pow_left hj 2
  have hjBint : (j:ℤ)^2 ≤ (B^2:ℕ) := by exact_mod_cast hjB
  have hjpos := sq_nonneg (j:ℤ)
  have hk : k ≤ 7+B^2 := by omega
  have hroot : t=T := by
    rcases lt_trichotomy t T with hl | heq | hu
    · have hsq := Nat.pow_le_pow_left (show t+1 ≤ T by omega) 2
      have hgap : t^2 + T ≤ T^2 := by nlinarith [Nat.mul_le_mul hl (show t+1 ≤ T by omega)]
      omega
    · exact heq
    · have hsq := Nat.pow_le_pow_left (show T+1 ≤ t by omega) 2
      nlinarith
  exact ⟨by rw [hroot] at hs; omega, hroot⟩

end A230546.IsolatedWitness

#print axioms A230546.IsolatedWitness.isolated_on_rational_grids
