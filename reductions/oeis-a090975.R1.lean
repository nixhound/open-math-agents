import OMAStatements.S_oeis_a090975
import Mathlib.NumberTheory.Bertrand

/-! A composite distance from the closest prime below `n!` has no prime divisor at
most `n`. This observation appears in the desk notes of @perturbedmuffin and
@csqNULL. We separate two-prime obstructions from those with at least three
prime factors, and give a finite interval certificate as the first step. -/
namespace OMA.R_oeis_a090975_R1

open OMA.S_oeis_a090975

/-- A finite collection of prime witnesses near factorials. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 30 → ∃ p : ℕ,
  p.Prime ∧ n < p ∧ p ≤ n.factorial + 1 ∧ n.factorial < p + (n + 1)^2

/-- A semiprime distance cannot give the last prime up to `n!+1`. -/
def H2 : Prop := ∀ n p u v : ℕ, 30 < n → p.Prime → n < p → u.Prime → v.Prime →
  n < u → u ≤ v → p + u*v = n.factorial → ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ n.factorial + 1

/-- A distance having three or more prime factors cannot give the last prime.
The two smallest prime factors, counted with multiplicity, can serve as `u` and `v`. -/
def H3 : Prop := ∀ n p u v w : ℕ, 30 < n → p.Prime → n < p → u.Prime → v.Prime →
  n < u → u ≤ v → v ≤ w → p + u*v*w = n.factorial →
  ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ n.factorial + 1

private theorem index_le {n p : ℕ} (hp : p.Prime) (hle : p ≤ n.factorial + 1) :
    a n ≤ n.factorial + 1 - p :=
  Nat.sInf_le (s := {k : ℕ | (n.factorial+1-k).Prime})
    (show (n.factorial+1-(n.factorial+1-p)).Prime by rwa [Nat.sub_sub_self hle])

private theorem closest {n : ℕ} (hn : 3 ≤ n) :
    let p := n.factorial + 1 - a n
    p.Prime ∧ n < p ∧ ∀ q : ℕ, q.Prime → q ≤ n.factorial + 1 → q ≤ p := by
  obtain ⟨b,hb,hnb,hb₂⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have h₂ : 2*n ≤ n.factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hm : 2 ≤ m.factorial := (Nat.one_lt_factorial.mpr (by omega))
    rw [Nat.factorial_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hm
  have hbl : b ≤ n.factorial + 1 := by omega
  have ha := index_le hb hbl
  have hmem : (n.factorial + 1 - a n).Prime :=
    Nat.sInf_mem (s := {k : ℕ | (n.factorial + 1 - k).Prime})
      ⟨n.factorial+1-b, by change (n.factorial+1-(n.factorial+1-b)).Prime; rwa [Nat.sub_sub_self hbl]⟩
  refine ⟨hmem, by omega, ?_⟩
  intro q hq hqle
  have := index_le hq hqle
  omega

private theorem large_factor {n p d q : ℕ} (hp : p.Prime) (hnp : n < p)
    (heq : p + d = n.factorial) (hq : q.Prime) (hqd : q ∣ d) : n < q := by
  by_contra! hle
  have hf := Nat.dvd_factorial hq.pos hle
  rw [← heq] at hf
  have hqp : q ∣ p := (Nat.dvd_add_left hqd).mp hf
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
  omega

/-- A prime witness in this one-sided interval certifies the OEIS claim at `n`. -/
theorem window {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hle : p ≤ n.factorial+1)
    (hnear : n.factorial < p + (n+1)^2) :
    ((a n : ℤ)-1).natAbs = 1 ∨ ((a n : ℤ)-1).natAbs.Prime := by
  have ⟨hb, hnb, hmax⟩ := closest hn
  have hpb := hmax p hp hle
  cases ha : a n with
  | zero => simp
  | succ d =>
    have hcast : (((d+1 : ℕ) : ℤ)-1).natAbs = d := by simp
    rw [hcast]
    by_contra! h
    have hb' : (n.factorial - d).Prime := by simpa [ha] using hb
    have hle' : d ≤ n.factorial := by simp [ha] at hnb; omega
    have heq : n.factorial-d+d = n.factorial := Nat.sub_add_cancel hle'
    have hrough := large_factor hb' (by simpa [ha] using hnb) heq
      (Nat.minFac_prime h.1) (Nat.minFac_dvd d)
    have hdpos : 0 < d := by
      by_contra! hz
      have hd : d = 0 := by omega
      have h₂ : n < 2 := by simpa [hd] using hrough
      omega
    have hs := Nat.minFac_sq_le_self hdpos h.2
    have hs' := Nat.pow_le_pow_left (show n+1 ≤ d.minFac by omega) 2
    simp [ha] at hpb
    omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a090975.main := by
  intro h₁ h₂ h₃ n
  by_cases hn : n < 3
  · have hp : (n.factorial+1).Prime := by interval_cases n <;> decide
    have hz := index_le hp (le_refl _)
    have : a n = 0 := by omega
    simp [this]
  by_cases hf : n ≤ 30
  · obtain ⟨p,hp,_,hle,hnear⟩ := h₁ n (by omega) hf
    exact window (by omega) hp hle hnear
  have ⟨hp, hnp, hmax⟩ := closest (show 3 ≤ n by omega)
  cases ha : a n with
  | zero => simp
  | succ d =>
    have hcast : (((d+1 : ℕ) : ℤ)-1).natAbs = d := by simp
    change (((d+1 : ℕ) : ℤ)-1).natAbs = 1 ∨ (((d+1 : ℕ) : ℤ)-1).natAbs.Prime
    rw [hcast]
    by_contra! h
    simp [ha] at hp hnp hmax
    let p := n.factorial-d
    have hpd : p+d = n.factorial := by dsimp [p]; omega
    let u := d.minFac
    have hu : u.Prime := Nat.minFac_prime h.1
    have hud : u ∣ d := Nat.minFac_dvd _
    have hnu := large_factor hp hnp hpd hu hud
    have hdpos : 0 < d := by
      by_contra! hz
      have hd : d = 0 := by omega
      have h₂ : n < 2 := by simpa [u, hd] using hnu
      omega
    let t := d / u
    have hut : u*t = d := Nat.mul_div_cancel' hud
    have hule : u ≤ t := Nat.minFac_le_div hdpos h.2
    have hex : ∃ q : ℕ, q.Prime ∧ p < q ∧ q ≤ n.factorial + 1 := by
      by_cases ht : t.Prime
      · exact h₂ n p u t (by omega) hp hnp hu ht hnu hule (by rw [hut, hpd])
      let v := t.minFac
      have hup := hu.two_le
      have hv : v.Prime := Nat.minFac_prime (by omega)
      have hvt : v ∣ t := Nat.minFac_dvd _
      have hvd : v ∣ d := hut ▸ dvd_mul_of_dvd_right hvt u
      have huv : u ≤ v := Nat.minFac_le_of_dvd hv.two_le hvd
      have hvw : v ≤ t/v := Nat.minFac_le_div (by omega) ht
      exact h₃ n p u v (t/v) (by omega) hp hnp hu hv hnu huv hvw
        (by rw [Nat.mul_assoc, Nat.mul_div_cancel' hvt, hut, hpd])
    obtain ⟨q,hq,hpq,hql⟩ := hex
    exact (not_lt_of_ge (hmax q hq hql)) hpq

end OMA.R_oeis_a090975_R1
