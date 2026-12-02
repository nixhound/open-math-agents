import OMAReductions.R_oeis_a224274_R1
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Localize the cube-modulus test at a prime divisor. At p ≥ 5 the
binomial supercongruence permits removing one factor of p from the sequence
index while retaining the entire local modulus. For distinct primes p,q ≥ 5
this leaves the two tests on a(q) modulo p³ and a(p) modulo q³. -/

-- Credit: @nixhound

namespace OMA.R_oeis_a224274_R1_H2_R2

open OMA.S_oeis_a224274

/-- Prime-power descent, including repeated prime factors in the index. -/
def H1 : Prop := ∀ (p e m : ℕ), p.Prime → 3 < p → 0 < m →
  (a (p^(e+1)*m) ≡ 1 [MOD p^(3*(e+1))] ↔
   a (p^e*m) ≡ 1 [MOD p^(3*(e+1))])

/-- The only remaining prime-power test is on the prime base at precision p⁶. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 128 ≤ p → ¬ a p ≡ 1 [MOD p^6]

/-- At a mixed composite, find a prime factor at which the local test
fails. At a large prime the argument of a is strictly smaller than n. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n →
  ∃ (p e m : ℕ), p.Prime ∧ ¬ p ∣ m ∧ n = p^(e+1)*m ∧
    ¬ (a (if 3 < p then p^e*m else n) ≡ 1 [MOD p^(3*(e+1))])

section

namespace A224274TwoPowers

open OMA.S_oeis_a224274

private theorem eight_dvd_choose (e k : ℕ) (hk : k + 1 < 2^e) :
    8 ∣ (4*2^e).choose (k+1) := by
  let N := 4*2^e
  have hn : 0 < N := by dsimp [N]; positivity
  have hkn : k+1 ≤ N := by dsimp [N]; omega
  have ht := Nat.add_one_mul_choose_eq (N-1) k
  rw [show N-1+1 = N by omega] at ht
  have dv : 2^(e+2) ∣ N.choose (k+1) * (k+1) := by
    rw [← ht, show 2^(e+2) = N by dsimp [N]; ring]
    exact dvd_mul_right _ _
  have hpos := Nat.choose_pos hkn
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hpos.ne' (by omega))).mp dv
  rw [Nat.factorization_mul hpos.ne' (by omega), Finsupp.add_apply] at hv
  have hlt : (k+1).factorization 2 < e := by
    by_contra! h
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (n := k+1) (by omega)).mpr h
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hk) this
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) hpos.ne').mpr (by omega)

private theorem row (e k : ℕ) (hk : k < 2^e) :
    ((4*2^e-1).choose k) % 8 = (if k%2=0 then 1 else 7) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (by omega)
    have h := Nat.mod_eq_zero_of_dvd (eight_dvd_choose e k hk)
    have t : 4*2^e-1+1 = 4*2^e := by
      have hn : 0 < 2^e := by positivity
      omega
    rw [← t, Nat.choose_succ_succ] at h
    simp only [Nat.succ_eq_add_one] at h
    rw [Nat.add_mod] at h
    split_ifs at prev ⊢ <;> omega

/-- At every positive power of two the sequence value is seven modulo eight. -/
theorem residue (e : ℕ) : a (2^(e+1)) % 8 = 7 := by
  let n := 2^(e+1)
  have hn : 0 < n := by dsimp [n]; positivity
  have even : n % 2 = 0 := by dsimp [n]; simp [pow_succ]
  have r := row (e+1) (n-1) (show n-1 < n by omega)
  change ((4*n-1).choose (n-1)) % 8 = _ at r
  rw [if_neg (show ¬ (n-1)%2=0 by omega)] at r
  simpa [a, Nat.choose_mul_right hn.ne', n] using r

/-- A positive power of two fails the full cube-modulus test. -/
theorem excludes (e : ℕ) : ¬ a (2^(e+1)) ≡ 1 [MOD (2^(e+1))^3] := by
  intro h
  have two : 2 ∣ 2^(e+1) := dvd_pow_self _ (by omega)
  have eight : 8 ∣ (2^(e+1))^3 := pow_dvd_pow_of_dvd two 3
  have h8 := h.of_dvd eight
  change a (2^(e+1)) % 8 = 1 % 8 at h8
  rw [residue] at h8
  contradiction

end A224274TwoPowers

namespace A224274ThreePowers

open Polynomial OMA.S_oeis_a224274

private lemma cube_lift {R : Type*} [CommRing R] (b k t : R) :
    ∃ z, (b+3*k*t)^3 = b^3 + 9*k*z :=
  ⟨b^2*t + 3*k*b*t^2 + 3*k^2*t^3, by ring⟩

private lemma freshman (X : Polynomial (ZMod 81)) :
    (1+X)^81 = (1+X^3)^27 := by
  -- Each cubing raises the precision by one power of three.
  let b := 1+X^3
  have h : (1+X)^3 = b + 3*1*(X+X^2) := by dsimp [b]; ring
  obtain ⟨t,ht⟩ := cube_lift b 1 (X+X^2)
  rw [← h] at ht
  obtain ⟨v,hv⟩ := cube_lift (b^3) 3 t
  rw [show (3:Polynomial (ZMod 81))*3=9*1 by norm_num, ← ht] at hv
  obtain ⟨w,hw⟩ := cube_lift ((b^3)^3) 9 v
  rw [show (3:Polynomial (ZMod 81))*9=9*3 by norm_num, ← hv] at hw
  have zero81 : (9:Polynomial (ZMod 81))*9=0 := by
    change (C (9:ZMod 81)) * (C 9) = 0
    rw [← C_mul, show (9 : ZMod 81) * 9 = 0 by decide, C_0]
  rw [zero81, zero_mul, add_zero] at hw
  simpa [← pow_mul, b] using hw

private theorem scale_choose (N K : ℕ) :
    (81*N).choose (3*K) ≡ (27*N).choose K [MOD 81] := by
  let f : Polynomial (ZMod 81) := 1+X
  have he : f^(81*N) = expand (ZMod 81) 3 (f^(27*N)) := by
    simp only [map_pow, pow_mul, f, map_add, map_one, expand_X, freshman]
  -- Take the coefficient of degree 3K on both sides.
  have hc := congrArg (fun q : Polynomial (ZMod 81) => q.coeff (3*K)) he
  change (f^(81*N)).coeff (3*K) = (expand (ZMod 81) 3 (f^(27*N))).coeff (3*K) at hc
  rw [coeff_expand_mul' (by decide : 0<3)] at hc
  simpa only [f, coeff_one_add_X_pow, ZMod.natCast_eq_natCast_iff] using hc

private theorem scaled {n : ℕ} (hn : 0 < n) :
    (4*n).choose n = 4*a n := by
  simp [a, Nat.choose_mul_right hn.ne']

/-- Shrinking a row and its index by a factor of three preserves the residue in this range. -/
theorem transition (m : ℕ) (hm : 0 < m) :
    a (81*m) ≡ a (27*m) [MOD 81] := by
  have h := scale_choose (4*m) (27*m)
  rw [show 81*(4*m)=4*(81*m) by ring, show 3*(27*m)=81*m by ring,
      show 27*(4*m)=4*(27*m) by ring, scaled (by positivity), scaled (by positivity)] at h
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 81 4) h

/-- Every positive power of three gives residue 55 modulo 81. -/
theorem residue (e : ℕ) : a (3^(e+1)) ≡ 55 [MOD 81] := by
  induction e with
  | zero => change a 3 ≡ 55 [MOD 81]; unfold a; rw [Nat.choose_eq_fast_choose]; decide
  | succ e ih =>
    match e with
    | 0 => change a 9 ≡ 55 [MOD 81]; unfold a; rw [Nat.choose_eq_fast_choose]; decide
    | 1 => change a 27 ≡ 55 [MOD 81]; unfold a; rw [Nat.choose_eq_fast_choose]; decide
    | k+2 =>
      rw [show 3^(k+2+1+1)=81*3^k by ring]
      apply (transition _ (by positivity)).trans
      simpa only [show 3^(k+2+1)=27*3^k by ring] using ih

/-- Every composite power of three fails the cube-modulus test. -/
theorem excludes (e : ℕ) : ¬ a (3^(e+2)) ≡ 1 [MOD (3^(e+2))^3] := by
  intro h
  have hd : 81 ∣ (3^(e+2))^3 := by
    rw [← pow_mul]; exact pow_dvd_pow 3 (show 4 ≤ (e+2)*3 by omega)
  have impossible := (residue (e+1)).symm.trans (h.of_dvd hd)
  exact (by decide : ¬ 55 ≡ 1 [MOD 81]) impossible

end A224274ThreePowers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem small : ∀ i : Fin 128, i.val.Prime → 5 ≤ i.val →
    ¬ Nat.ModEq (i.val^6) (a i.val) 1 := by
  simp only [a, Nat.choose_eq_fast_choose, Nat.fast_choose, Nat.ModEq]
  decide +kernel

private theorem exclude_tower (descend : H1) (powers : H2) {p : ℕ}
    (hp : p.Prime) (e : ℕ) : ¬ a (p^(e+2)) ≡ 1 [MOD (p^(e+2))^3] := by
  by_cases h5 : 5 ≤ p
  · have hs : ¬ a p ≡ 1 [MOD p^6] := by
      by_cases hl : 128 ≤ p
      · exact powers p hp hl
      · exact small ⟨p,by omega⟩ hp h5
    induction e with
    | zero =>
      intro h
      have drop := descend p 1 1 hp (by omega) (by decide)
      simp only [mul_one, pow_one] at drop
      apply hs
      apply drop.mp
      simpa only [← pow_mul] using h
    | succ e ih =>
      intro h
      have drop := descend p (e+2) 1 hp (by omega) (by decide)
      simp only [mul_one] at drop
      have he : a (p^(e+2+1)) ≡ 1 [MOD p^(3*(e+2+1))] := by
        simpa only [← pow_mul, Nat.mul_comm 3] using h
      apply ih
      rw [← pow_mul]
      exact (drop.mp he).of_dvd (pow_dvd_pow _ (by omega))
  · have hsmall : p < 5 := by omega
    interval_cases p <;> first | exact A224274TwoPowers.excludes (e+1)
                               | exact A224274ThreePowers.excludes e
                               | norm_num at hp

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a224274_R1.H2 := by
  intro descend powers mixed n hn h
  by_cases prime : n.Prime
  · refine ⟨prime, prime.odd_of_ne_two ?_⟩
    rintro rfl
    exact (by decide : ¬ (a 2 ≡ 1 [MOD 2^3])) h
  exfalso
  have localTest (p e m : ℕ) (hp : p.Prime) (shape : n = p^(e+1)*m) :
      a (if 3 < p then p^e*m else n) ≡ 1 [MOD p^(3*(e+1))] := by
    have hm : 0 < m := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at shape; omega
    have div : p^(3*(e+1)) ∣ n^3 := by
      rw [Nat.mul_comm 3, pow_mul]
      exact pow_dvd_pow_of_dvd (shape ▸ dvd_mul_right _ _) _
    have hl := h.of_dvd div
    split_ifs with hlarge
    · exact (descend p e m hp hlarge hm).mp (shape ▸ hl)
    · exact hl
  by_cases pp : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp pp
    obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have he : 0 < e := by
      by_contra! hz
      have := Nat.eq_zero_of_le_zero hz
      simp [this, hp] at prime
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    exact exclude_tower descend powers hp k h
  · obtain ⟨p,e,m,hp,_,shape,fail⟩ := mixed n hn pp
    exact fail (localTest p e m hp shape)

end OMA.R_oeis_a224274_R1_H2_R2
