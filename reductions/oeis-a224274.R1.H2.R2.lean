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

/-- For a proper prime power, exclude the local test on the preceding power
at primes at least five. Two and three retain their original local test. -/
def H2 : Prop := ∀ (p e : ℕ), p.Prime → 0 < e →
  ¬ (a (if 3 < p then p^e else p^(e+1)) ≡ 1 [MOD p^(3*(e+1))])

/-- At a mixed composite, find a prime factor at which the local test
fails. At a large prime the argument of a is strictly smaller than n. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ IsPrimePow n →
  ∃ (p e m : ℕ), p.Prime ∧ ¬ p ∣ m ∧ n = p^(e+1)*m ∧
    ¬ (a (if 3 < p then p^e*m else n) ≡ 1 [MOD p^(3*(e+1))])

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
    apply powers p e hp he
    simpa using localTest p e 1 hp (by simp)
  · obtain ⟨p,e,m,hp,_,shape,fail⟩ := mixed n hn pp
    exact fail (localTest p e m hp shape)

end OMA.R_oeis_a224274_R1_H2_R2
