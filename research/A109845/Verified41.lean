import FormalConjectures.OEIS.«109845»
import Mathlib

/-! A certificate computes one transient and one period of the modular sequence.
The growth, square bounds, modular recurrence and periodicity lemmas below are
from the repository reduction OeisA109845.conjecture.R1.H2.R1 by galkatz373. -/
namespace A109845ExponentSieve
open OeisA109845

private theorem growth (j : ℕ) : j + 3 ≤ a (j + 1) := by
  induction j with
  | zero => decide
  | succ j ih =>
    set x := a (j + 1)
    have hx : 3 ≤ x := by omega
    by_cases h : j % 2 = 0
    · have hnext : a (j + 2) = x * x - (x + 1) := by simp [a, h, x]
      rw [hnext]
      have h2x : 2 * x + 2 ≤ x * x := by nlinarith only [hx]
      omega
    · have hnext : a (j + 2) = x * x + x + 1 := by simp [a, h, x]
      rw [hnext]
      nlinarith only [ih, hx]

private theorem between_squares (j : ℕ) : ∃ b : ℕ, b ^ 2 < a (j + 2) ∧ a (j + 2) < (b + 1) ^ 2 := by
  set x := a (j + 1)
  have hx : 3 ≤ x := by have := growth j; omega
  by_cases h : j % 2 = 0
  · have hnext : a (j + 2) = x * x - (x + 1) := by simp [a, h, x]
    have hle : x + 1 ≤ x * x := by nlinarith only [hx]
    refine ⟨x - 1, ?_, ?_⟩
    · rw [hnext]
      zify [show 1 ≤ x by omega, hle]
      nlinarith only [hx]
    · rw [hnext, show x - 1 + 1 = x by omega]
      zify [hle]
      nlinarith only [hx]
  · have hnext : a (j + 2) = x * x + x + 1 := by simp [a, h, x]
    refine ⟨x, ?_, ?_⟩ <;> rw [hnext] <;> nlinarith only [hx]

private theorem odd_exponent {j p e : ℕ} (heq : a (j + 2) = p ^ e) : Odd e := by
  by_contra hnot
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hnot
  obtain ⟨b, hlo, hhi⟩ := between_squares j
  rw [heq, pow_add] at hlo hhi
  by_cases hle : p ^ k ≤ b
  · have := Nat.mul_le_mul hle hle
    nlinarith only [hlo, this]
  · have hge : b + 1 ≤ p ^ k := by omega
    have := Nat.mul_le_mul hge hge
    nlinarith only [hhi, this]

private def modStep (q n : ℕ) (x : ZMod q) : ZMod q :=
  if n % 2 = 0 then x * x - (x + 1) else x * x + x + 1

private def modSeq (q : ℕ) : ℕ → ZMod q
  | 0 => 2
  | 1 => 3
  | n + 2 => modStep q n (modSeq q (n + 1))

private theorem cast_a_eq_modSeq (q n : ℕ) : (a n : ZMod q) = modSeq q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [a, modSeq]
    | 1 => simp [a, modSeq]
    | m + 2 =>
      have hm1 : (a (m + 1) : ZMod q) = modSeq q (m + 1) := ih (m + 1) (by omega)
      have hx : 3 ≤ a (m + 1) := by have := growth m; omega
      by_cases h : m % 2 = 0
      · have hnext : a (m + 2) = a (m + 1) * a (m + 1) - (a (m + 1) + 1) := by simp [a, h]
        have hle : a (m + 1) + 1 ≤ a (m + 1) * a (m + 1) := by nlinarith only [hx]
        rw [hnext, Nat.cast_sub hle]
        push_cast
        rw [hm1]
        simp [modSeq, modStep, h]
      · have hnext : a (m + 2) = a (m + 1) * a (m + 1) + a (m + 1) + 1 := by simp [a, h]
        rw [hnext]
        push_cast
        rw [hm1]
        simp [modSeq, modStep, h]

private theorem modSeq_step (q n : ℕ) : modSeq q (n + 2) = modStep q n (modSeq q (n + 1)) := rfl

private theorem modSeq_periodic (q start per : ℕ) (hstart : 1 ≤ start) (hper : per % 2 = 0)
    (hmatch : modSeq q (start + per) = modSeq q start) :
    ∀ k : ℕ, modSeq q (start + k + per) = modSeq q (start + k) := by
  intro k
  induction k with
  | zero => simpa using hmatch
  | succ k ih =>
    have h1 : start + (k + 1) + per = (start + k + per - 1) + 2 := by omega
    have h2 : start + (k + 1) = (start + k - 1) + 2 := by omega
    have h3 : (start + k + per - 1) + 1 = start + k + per := by omega
    have h4 : (start + k - 1) + 1 = start + k := by omega
    have hpar : (start + k + per - 1) % 2 = (start + k - 1) % 2 := by omega
    rw [h1, h2, modSeq_step, modSeq_step, h3, h4, ih]
    dsimp only [modStep]
    rw [hpar]

private theorem modSeq_eq_mod (q start per : ℕ) (hstart : 1 ≤ start)
    (_hper_pos : 0 < per) (hper_even : per % 2 = 0)
    (hmatch : modSeq q (start + per) = modSeq q start) :
    ∀ n : ℕ, start ≤ n → modSeq q n = modSeq q (start + (n - start) % per) := by
  intro n hn
  have hshift : ∀ m : ℕ, ∀ r : ℕ, modSeq q (start + r + m * per) = modSeq q (start + r) := by
    intro m
    induction m with
    | zero => intro r; simp
    | succ m ih =>
      intro r
      have heq : start + r + (m + 1) * per = start + (r + m * per) + per := by ring
      rw [heq, modSeq_periodic q start per hstart hper_even hmatch (r + m * per)]
      have heq2 : start + (r + m * per) = start + r + m * per := by ring
      rw [heq2, ih r]
  have hdecomp : n = start + (n - start) % per + ((n - start) / per) * per := by
    have hdiv := Nat.div_add_mod (n - start) per
    rw [Nat.mul_comm] at hdiv
    omega
  conv_lhs => rw [hdecomp]
  exact hshift ((n - start) / per) ((n - start) % per)

/-- Check each residue once, starting at index n, for the indicated number of steps. -/
private def walk (q k : ℕ) : ℕ → ℕ → ZMod q → Bool
  | 0, _, _ => true
  | len+1, n, x => decide (x ≠ 0 ∧ x^k ≠ 1) &&
      walk q k len (n+1) (modStep q (n-1) x)

private theorem checked_walk {q k len n : ℕ} (hn : 1 ≤ n)
    (h : walk q k len n (modSeq q n) = true) {i : ℕ} (hi : i < len) :
    modSeq q (n+i) ≠ 0 ∧ modSeq q (n+i)^k ≠ 1 := by
  induction len generalizing n i with
  | zero => omega
  | succ len ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => simpa using of_decide_eq_true head
    | succ i =>
      have hx : modSeq q (n+1) = modStep q (n-1) (modSeq q n) := by
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rfl
      rw [← hx] at tail
      simpa only [show n+(i+1)=n+1+i by omega] using ih (n:=n+1) (by omega) tail (i:=i) (by omega)

private structure Certificate where
  r : ℕ
  q : ℕ
  start : ℕ
  period : ℕ

private def valid (c : Certificate) : Bool :=
  decide (c.q.Prime ∧ c.r ∣ c.q-1 ∧ 1 ≤ c.start ∧ 0 < c.period ∧ c.period%2=0 ∧
    modSeq c.q (c.start+c.period) = modSeq c.q c.start) &&
    walk c.q ((c.q-1)/c.r) (c.start+c.period-1) 1 3

private theorem certificate_sound {c : Certificate} (h : valid c = true)
    (n b : ℕ) (hn : 1 ≤ n) (hr : 0 < c.r) : a n ≠ b ^ c.r := by
  obtain ⟨props,walked⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hq,hrq,hs,hper,heven,hmatch⟩ := of_decide_eq_true props
  let : Fact c.q.Prime := ⟨hq⟩
  have checked_prefix (i : ℕ) (hi : 1 ≤ i) (hlt : i < c.start+c.period) :
      modSeq c.q i ≠ 0 ∧ modSeq c.q i ^ ((c.q-1)/c.r) ≠ 1 := by
    have := checked_walk (q:=c.q) (n:=1) (by decide) walked (i:=i-1) (by omega)
    rwa [show 1+(i-1)=i by omega] at this
  have obs : modSeq c.q n ≠ 0 ∧ modSeq c.q n ^ ((c.q-1)/c.r) ≠ 1 := by
    by_cases hn' : n < c.start
    · exact checked_prefix n hn (by omega)
    · rw [modSeq_eq_mod _ _ _ hs hper heven hmatch _ (by omega)]
      have := Nat.mod_lt (n-c.start) hper
      exact checked_prefix _ (by omega) (by omega)
  rw [← cast_a_eq_modSeq] at obs
  intro eq
  rw [eq,Nat.cast_pow] at obs
  have hb : (b : ZMod c.q) ≠ 0 := by
    intro hz
    exact obs.1 (by rw [hz,zero_pow hr.ne'])
  exact obs.2 (by rw [← pow_mul,Nat.mul_div_cancel' hrq,ZMod.pow_card_sub_one_eq_one hb])


private def witness41 : Certificate := ⟨41, 83, 7, 4⟩
private theorem valid41 : valid witness41 = true := by decide +kernel
theorem excludes41 (n b : ℕ) : a n ≠ b ^ 41 := by
  cases n with
  | zero => intro eq; exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 41) (eq ▸ (by decide : (a 0).Prime))
  | succ n => exact certificate_sound valid41 _ b (by omega) (by decide)
end A109845ExponentSieve
#print axioms A109845ExponentSieve.excludes41
