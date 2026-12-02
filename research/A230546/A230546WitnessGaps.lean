import Mathlib

/-!
# Large witnesses on consecutive blocks for OEIS A230546

The conjecture asks for a decomposition `n = k + t²` with `2k² − 1` prime.
For every `B` and every prescribed block length there are arbitrarily large
blocks on which every such decomposition has `t > B` and `k > B √n`.
On a sequence of inputs tending to infinity the forced scale for `k` reaches
a constant times `√n log n / log log n`.

For inputs `T² − d`, let `T` be a multiple of each `q = 2(d + j²)² − 1`
in the indicated ranges. If `t = j` or `t = T − j`, then `k ≡ −d − j²`
modulo `q`. Thus `q` divides `2k² − 1`. The chosen size of `T` makes this
a proper divisor.

Source: https://oeis.org/A230546
-/

namespace A230546.WitnessGaps

open Finset

/-- At each distance `d` below a square, this product includes a divisor for
each of the first and last `B + 1` choices of the square root. -/
def modulus (B D : ℕ) : ℕ :=
  ∏ d ∈ Icc 2 D, ∏ j ∈ range (B + 1), (2 * (d + j ^ 2) ^ 2 - 1)

private lemma modulus_pos (B D : ℕ) : 0 < modulus B D := by
  apply Finset.prod_pos
  intro d hd
  apply Finset.prod_pos
  intro j _
  have := (mem_Icc.mp hd).1
  have h : 2 ≤ d + j ^ 2 := by omega
  have hsq := Nat.pow_le_pow_left h 2
  norm_num at hsq
  omega

private lemma factor_dvd {B D d j : ℕ} (hd : d ∈ Icc 2 D) (hj : j ≤ B) :
    2 * (d + j ^ 2) ^ 2 - 1 ∣ modulus B D := by
  exact (Finset.dvd_prod_of_mem (fun j => 2 * (d + j ^ 2) ^ 2 - 1)
    (mem_range.mpr (by omega : j < B + 1))).trans
    (Finset.dvd_prod_of_mem (fun d => ∏ j ∈ range (B + 1), (2 * (d + j ^ 2) ^ 2 - 1)) hd)

private lemma exclude_endpoint {T d t j k : ℕ}
    (hd : 2 ≤ d) (hk : d + j ^ 2 < k)
    (hdiv : 2 * (d + j ^ 2) ^ 2 - 1 ∣ T)
    (hs : k + t ^ 2 + d = T ^ 2) (he : t = j ∨ t + j = T) :
    ¬ (2 * k ^ 2 - 1).Prime := by
  let w := d + j ^ 2
  let q := 2 * w ^ 2 - 1
  have hw : 2 ≤ w := by dsimp [w]; omega
  have hwk : w < k := hk
  have hsq : w ^ 2 < k ^ 2 := Nat.pow_lt_pow_left hwk (by decide)
  have hw2 : 1 ≤ 2 * w ^ 2 := by nlinarith [Nat.mul_le_mul hw hw]
  have hk2 : 1 ≤ 2 * k ^ 2 := by omega
  have hT : (T : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff T q).mpr hdiv
  have hts : (t : ZMod q) ^ 2 = (j : ZMod q) ^ 2 := by
    rcases he with rfl | he
    · rfl
    · have hcast : (t : ZMod q) + (j : ZMod q) = (T : ZMod q) := by
        simpa only [Nat.cast_add] using congrArg (fun x : ℕ => (x : ZMod q)) he
      rw [hT] at hcast
      linear_combination ((t : ZMod q) - j) * hcast
  have hcast : (k : ZMod q) + (t : ZMod q) ^ 2 + (d : ZMod q) = (T : ZMod q) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (fun x : ℕ => (x : ZMod q)) hs
  rw [hT, hts] at hcast
  have hkw : (k : ZMod q) = -(w : ZMod q) := by
    dsimp [w]
    push_cast
    linear_combination hcast
  have hq : (q : ZMod q) = 0 := ZMod.natCast_self q
  have hwq : (2 : ZMod q) * (w : ZMod q) ^ 2 - 1 = 0 := by
    dsimp [q] at hq
    simpa only [Nat.cast_sub hw2, Nat.cast_one, Nat.cast_mul, Nat.cast_two, Nat.cast_pow] using hq
  have hdvd : q ∣ 2 * k ^ 2 - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa [Nat.cast_sub hk2, hkw] using hwq
  intro hp
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h <;> dsimp [q] at h
  · have hsq := Nat.pow_le_pow_left hw 2
    norm_num at hsq
    omega
  · omega

/-- Every representation of a number `d` below a square from this progression
uses a square root more than `B` away from both ends of the search interval. -/
theorem witness_bounds {B D T d t k : ℕ} (hd₁ : 2 ≤ d) (hd₂ : d ≤ D)
    (hT : 2 * D + B ^ 2 < T) (hM : modulus B D ∣ T)
    (hs : k + t ^ 2 + d = T ^ 2) (hp : (2 * k ^ 2 - 1).Prime) :
    B < t ∧ t + B < T ∧ B * T < k := by
  have htt : t < T := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  let u := T - t
  have htu : t + u = T := by dsimp [u]; omega
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hid : k + d = u * (T + t) := by
    rw [← htu] at hs ⊢
    nlinarith
  have hgeom : T ≤ k + d := by
    rw [hid]
    simpa using Nat.mul_le_mul hu (by omega : T ≤ T + t)
  have avoid (j : ℕ) (hj : j ≤ B) (he : t = j ∨ t + j = T) : False := by
    have hj2 := Nat.pow_le_pow_left hj 2
    exact exclude_endpoint hd₁ (by omega) ((factor_dvd (mem_Icc.mpr ⟨hd₁, hd₂⟩) hj).trans hM)
      hs he hp
  have hl : B < t := by
    by_contra! h
    exact avoid t h (Or.inl rfl)
  have hr : B < u := by
    by_contra! h
    exact avoid u h (Or.inr htu)
  have hsize := Nat.mul_le_mul (show B + 1 ≤ u by omega) (by omega : T ≤ T + t)
  rw [← hid, Nat.add_mul, Nat.one_mul] at hsize
  exact ⟨hl, by omega, by omega⟩

/-- Every member of a block of length `L` starting above `N` requires both a
large square root and a prime-producing input greater than `B` times the
integer square root plus one. This is unconditional even when some numbers have no
representation. -/
theorem arbitrarily_long_blocks (B L N : ℕ) :
    ∃ a : ℕ, N < a ∧ ∀ n ∈ Ico a (a + L), ∀ k t : ℕ,
      k + t ^ 2 = n → (2 * k ^ 2 - 1).Prime → B < t ∧ B * (n.sqrt + 1) < k := by
  let D := L + 1
  let T := (N + 2 * D + B ^ 2 + 3) * modulus B D
  have hm := modulus_pos B D
  have hT : N + 2 * D + B ^ 2 + 3 ≤ T := by
    dsimp [T]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 2 * D + B ^ 2 + 3) (show 1 ≤ modulus B D from hm)
  have hMs : modulus B D ∣ T := dvd_mul_left _ _
  have hTT : T ≤ T ^ 2 := by nlinarith [Nat.mul_le_mul (show 1 ≤ T by omega) (Nat.le_refl T)]
  refine ⟨T ^ 2 - D, by omega, ?_⟩
  intro n hn k t hs hp
  obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
  let d := T ^ 2 - n
  have hd : 2 ≤ d ∧ d ≤ D := by dsimp [d, D] at *; omega
  have hsum : k + t ^ 2 + d = T ^ 2 := by dsimp [d]; omega
  obtain ⟨hl, _, hk⟩ := witness_bounds hd.1 hd.2 (by omega) hMs hsum hp
  have hsqrt : n.sqrt + 1 ≤ T := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt.mpr
    dsimp [d] at hd
    rw [← pow_two]
    omega
  exact ⟨hl, lt_of_le_of_lt (Nat.mul_le_mul_left B hsqrt) hk⟩

private lemma modulus_two_upper (B : ℕ) :
    modulus B 2 ≤ ((B + 2) ^ 5) ^ (B + 1) := by
  simp only [modulus, Icc_self, prod_singleton]
  calc
    _ ≤ ∏ _j ∈ range (B + 1), (B + 2) ^ 5 := by
      apply Finset.prod_le_prod'
      intro j hj
      have hj' : j ≤ B := by rw [mem_range] at hj; omega
      have ha : 2 + j ^ 2 ≤ (B + 2) ^ 2 := by
        have := Nat.pow_le_pow_left hj' 2
        nlinarith
      have h := Nat.mul_le_mul (show 2 ≤ B + 2 by omega) (Nat.pow_le_pow_left ha 2)
      calc
        2 * (2 + j ^ 2) ^ 2 - 1 ≤ 2 * (2 + j ^ 2) ^ 2 := Nat.sub_le _ _
        _ ≤ _ := h
        _ = _ := by ring
    _ = _ := by simp

private lemma modulus_two_lower (B : ℕ) : 2 ^ (B + 2) ≤ modulus B 2 := by
  simp only [modulus, Icc_self, prod_singleton]
  calc
    2 ^ (B + 2) ≤ 2 ^ (2 * (B + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = ∏ _j ∈ range (B + 1), 4 := by rw [pow_mul]; simp
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro j _
      have h := Nat.pow_le_pow_left (show 2 ≤ 2 + j ^ 2 by omega) 2
      norm_num at h
      omega

/-- An effective scale for an obstruction with parameter `B`. The bound on
`n` is of order `exp(O(B log B))`. -/
theorem effective_single_gap (B : ℕ) :
    ∃ n : ℕ, (B + 2) ^ 2 < n ∧ 2 ^ (B + 2) ≤ n ∧ n ≤ (B + 2) ^ (10 * (B + 2)) ∧ ∀ k t : ℕ,
      k + t ^ 2 = n → (2 * k ^ 2 - 1).Prime → B < t ∧ B * (n.sqrt + 1) < k := by
  let T := (B + 2) ^ 3 * modulus B 2
  have hTm : modulus B 2 ∣ T := dvd_mul_left _ _
  have hTlo : (B + 2) ^ 3 ≤ T := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((B + 2) ^ 3)
      (show 1 ≤ modulus B 2 from modulus_pos B 2)
  have hThi : T ≤ (B + 2) ^ (3 + 5 * (B + 1)) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul_left _ (modulus_two_upper B)
  have hB3 := Nat.zero_le (B ^ 3)
  have hB2 := Nat.zero_le (B ^ 2)
  have hT : 2 * 2 + B ^ 2 < T := by nlinarith only [hTlo, hB3, hB2, Nat.zero_le B]
  have hTT : T ≤ T ^ 2 := by nlinarith [Nat.mul_le_mul (show 1 ≤ T by omega) (Nat.le_refl T)]
  refine ⟨T ^ 2 - 2, ?_, ?_, ?_, ?_⟩
  · have hh : (B + 2) ^ 2 + 2 < T := by nlinarith only [hTlo, hB3, hB2, Nat.zero_le B]
    omega
  · have hMle : modulus B 2 ≤ T := Nat.le_of_dvd (by omega) hTm
    have h2 := modulus_two_lower B
    have htt := Nat.mul_le_mul (show 2 ≤ T by omega) (Nat.le_refl T)
    rw [← pow_two] at htt
    omega
  · calc
      T ^ 2 - 2 ≤ T ^ 2 := Nat.sub_le _ _
      _ ≤ ((B + 2) ^ (3 + 5 * (B + 1))) ^ 2 := Nat.pow_le_pow_left hThi 2
      _ = _ := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · intro k t hs hp
    have hsum : k + t ^ 2 + 2 = T ^ 2 := by omega
    obtain ⟨ht, _, hk⟩ := witness_bounds (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) hT hTm hsum hp
    have hsqrt : (T ^ 2 - 2).sqrt + 1 ≤ T := by
      apply Nat.succ_le_of_lt
      apply Nat.sqrt_lt.mpr
      rw [← pow_two]
      omega
    exact ⟨ht, lt_of_le_of_lt (Nat.mul_le_mul_left B hsqrt) hk⟩

/-- On arbitrarily large inputs every witness satisfies lower bounds of order
`log n / log log n` for `t` and `√n log n / log log n` for `k`. All
logarithms in the inequalities are integer base-two logarithms. -/
theorem logarithmic_obstructions (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∀ k t : ℕ,
      k + t ^ 2 = n → (2 * k ^ 2 - 1).Prime →
      Nat.log 2 n < 40 * Nat.log 2 (Nat.log 2 n) * t ∧
        Nat.log 2 n * (n.sqrt + 1) < 40 * Nat.log 2 (Nat.log 2 n) * k := by
  let B := N + 2
  obtain ⟨n, hn₁, hn₂, hn₃, hw⟩ := effective_single_gap B
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hBl : B + 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn₂
  let ell := Nat.log 2 (Nat.log 2 n)
  have he : 0 < ell := Nat.log_pos (by decide) (by omega)
  have hfactor : Nat.log 2 (B + 2) + 1 ≤ 2 * ell := by
    have := Nat.log_mono_right (b := 2) hBl
    change Nat.log 2 (B + 2) ≤ ell at this
    omega
  have hx : n ≤ 2 ^ ((Nat.log 2 (B + 2) + 1) * (10 * (B + 2))) := by
    rw [pow_mul]
    exact hn₃.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _)
  have hlog := Nat.log_mono_right (b := 2) hx
  rw [Nat.log_pow (by decide : 1 < 2)] at hlog
  have hlog' : Nat.log 2 n ≤ 40 * ell * B := calc
    _ ≤ _ := hlog
    _ ≤ (2 * ell) * (20 * B) := Nat.mul_le_mul hfactor (by omega)
    _ = _ := by ring
  refine ⟨n, ?_, ?_⟩
  · have := Nat.log_le_self 2 n
    dsimp [B] at hBl
    omega
  · intro k t hs hp
    obtain ⟨ht, hk⟩ := hw k t hs hp
    have hm : 0 < 40 * ell := Nat.mul_pos (by decide) he
    refine ⟨hlog'.trans_lt (Nat.mul_lt_mul_of_pos_left ht hm), ?_⟩
    calc
      _ ≤ (40 * ell * B) * (n.sqrt + 1) := Nat.mul_le_mul_right _ hlog'
      _ = (40 * ell) * (B * (n.sqrt + 1)) := Nat.mul_assoc _ _ _
      _ < _ := Nat.mul_lt_mul_of_pos_left hk hm

set_option maxRecDepth 16000 in
/-- At `n = 8449² − 2` the least witness exceeds fifteen times the integer square root. -/
theorem least_witness_71385599 : (∃ t : ℕ, 135118 + t ^ 2 = 71385599 ∧ (2 * 135118 ^ 2 - 1 : ℕ).Prime) ∧
    ∀ k t : ℕ, k + t ^ 2 = 71385599 → (2 * k ^ 2 - 1).Prime → 135118 ≤ k := by
  constructor
  · exact ⟨8441, by norm_num, by norm_num⟩
  · intro k t hs hp
    by_contra! h
    have hl : 8442 ≤ t := by
      by_contra! hh
      have hh' := Nat.pow_le_pow_left (show t ≤ 8441 by omega) 2
      norm_num at hh'
      omega
    have hu : t ≤ 8448 := by
      by_contra! hh
      have hh' := Nat.pow_le_pow_left (show 8449 ≤ t by omega) 2
      norm_num at hh'
      omega
    have he : k = 71385599 - t ^ 2 := by omega
    rw [he] at hp
    interval_cases t <;> norm_num at hp

end A230546.WitnessGaps

#print axioms A230546.WitnessGaps.arbitrarily_long_blocks
#print axioms A230546.WitnessGaps.effective_single_gap
#print axioms A230546.WitnessGaps.logarithmic_obstructions
#print axioms A230546.WitnessGaps.least_witness_71385599
