import OMAReductions.R_oeis_a354499_R1
import FormalConjectures.Wikipedia.Dickson

/-!
# Local admissibility and conditional unboundedness of A354499

The sole conjectural hypothesis in the conditional results is Dickson’s conjecture.
-/

noncomputable section

namespace A354499

open OMA.S_oeis_a354499 Polynomial

/-- The term at index `2n` has the explicit factors `2n + 1` and `8n + 1`. -/
theorem composite_at_twice (n : ℕ) (hn : 0 < n) :
    ¬ ((2 * (2 * n) + 1) ^ 2 + 2 * n).Prime := by
  rw [show (2 * (2 * n) + 1) ^ 2 + 2 * n = (2 * n + 1) * (8 * n + 1) by ring]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem run_le_twice (n : ℕ) (hn : 0 < n) : a n ≤ 2 * n :=
  Nat.sInf_le (s := {k : ℕ | ¬ ((2 * k + 1) ^ 2 + 2 * n).Prime}) (composite_at_twice n hn)

theorem run_ge_iff (n m : ℕ) (hn : 0 < n) :
    m ≤ a n ↔ ∀ k < m, ((2 * k + 1) ^ 2 + 2 * n).Prime := by
  constructor
  · intro hm k hk
    by_contra hc
    exact (Nat.not_le_of_lt (hk.trans_le hm)) (Nat.sInf_le
      (s := {j : ℕ | ¬ ((2 * j + 1) ^ 2 + 2 * n).Prime}) hc)
  · intro hall
    by_contra! h
    have hex : ({j : ℕ | ¬ ((2 * j + 1) ^ 2 + 2 * n).Prime} : Set ℕ).Nonempty :=
      ⟨2 * n, composite_at_twice n hn⟩
    have hc : ¬ ((2 * a n + 1) ^ 2 + 2 * n).Prime := Nat.sInf_mem hex
    exact hc (hall (a n) h)

/-- The first half of the odd representatives modulo an odd prime contains a
representative of every square. The zero square is represented by the prime itself. -/
private theorem short_square_representative {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (x : ZMod p) :
    ∃ k : ℕ, 2 * k + 1 ≤ p ∧ (((2 * k + 1 : ℕ) : ZMod p) ^ 2 = x ^ 2) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hx := x.val_lt
  have hpodd := hp.odd_of_ne_two ho
  obtain ⟨w, hw⟩ := hpodd
  by_cases hv : x.val % 2 = 1
  · have he : 2 * (x.val / 2) + 1 = x.val := by omega
    refine ⟨x.val / 2, by omega, ?_⟩
    rw [he, ZMod.natCast_zmod_val]
  · have he : 2 * ((p - x.val) / 2) + 1 = p - x.val := by omega
    refine ⟨(p - x.val) / 2, by omega, ?_⟩
    rw [he, Nat.cast_sub hx.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring

/-- A long run forces every odd prime small enough to test all squares to see
`-2n` as a quadratic nonresidue, provided each term exceeds that prime. -/
theorem nonsquare_of_long_run {n m p : ℕ} (hn : 0 < n) (hm : m ≤ a n)
    (hp : p.Prime) (ho : p ≠ 2) (hlen : p < 2 * m) (hsize : p ≤ 2 * n) :
    ¬ IsSquare (-(2 * (n : ZMod p))) := by
  rintro ⟨x, hx⟩
  obtain ⟨k, hk, hs⟩ := short_square_representative hp ho x
  have hprime := (run_ge_iff n m hn).mp hm k (by omega)
  have hz : ((((2 * k + 1) ^ 2 + 2 * n : ℕ)) : ZMod p) = 0 := by
    push_cast at hs ⊢
    rw [hs, pow_two, ← hx]
    ring
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have he := (Nat.dvd_prime_two_le hprime hp.two_le).mp hd
  have hpos : 0 < (2 * k + 1) ^ 2 := by positivity
  omega

set_option maxRecDepth 8192 in
/-- Every counterexample to the bound of 18 must pass the nonresidue test at
every odd prime through 37. -/
theorem counterexample_sieve {n : ℕ} (hn : 0 < n) (hlong : 18 < a n) :
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 37 → ¬ IsSquare (-(2 * (n : ZMod p))) := by
  have hnlarge : 19 ≤ n := by
    by_contra! hsmall
    have hex : ∀ t : Fin 19, 0 < t.val →
        ∃ k : Fin 19, ¬ ((2 * k.val + 1) ^ 2 + 2 * t.val).Prime := by decide
    obtain ⟨k, hk⟩ := hex ⟨n, hsmall⟩ hn
    exact hk ((run_ge_iff n 19 hn).mp hlong k.val k.isLt)
  intro p hp ho hbound
  exact nonsquare_of_long_run hn hlong hp ho (by omega) (by omega)

/-- Every prime admits a residue for the shift that works for all odd squares at once. -/
theorem avoids_prime (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, ∀ k : ℕ, ¬ p ∣ (2 * k + 1) ^ 2 + 2 * n := by
  by_cases htwo : p = 2
  · subst p
    refine ⟨0, fun k h => ?_⟩
    simp only [Nat.mul_zero, Nat.add_zero] at h
    have := hp.dvd_of_dvd_pow h
    omega
  · let : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by simpa only [ZMod.ringChar_zmod_n] using htwo)
    have h2 : (2 : ZMod p) ≠ 0 := by
      change ((2 : ℕ) : ZMod p) ≠ 0
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      exact htwo (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)
    let r : ZMod p := -u / 2
    refine ⟨r.val, fun k hdiv => ?_⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at hz
    rw [ZMod.natCast_zmod_val] at hz
    have hr : r * 2 = -u := div_mul_cancel₀ _ h2
    apply hu
    refine ⟨2 * (k : ZMod p) + 1, ?_⟩
    linear_combination hr - hz

/-- No finite set of primes can force a composite term at every shift, even when
the entire infinite sequence of odd squares is tested. -/
theorem avoids_finite_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    {n : ℕ | ∀ p ∈ S, ∀ k : ℕ, ¬ p ∣ (2 * k + 1) ^ 2 + 2 * n}.Infinite := by
  classical
  let residue (p : ℕ) : ℕ := if hp : p.Prime then (avoids_prime p hp).choose else 0
  have hres (p : ℕ) (hp : p.Prime) (k : ℕ) :
      ¬ p ∣ (2 * k + 1) ^ 2 + 2 * residue p := by
    simpa [residue, hp] using (avoids_prime p hp).choose_spec k
  let t := Nat.chineseRemainderOfFinset residue id S (fun p hp => (hS p hp).ne_zero)
    (fun p hp q hq hne => (hS p hp).coprime_iff_not_dvd.mpr fun h =>
      hne (((Nat.dvd_prime (hS q hq)).mp h).resolve_left (hS p hp).ne_one))
  let M := S.prod id
  have hM : 0 < M := Finset.prod_pos fun p hp => (hS p hp).pos
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  refine ⟨t.val + (b + 1) * M, ?_, ?_⟩
  · intro p hp k hd
    have hpd : p ∣ M := Finset.dvd_prod_of_mem id hp
    have hz : (b + 1) * M ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpd _)
    have hnr : t.val + (b + 1) * M ≡ residue p [MOD p] := by
      simpa using (t.property p hp).add hz
    have hv := (Nat.ModEq.refl ((2 * k + 1) ^ 2)).add (hnr.mul_left 2)
    exact hres p (hS p hp) k ((hv.dvd_iff dvd_rfl).mp hd)
  · have hm := Nat.le_mul_of_pos_right (b + 1) hM
    omega

private def form (k : ℕ) : ℤ[X] := C 2 * X + C ((2 * (k : ℤ) + 1) ^ 2)

private theorem good_form (k : ℕ) : (form k).degree = 1 ∧ BunyakovskyCondition (form k) := by
  have hd : (form k).degree = 1 := degree_linear (by decide : (2 : ℤ) ≠ 0)
  refine ⟨hd, hd.ge, irreducible_C_mul_X_add_C (by decide) ?_, ?_⟩
  · apply IsCoprime.isRelPrime
    refine ⟨-(2 * (k : ℤ) ^ 2 + 2 * k), 1, ?_⟩
    ring
  · rw [form, leadingCoeff_linear (by decide)]
    decide

private def forms (m : ℕ) := (Finset.range m).image form

theorem admissible (m : ℕ) : SchinzelCondition (forms m) := by
  intro p hp
  obtain ⟨n, hn⟩ := avoids_prime p hp
  refine ⟨n, fun f hf => ?_⟩
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
  have h := hn k
  rw [form]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  intro hd
  apply h
  exact_mod_cast (show (p : ℤ) ∣ (2 * (k : ℤ) + 1) ^ 2 + 2 * n by simpa [add_comm] using hd)

/-- Assuming Dickson's conjecture, every prescribed run length is reached infinitely often. -/
theorem infinite_long_runs (hD : type_of% Dickson.dickson_conjecture) (m : ℕ) :
    {n : ℕ | 0 < n ∧ m ≤ a n}.Infinite := by
  have hi := hD (forms m) (fun f hf => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hf
    exact good_form k) (admissible m)
  have hs := Set.infinite_coe_iff.mp hi
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨n, hn, hbn⟩ := hs.exists_gt b
  have hnpos : 0 < n := by omega
  refine ⟨n, ⟨hnpos, (run_ge_iff n m hnpos).mpr ?_⟩, hbn⟩
  intro k hk
  have hp := hn (form k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
  have he : (form k).eval (n : ℤ) = (((2 * k + 1) ^ 2 + 2 * n : ℕ) : ℤ) := by
    simp [form, add_comm]
  rw [he] at hp
  exact hp

theorem dickson_refutes_bound (hD : type_of% Dickson.dickson_conjecture) :
    ¬ OMA.R_oeis_a354499_R1.H1 := by
  obtain ⟨n, ⟨hn, hrun⟩, _⟩ := (infinite_long_runs hD 19).exists_gt 0
  intro h
  have hle := h n hn
  omega

end A354499
