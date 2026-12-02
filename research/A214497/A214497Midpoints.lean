import FormalConjectures.OEIS.«214497»

/-! Twin-prime search windows, a periodic filter preserving the exact first witness,
and quantitative consequences of the A214497 conjecture. -/

namespace A214497Midpoints

/-- Turn the sequence's successful search into a twin-prime midpoint in its exact window. -/
theorem midpoint_of_search {n : ℕ} (h : (OeisA214497.a n).isSome) :
    ∃ c : ℕ, 2^n ≤ c ∧ c ≤ 6^n ∧ 2^n ∣ c ∧ (c-1).Prime ∧ (c+1).Prime := by
  obtain ⟨k,hk,hpr⟩ := List.find?_isSome.mp h
  have hk' : k < 3^n := List.mem_range.mp hk
  let m := 3^n-k
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hM : m ≤ 3^n := Nat.sub_le _ _
  refine ⟨m*2^n, ?_, ?_, dvd_mul_left _ _, ?_⟩
  · simpa using Nat.mul_le_mul_right (2^n) hm
  · simpa [← Nat.mul_pow] using Nat.mul_le_mul_right (2^n) hM
  · simpa [m, Bool.and_eq_true, decide_eq_true_eq] using hpr

/-- Adjacent chosen exponents have disjoint possible witness windows. -/
private theorem window_gap {n : ℕ} (hn : 0 < n) : 6^n < 2^(3*n) := by
  rw [pow_mul]
  exact Nat.pow_lt_pow_left (by decide) hn.ne'

/-- Conditional quantitative consequence: one strictly increasing sequence of twin-prime
midpoints, with its j-th midpoint between 2^(3^j) and 6^(3^j). -/
theorem separated_midpoints (H : ∀ n : ℕ, 0 < n → (OeisA214497.a n).isSome) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ ∀ j : ℕ,
      2^(3^j) ≤ c j ∧ c j ≤ 6^(3^j) ∧ 2^(3^j) ∣ c j ∧
        (c j-1).Prime ∧ (c j+1).Prime := by
  have ex (j : ℕ) := midpoint_of_search (H (3^j) (by positivity))
  choose c hc using ex
  refine ⟨c,strictMono_nat_of_lt_succ (fun j => ?_),hc⟩
  apply lt_of_le_of_lt (hc j).2.1
  apply lt_of_lt_of_le (window_gap (n := 3^j) (by positivity))
  simpa only [pow_succ 3 j, Nat.mul_comm 3] using (hc (j+1)).1

/-- The arithmetic filter is periodic on midpoint residues. -/
def passes (r : ℕ) : Bool :=
  decide (Nat.Coprime (r+15014) 15015 ∧ Nat.Coprime (r+1) 15015)

private theorem coprime_wheel {p : ℕ} (hp : p.Prime) (hb : 13 < p) : p.Coprime 15015 := by
  apply hp.coprime_iff_not_dvd.mpr
  rw [show (15015:ℕ) = 3*5*7*11*13 by decide]
  simp only [hp.dvd_mul]
  intro hd
  rcases hd with (((h|h)|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega

/-- Every pair with midpoint at least 16 passes the filter, with no hypothesis on the search. -/
theorem passes_of_twin {c : ℕ} (hc : 16 ≤ c) (h₁ : (c-1).Prime) (h₂ : (c+1).Prime) :
    passes (c%15015) = true := by
  have hbase : c%15015 ≡ c [MOD 15015] := Nat.mod_modEq _ _
  have minus : c%15015+15014 ≡ c-1 [MOD 15015] := by
    apply (hbase.add_right 15014).trans
    change (c+15014)%15015 = (c-1)%15015
    rw [show c+15014 = (c-1)+15015 by omega, Nat.add_mod_right]
  have plus := hbase.add_right 1
  simp only [passes, decide_eq_true_eq, Nat.coprime_iff_gcd_eq_one]
  rw [minus.gcd_eq, plus.gcd_eq]
  exact ⟨coprime_wheel h₁ (by omega), coprime_wheel h₂ (by omega)⟩

/-- Evaluate the prime tests only at the retained midpoints, preserving the least k. -/
theorem filtered_search (n : ℕ) (hn : 4 ≤ n) :
    let center := fun k : ℕ => (3^n-k)*2^n
    OeisA214497.a n =
      ((List.range (3^n)).filter (fun k => passes (center k % 15015))).find?
        (fun k => decide (center k-1).Prime && decide (center k+1).Prime) := by
  dsimp only
  unfold OeisA214497.a
  rw [List.find?_filter]
  apply List.find?_congr
  intro k hk
  let c := (3^n-k)*2^n
  have hm : 1 ≤ 3^n-k := by have := List.mem_range.mp hk; omega
  have hc : 16 ≤ c := calc
    16 = 2^4 := by decide
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
    _ ≤ c := by simpa [c] using Nat.mul_le_mul_right (2^n) hm
  by_cases h : (c-1).Prime ∧ (c+1).Prime
  · have hh := passes_of_twin hc h.1 h.2
    simpa [c] using (show (decide (c-1).Prime && decide (c+1).Prime) =
      decide (passes (c%15015) = true ∧ (decide (c-1).Prime && decide (c+1).Prime) = true)
      by simp [h.1,h.2,hh])
  · change (decide (c-1).Prime && decide (c+1).Prime) = _
    have hh : (decide (c-1).Prime && decide (c+1).Prime) = false := by simpa using h
    simp [hh, c] at *

/-- Multiplication by 2^n permutes the search residues for every n. -/
noncomputable def multiplierPerm (n : ℕ) : Equiv.Perm (Fin 15015) :=
  let f := fun i : Fin 15015 => (⟨(i.val * 2^n) % 15015,Nat.mod_lt _ (by decide)⟩ : Fin 15015)
  Equiv.ofBijective f ((Finite.injective_iff_bijective).mp (by
    intro i j h
    have hh : i.val * 2^n ≡ j.val * 2^n [MOD 15015] := congrArg Fin.val h
    have hcop := (show Nat.Coprime 15015 2 by decide).pow_right n
    have hx := Nat.ModEq.cancel_right_of_coprime hcop hh
    change i.val % 15015 = j.val % 15015 at hx
    exact Fin.ext (by simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hx)
  ))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem surviving_residues : (List.range 15015).countP passes = 1485 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem count_base : Fintype.card {i : Fin 15015 // passes i.val = true} = 1485 := by
  rw [Fintype.card_subtype]
  decide +kernel

/-- Precisely 1485 of the 15015 multiplier residues survive for every exponent n. -/
theorem count_multipliers (n : ℕ) :
    Fintype.card {i : Fin 15015 // passes ((i.val*2^n)%15015) = true} = 1485 := by
  rw [← count_base]
  exact Fintype.card_congr ((multiplierPerm n).subtypeEquiv (fun _ => Iff.rfl))

end A214497Midpoints

#print axioms A214497Midpoints.filtered_search
#print axioms A214497Midpoints.count_multipliers
#print axioms A214497Midpoints.separated_midpoints
#print axioms A214497Midpoints.passes_of_twin
#print axioms A214497Midpoints.surviving_residues
