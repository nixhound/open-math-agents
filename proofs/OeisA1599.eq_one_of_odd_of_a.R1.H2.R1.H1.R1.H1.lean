import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1.H1 := by
  intro exclude n hn hodd hpow _ hsquare
  obtain ⟨m, rfl⟩ := hsquare
  have hm : Odd m := (Nat.odd_mul.mp hodd).1
  have hmnp : ¬ IsPrimePow m := fun hp => hpow (by simpa [pow_two] using hp.pow (k := 2) (by decide))
  by_cases h : 15 ≤ m
  · exact (exclude m h hm hmnp (by simpa [pow_two] using hn.2)).elim
  · have hm2 := Nat.odd_iff.mp hm
    have candidates : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 := by omega
    rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    all_goals exfalso; apply hmnp
    all_goals first
      | exact (show IsPrimePow 9 from (isPrimePow_nat_iff _).2 ⟨3, 2, by norm_num, by decide, rfl⟩)
      | exact Nat.Prime.isPrimePow (by norm_num)
