import OMAStatements.S_mo_476639

open OMA.S_mo_476639

theorem OMA.solution : type_of% @OMA.S_mo_476639.main := by
  refine ⟨?_, ⟨1, zero_lt_one, fun ξ => by simp [principalSymbol]⟩,
    fun _ _ => 0, fun x y => x ^ 2 + y ^ 2 - 1, by fun_prop, by fun_prop,
    by norm_num, ?_, ?_, ?_⟩
  · intro ⟨x, y⟩ h
    change 0 < x ^ 2 + y ^ 2
    by_cases hx : x = 0
    · subst x
      simpa [sq_pos_iff] using (show y ≠ 0 from fun hy => h (Prod.ext rfl hy))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg y)
  · intros
    simp [L]
  · intro x y _
    simp [L, deriv_const_mul_id] <;> ring
  · intro x y h
    simp [h]
