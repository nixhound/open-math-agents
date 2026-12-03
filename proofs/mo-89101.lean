import OMAStatements.S_mo_89101

open OMA.S_mo_89101

theorem OMA.solution : type_of% @OMA.S_mo_89101.main := by
  intro R _ I
  have range_boundary (T : Term R) : (boundary T).range = T.cycles := by
    rw [boundary, Finsupp.range_linearCombination]
    simp
  refine ⟨?_, I.mkQ_surjective, ?_, fun n => range_boundary (term I (n + 1))⟩
  · intro n
    cases n with
    | zero => exact inferInstanceAs (Module.Free R R)
    | succ n => exact inferInstanceAs (Module.Free R ((term I n).cycles →₀ R))
  · rw [Submodule.ker_mkQ]
    exact range_boundary (start I)
