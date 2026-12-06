import OMAStatements.S_mo_469749
theorem OMA.solution : type_of% @OMA.S_mo_469749.main :=
  ⟨-1, fun ⟨u, h⟩ => by simp at h; linarith [Real.exp_pos u.1]⟩
