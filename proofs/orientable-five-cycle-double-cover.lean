import OMAStatements.S_orientable_five_cycle_double_cover

-- Problem: Orientable 5-cycle double cover conjecture (Archdeacon, Jaeger)
-- Upstream: formal-conjectures statements/orientable-five-cycle-double-cover.lean:0 (declaration OMA.S_orientable_five_cycle_double_cover.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Refutation: for alpha = PEmpty, beta = PUnit, and the empty graph G = bot,
-- all hypotheses hold vacuously, while tail : Fin 5 -> PUnit -> PEmpty cannot exist.

theorem OMA.disproof : ¬ (type_of% @OMA.S_orientable_five_cycle_double_cover.main) := by
  intro h
  obtain ⟨_, tail, _, _⟩ := h PEmpty PUnit ⊥ (by simp) (by simp) (by intro S; simp)
  exact PEmpty.elim (tail 0 PUnit.unit)
