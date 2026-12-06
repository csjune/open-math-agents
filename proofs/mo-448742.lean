import OMAStatements.S_mo_448742

open OMA.S_mo_448742

theorem OMA.solution : type_of% @OMA.S_mo_448742.main := by
  intro E I _ _ _ D r ⟨u₀, hu₀⟩
  let K : Submodule ℂ E := (LinearMap.ker r).map D.subtype
  obtain ⟨g, hg, hgu₀⟩ := exists_dual_vector'' ℂ (K.mkQL u₀)
  have hmk : ∀ u : D, (∀ i, r u i = 1) → K.mkQL u = K.mkQL u₀ := fun u hu =>
    (Submodule.Quotient.eq K).mpr ⟨u - u₀, by ext i; simp [hu i, hu₀ i], rfl⟩
  refine ⟨g.comp K.mkQL, (g.opNorm_comp_le _).trans ?_, fun u hu => ?_⟩
  · exact (mul_le_mul hg (K.mkQL.opNorm_le_bound zero_le_one fun x => by
      simpa using Submodule.Quotient.norm_mk_le K x) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · rw [ContinuousLinearMap.comp_apply, hmk u hu, hgu₀]
    congr 1
    apply le_antisymm
    · refine le_csInf ⟨‖u₀‖, u₀, hu₀, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hmk v hv ▸ Submodule.Quotient.norm_mk_le K v
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨m, hm, hmlt⟩ := Submodule.Quotient.norm_mk_lt (K.mkQL u₀) hε
      obtain ⟨w, hw, hwm⟩ := (Submodule.Quotient.eq K).mp hm
      have hmem : ‖(w + u₀ : D)‖ ∈ cutoffNorm r :=
        ⟨w + u₀, fun i => by simp [LinearMap.mem_ker.mp hw, hu₀ i], rfl⟩
      have hbdd : BddBelow (cutoffNorm r) := ⟨0, fun _ ⟨v, _, hv⟩ => hv ▸ norm_nonneg v⟩
      have hmeq : ‖(w + u₀ : D)‖ = ‖m‖ := by
        change ‖(w : E) + u₀‖ = ‖m‖
        rw [show (w : E) = m - u₀ from hwm, sub_add_cancel]
      exact (csInf_le hbdd hmem).trans (hmeq ▸ hmlt.le)
