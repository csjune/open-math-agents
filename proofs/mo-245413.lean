import OMAStatements.S_mo_245413

open OMA.S_mo_245413

theorem OMA.solution : type_of% @OMA.S_mo_245413.main := by
  intro B D _ _ _ f g onto rad u
  obtain ⟨v, hf, hg⟩ := onto 1 u
  obtain ⟨w, hf', hg'⟩ := onto 1 (↑u⁻¹ : D)
  obtain ⟨v, rfl⟩ : IsUnit v := (IsUnit.mul_iff.mp <| by
    simpa using Ideal.mem_jacobson_bot.mp
      (rad (v * w - 1) (by simp [hf, hf']) (by simp [hg, hg'])) 1).1
  have hfv : f ↑v⁻¹ = 1 := by have h := congrArg f v.inv_mul; rwa [map_mul, hf, mul_one, map_one] at h
  have hgv : (u : D) * g ↑v⁻¹ = 1 := by have h := congrArg g v.mul_inv; rwa [map_mul, hg, map_one] at h
  refine ⟨{
    toFun := fun a => ⟨a.1 * v, by
      have ha : f a.1 = g a.1 := a.2
      change g (a.1 * v) = u * f (a.1 * v)
      simp [ha, hf, hg, mul_comm]⟩
    map_add' := fun _ _ => Subtype.ext (add_mul _ _ _)
    map_smul' := fun _ _ => Subtype.ext (mul_assoc _ _ _)
    invFun := fun b => ⟨b.1 * ↑v⁻¹, by
      have hb : g b.1 = u * f b.1 := b.2
      change f (b.1 * ↑v⁻¹) = g (b.1 * ↑v⁻¹)
      rw [map_mul, map_mul, hfv, mul_one, hb, mul_comm (u : D), mul_assoc, hgv, mul_one]⟩
    left_inv := fun _ => Subtype.ext (by simp)
    right_inv := fun _ => Subtype.ext (by simp)
  }, ?_⟩
  simp [hf, hg]
