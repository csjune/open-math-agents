import OMAStatements.S_mo_130561

open OMA.S_mo_130561

theorem OMA.solution : type_of% @OMA.S_mo_130561.main := by
  intro K _
  let tr (M : Type) [AddCommGroup M] : DistribMulAction (Field.absoluteGaloisGroup K) M :=
    { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl,
      smul_zero _ := rfl, smul_add _ _ _ := rfl }
  let tc (M : Type) [AddCommGroup M] :
      @ContinuousSMul (Field.absoluteGaloisGroup K) M (tr M).toSMul _ ⊥ :=
    @ContinuousSMul.mk _ _ (tr M).toSMul _ ⊥ (@continuous_snd _ M _ ⊥)
  let _ := tr ℤ
  let _ := tr (ZMod 2)
  refine ⟨ℤ, ZMod 2, inferInstance, inferInstance, tr ℤ, tr (ZMod 2), tc ℤ, tc (ZMod 2), ?_⟩
  rintro ⟨e⟩
  have h0 : ∀ (χ : ZMod 2 →+ ℤ) (c : ZMod 2), χ c = 0 := fun χ c => by
    have h : χ c + χ c = 0 := by
      rw [← map_add, show c + c = 0 by revert c; decide, map_zero]
    omega
  have hsub : Subsingleton (H1Cont K (HomCont K (ZMod 2) ℤ)) :=
    ⟨Quotient.ind₂ fun a b => congrArg Quotient.mk'' <| by
      cases a; cases b; congr; funext g; ext c; exact (h0 _ c).trans (h0 _ c).symm⟩
  let e₁ : Ext K ℤ (ZMod 2) :=
    { B := ℤ × ZMod 2, addCommGroupB := inferInstance, actionB := tr _, continuousSMulB := tc _,
      i := AddMonoidHom.inl ℤ (ZMod 2), p := AddMonoidHom.snd ℤ (ZMod 2),
      i_smul _ _ := rfl, p_smul _ _ := rfl, i_inj _ _ h := (Prod.mk.inj h).1,
      p_surj k := ⟨(0, k), rfl⟩,
      exact b := ⟨fun h => ⟨b.1, Prod.ext rfl h.symm⟩, fun ⟨_, h⟩ => h ▸ rfl⟩ }
  let e₂ : Ext K ℤ (ZMod 2) :=
    { B := ℤ, addCommGroupB := inferInstance, actionB := tr _, continuousSMulB := tc _,
      i := AddMonoidHom.mulLeft (2 : ℤ), p := Int.castAddHom (ZMod 2),
      i_smul _ _ := rfl, p_smul _ _ := rfl, i_inj _ _ h := by dsimp at h; omega,
      p_surj k := ⟨k.val, by simp⟩,
      exact b := by simpa [eq_comm, dvd_iff_exists_eq_mul_right] using
        ZMod.intCast_zmod_eq_zero_iff_dvd b 2 }
  obtain ⟨φ, _, _, _⟩ := Quotient.exact (e.injective (hsub.elim (e ⟦e₁⟧) (e ⟦e₂⟧)))
  let b : ℤ := φ ((0 : ℤ), (1 : ZMod 2))
  have h2 : b + b = 0 := by
    have := φ.map_add ((0 : ℤ), (1 : ZMod 2)) (0, 1)
    rw [show ((0 : ℤ), (1 : ZMod 2)) + (0, 1) = 0 by decide, map_zero] at this
    exact this.symm
  have h1 : ((0 : ℤ), (1 : ZMod 2)) = 0 :=
    φ.injective ((show b = 0 by omega).trans (map_zero φ).symm)
  exact absurd (congrArg Prod.snd h1) (by decide)
