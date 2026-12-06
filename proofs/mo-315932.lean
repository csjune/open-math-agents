import OMAStatements.S_mo_315932

open OMA.S_mo_315932

theorem OMA.solution : type_of% @OMA.S_mo_315932.main := by
  refine ⟨⟨collapse.contDiff, fun _ => rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    refine ⟨(0, 1, 0), (1, 0, 0), (0, 0, 1), ?_⟩
    have h0 : (fun y : Jet => contact y (0, 0, 1)) = fun _ => 0 :=
      funext fun y => by change 0 - y.2.2 * 0 = 0; ring
    have h1 : (fun y : Jet => contact y (0, 1, 0)) = fun _ => 1 :=
      funext fun y => by change 1 - y.2.2 * 0 = 1; ring
    have h2 : (fun y : Jet => contact y (1, 0, 0)) = (-dp : Jet →L[ℝ] ℝ) :=
      funext fun y => by change 0 - y.2.2 * 1 = -y.2.2; ring
    simp only [contactVolume, exterior, h0, h1, h2, fderiv_const_apply,
      ContinuousLinearMap.fderiv]
    change (1 - x.2.2 * 0) * (0 - -1) - (0 - x.2.2 * 1) * (0 - 0) + (0 - x.2.2 * 0) * _ ≠ 0
    norm_num
  · have h : deriv lagrangian = fun p => p := funext fun p =>
      (((hasDerivAt_pow 2 p).div_const 2).deriv).trans (by ring)
    rw [h]
    exact fun p => deriv_id p
  · intro x
    rw [collapse.fderiv]
    exact ContinuousLinearMap.ext fun v => by
      change 0 - (0 : ℝ) * v.1 = 0
      ring
  · intro U W _ _ _ _ T F G _ _ hm hd
    let f : F →ₗ[ℝ] G := (T.dualMap.comp F.subtype).codRestrict G fun w => hm ▸ ⟨w, w.2, rfl⟩
    have hs : Function.Surjective f := fun ⟨g, hg⟩ =>
      let ⟨w, hw, he⟩ := hm ▸ hg; ⟨⟨w, hw⟩, Subtype.ext he⟩
    exact ⟨LinearEquiv.ofBijective f
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (K := ℝ) (V := F) (V₂ := G) (f := f) hd).2 hs, hs⟩, fun _ => rfl⟩
