import OMAStatements.S_mo_370729

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace OMA.P_mo_370729

private structure S where v : Bool
private instance : TopologicalSpace S := TopologicalSpace.generateFrom {{⟨true⟩}}

private lemma not_closed_rat (h : Closed (TopCat.of ℚ)) : False := by
  classical
  let E := (ihom (TopCat.of ℚ)).obj (TopCat.of S)
  let ev : TopCat.of ℚ ⊗ E ⟶ TopCat.of S := h.adj.counit.app (TopCat.of S)
  have mk (Z : TopCat.{0}) (Ω : Set (ℚ × Z)) (hΩ : IsOpen Ω) :
      ∃ g : Z ⟶ E, ∀ q z, ev (q, g z) = ⟨decide ((q, z) ∈ Ω)⟩ := by
    let f : TopCat.of ℚ ⊗ Z ⟶ TopCat.of S :=
      TopCat.ofHom ⟨fun p => ⟨decide (p ∈ Ω)⟩, continuous_generateFrom_iff.mpr fun _ h =>
        h ▸ by convert hΩ; ext p; simp⟩
    refine ⟨h.adj.homEquiv Z _ f, fun q z => ?_⟩
    exact congrArg (fun k : TopCat.of ℚ ⊗ Z ⟶ TopCat.of S => k (q, z))
      ((h.adj.homEquiv_symm_apply _ _ _).symm.trans (Equiv.symm_apply_apply _ f))
  obtain ⟨g₀, hg₀⟩ := mk (TopCat.of PUnit) Set.univ isOpen_univ
  obtain ⟨V, W, hV, hW, h0V, hpW, hVW⟩ := isOpen_prod_iff.mp
    ((TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton ({S.mk true} : Set S))).preimage
      ev.hom.continuous)
    0 (g₀ PUnit.unit) (show ev (0, g₀ PUnit.unit) = ⟨true⟩ by simpa using hg₀ 0 PUnit.unit)
  obtain ⟨δ, hδ, hVδ⟩ := Metric.isOpen_iff.mp hV 0 h0V
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / δ)
  let ξ : ℝ := Real.sqrt 2 / (n + 1 : ℝ)
  have hξ : 0 < ξ ∧ ξ < δ := ⟨by positivity,
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hδ).mp hn, Real.sqrt_nonneg 2])⟩
  have hirr (q : ℚ) : (q : ℝ) ≠ ξ := fun hq => irrational_sqrt_two.ne_rat (q * (n + 1 : ℚ)) <| by
    push_cast; rw [hq, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨g, hg⟩ := mk (TopCat.of ℝ) {p | |p.2| < |(p.1 : ℝ) - ξ|} <|
    isOpen_lt (continuous_abs.comp continuous_snd)
      (continuous_abs.comp ((Rat.continuous_coe_real.comp continuous_fst).sub continuous_const))
  have hg0 : g 0 = g₀ PUnit.unit := by
    let c0 : TopCat.of PUnit ⟶ TopCat.of ℝ := TopCat.ofHom (ContinuousMap.const PUnit 0)
    have h1 : (h.adj.homEquiv (TopCat.of PUnit) (TopCat.of S)).symm (c0 ≫ g) =
        (h.adj.homEquiv (TopCat.of PUnit) (TopCat.of S)).symm g₀ := by
      ext ⟨q, u⟩
      change ev (q, g 0) = ev (q, g₀ u)
      rw [hg, hg₀]
      simp [abs_pos.mpr (sub_ne_zero.mpr (hirr q))]
    exact congrArg (fun k : TopCat.of PUnit ⟶ E => k PUnit.unit)
      ((h.adj.homEquiv (TopCat.of PUnit) (TopCat.of S)).symm.injective h1)
  obtain ⟨r, hr, hgr⟩ := Metric.isOpen_iff.mp (hW.preimage g.hom.continuous) 0
    (show g 0 ∈ W from hg0.symm ▸ hpW)
  have hrW : g (r / 2) ∈ W := hgr <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp
    ((Rat.denseRange_cast (𝕜 := ℝ)).closure_range ▸ Set.mem_univ ξ)
    (min (r / 2) (min ξ (δ - ξ))) (lt_min (half_pos hr) (lt_min hξ.1 (sub_pos.mpr hξ.2)))
  have hq' : |(q : ℝ) - ξ| < min (r / 2) (min ξ (δ - ξ)) := by
    simpa [Real.dist_eq, abs_sub_comm] using hq
  have hqV : q ∈ V := hVδ <| by
    rw [Metric.mem_ball, dist_zero_right, show ‖q‖ = |(q : ℝ)| from (Real.ext_cauchy rfl).symm, abs_lt]
    have h1 := abs_lt.mp (hq'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 := abs_lt.mp (hq'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    constructor <;> linarith
  have hlt : |r / 2| < |(q : ℝ) - ξ| := of_decide_eq_true <| congrArg S.v <|
    (hg q (r / 2)).symm.trans (hVW (Set.mk_mem_prod hqV hrW))
  rw [abs_of_pos (half_pos hr)] at hlt
  exact not_lt_of_ge (hq'.le.trans (min_le_left _ _)) hlt

private lemma unitInterval_closed : Nonempty (Closed (TopCat.of (Set.Icc (0 : ℝ) 1))) :=
  let I₀ : TopCat.{0} := TopCat.of (Set.Icc (0 : ℝ) 1)
  ⟨⟨{ obj := fun Y => TopCat.of C(I₀, Y)
      map := fun f => TopCat.ofHom ⟨f.hom.comp, ContinuousMap.continuous_postcomp f.hom⟩ },
    Adjunction.mkOfHomEquiv
      { homEquiv := fun _ _ =>
          { toFun := fun f => TopCat.ofHom (ContinuousMap.curry (f.hom.comp ⟨Prod.swap, continuous_swap⟩))
            invFun := fun g => TopCat.ofHom ((ContinuousMap.uncurry g.hom).comp ⟨Prod.swap, continuous_swap⟩)
            left_inv := fun _ => by ext ⟨_, _⟩; rfl
            right_inv := fun _ => by ext _ _; rfl }
        homEquiv_naturality_left_symm := fun _ _ => by ext ⟨_, _⟩; rfl
        homEquiv_naturality_right := fun _ _ => by ext _ _; rfl }⟩⟩

private lemma over_punit_not_monoidalClosed
    [CartesianMonoidalCategory (Over (TopCat.of PUnit.{1}))] :
    IsEmpty (MonoidalClosed (Over (TopCat.of PUnit.{1}))) := ⟨fun h => by
  let e : Over (TopCat.of PUnit.{1}) ≌ TopCat.{0} :=
    Over.equivalenceOfIsTerminal TopCat.isTerminalPUnit.{0}
  let X₀ := e.inverse.obj (TopCat.of ℚ)
  let _ : e.functor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts e.functor
  have hiso : tensorLeft (TopCat.of ℚ) ≅ e.inverse ⋙ tensorLeft X₀ ⋙ e.functor :=
    NatIso.ofComponents
      (fun Y => tensorIso (e.counitIso.symm.app (TopCat.of ℚ)) (e.counitIso.symm.app Y) ≪≫
        Functor.Monoidal.μIso e.functor X₀ (e.inverse.obj Y))
      (fun {Y₁ Y₂} f => by
        simp only [Functor.comp_obj, Functor.comp_map, Iso.trans_hom, tensorIso_hom,
          Functor.Monoidal.μIso_hom]
        change (TopCat.of ℚ ◁ f) ≫ _ ≫ _ = (_ ≫ _) ≫ e.functor.map (X₀ ◁ e.inverse.map f)
        rw [Category.assoc, ← Functor.LaxMonoidal.μ_natural_right, ← Category.assoc,
          ← Category.assoc, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
          tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
          show f ≫ (e.counitIso.symm.app Y₂).hom = _ from e.counitIso.symm.hom.naturality f]
        rfl)
  exact not_closed_rat ⟨_, ((e.symm.toAdjunction.comp (h.closed X₀).adj).comp e.toAdjunction).ofNatIsoLeft hiso.symm⟩⟩

end OMA.P_mo_370729

open CategoryTheory MonoidalCategory CartesianMonoidalCategory OMA.P_mo_370729 in
theorem OMA.solution : type_of% @OMA.S_mo_370729.main :=
  ⟨⟨fun h => not_closed_rat (h.closed _)⟩,
    ⟨TopCat.of PUnit.{1}, @over_punit_not_monoidalClosed
      (CartesianMonoidalCategory.ofHasFiniteProducts (C := Over (TopCat.of PUnit.{1})))⟩,
    unitInterval_closed⟩
