import OMAStatements.S_arxiv_2311_18050

-- Problem: Refined Harder-Narasimhan filtrations in moduli theory
-- Upstream: formal-conjectures statements/arxiv-2311.18050.lean:0 (declaration OMA.S_arxiv_2311_18050.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped Pointwise

private lemma b_gamma_pos {N : Type*} [AddCommGroup N] [Module ℚ N]
    (B : LinearMap.BilinForm ℚ N) (hpos : ∀ x ≠ 0, 0 < B x x)
    {S : Finset N} (hne : S.Nonempty) {γ : N} (hγ : ∀ x ∈ S, B γ x = 1) :
    0 < B γ γ := by
  rcases hne with ⟨x₀, hx₀⟩
  apply hpos γ
  intro h0
  have h1 : B γ x₀ = 1 := hγ x₀ hx₀
  rw [h0, map_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

private lemma zero_mem_neg_vadd_iff {N : Type*} [AddCommGroup N] (v : N) (U : Set N) :
    (0 : N) ∈ (-v) +ᵥ U ↔ v ∈ U := by
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨u, hu, h0⟩
    rw [vadd_eq_add, neg_add_eq_zero] at h0
    rwa [h0]
  · intro hv
    exact ⟨v, hv, neg_add_cancel v⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_18050.main := by
  intro N _ _ _ B _hsym hpos S hne γ hγ
  have hb : 0 < B γ γ := b_gamma_pos B hpos hne hγ
  have hb_ne : B γ γ ≠ 0 := ne_of_gt hb
  rw [convexHull_vadd, neg_smul, zero_mem_neg_vadd_iff ((B γ γ)⁻¹ • γ), Finset.mem_convexHull]
  constructor
  · rintro ⟨w, hw0, hw1, hcm⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw1] at hcm
    refine ⟨fun x => B γ γ * w x, fun x hx => mul_nonneg (le_of_lt hb) (hw0 x hx), ?_⟩
    calc
      ∑ x ∈ S, (B γ γ * w x) • x = ∑ x ∈ S, B γ γ • (w x • id x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_smul, id_eq]
      _ = B γ γ • ∑ x ∈ S, w x • id x := (Finset.smul_sum).symm
      _ = B γ γ • ((B γ γ)⁻¹ • γ) := by rw [hcm]
      _ = (B γ γ * (B γ γ)⁻¹) • γ := smul_smul (B γ γ) (B γ γ)⁻¹ γ
      _ = γ := by rw [mul_inv_cancel₀ hb_ne, one_smul]
  · rintro ⟨c, hc0, hcsum⟩
    have hBsum : ∑ x ∈ S, c x = B γ γ := by
      have hmap : (B γ) (∑ x ∈ S, c x • x) = B γ γ := by rw [hcsum]
      rw [map_sum] at hmap
      rw [← hmap]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [map_smul, smul_eq_mul, hγ x hx, mul_one]
    have hw1 : ∑ x ∈ S, (B γ γ)⁻¹ * c x = 1 := by
      rw [← Finset.mul_sum, hBsum, inv_mul_cancel₀ hb_ne]
    refine ⟨fun x => (B γ γ)⁻¹ * c x,
      fun x hx => mul_nonneg (inv_nonneg.mpr (le_of_lt hb)) (hc0 x hx), hw1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 S id hw1]
    calc
      ∑ x ∈ S, ((B γ γ)⁻¹ * c x) • id x = ∑ x ∈ S, (B γ γ)⁻¹ • (c x • x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_smul, id_eq]
      _ = (B γ γ)⁻¹ • ∑ x ∈ S, c x • x := (Finset.smul_sum).symm
      _ = (B γ γ)⁻¹ • γ := by rw [hcsum]
