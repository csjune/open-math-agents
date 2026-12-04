import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3
import Mathlib

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.H2: hypothesis H2 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H2.R3
-- Credit: @csjune
-- H2 := ∀ σ : ℝ, 4 / 5 ≤ σ → σ ≤ 1 → zetaZeroCount σ 2 ≤ zetaZeroCount (4 / 5) 2

private lemma zetaZeroCount_mono_sigma {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    DensityHypothesis.zetaZeroCount σ₂ T ≤ DensityHypothesis.zetaZeroCount σ₁ T := by
  let S₁ : Set ℂ := {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}
  let S₂ : Set ℂ := {s : ℂ | σ₂ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T}
  have hsub : S₂ ⊆ S₁ := fun _ hs => ⟨hσ.trans hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
  have hbnd : Bornology.IsBounded S₁ := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨|σ₁| + 1 + |T|, fun s hs => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hre : |s.re| ≤ |σ₁| + 1 := abs_le.mpr
      ⟨by linarith [neg_abs_le σ₁, hs.1], by linarith [abs_nonneg σ₁, hs.2.1]⟩
    have him : |s.im| ≤ |T| := abs_le.mpr
      ⟨by linarith [abs_nonneg T, hs.2.2.1], by linarith [le_abs_self T, hs.2.2.2]⟩
    exact (Complex.norm_le_abs_re_add_abs_im s).trans (by linarith)
  have hfin1 : {s ∈ S₁ | riemannZeta s = 0}.Finite := hbnd.finite_riemannZeta_zeros
  have hfin2 : {s ∈ S₂ | riemannZeta s = 0}.Finite :=
    hfin1.subset fun _ hs => ⟨hsub hs.1, hs.2⟩
  change Complex.zeroCountOn riemannZeta S₂ ≤ Complex.zeroCountOn riemannZeta S₁
  rw [← Complex.zeroCountOn_sep_eq_zero riemannZeta S₂,
      ← Complex.zeroCountOn_sep_eq_zero riemannZeta S₁]
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin2,
      finsum_mem_eq_finite_toFinset_sum _ hfin1]
  refine Finset.sum_le_sum_of_subset ?_
  intro s hs
  rw [Set.Finite.mem_toFinset] at hs ⊢
  exact ⟨hsub hs.1, hs.2⟩

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H2 := by
  intro σ hσ _
  exact zetaZeroCount_mono_sigma hσ
