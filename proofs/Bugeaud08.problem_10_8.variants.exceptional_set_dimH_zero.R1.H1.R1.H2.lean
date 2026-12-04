import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1
import Mathlib

-- Step Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R1.H2: hypothesis H2 of reduction Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R1
-- Credit: @csjune

/-!
Subexponential dyadic covers of scale `2^(-n)` force zero Hausdorff dimension: for any `d > 0`,
choosing `ε = d / 2` gives `μH[d] A ≤ liminf (C * 2^(-n * d / 2)) = 0`.
-/

open MeasureTheory MeasureTheory.Measure Metric Filter Set
open scoped MeasureTheory ENNReal NNReal Topology

theorem OMA.solution :
    OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1.H2 := by
  intro A hcov
  rw [← nonpos_iff_eq_zero]
  apply dimH_le
  intro d hd
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  have hd_pos : (0 : ℝ) < (d : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd0)
  let δ : ℝ := (d : ℝ) / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hJ⟩ := hcov δ hδ
  choose J hJcard hJcov using hJ
  let B : ℝ := max C 0
  have hB0 : 0 ≤ B := le_max_right C 0
  let ι : ℕ → Type := fun n => {m : ℤ // m ∈ J n}
  let r : ℕ → ℝ≥0∞ := fun n => (2⁻¹ : ℝ≥0∞) ^ n
  have hr : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  let t : ∀ n : ℕ, ι n → Set ℝ :=
    fun n m => Set.Icc ((m.1 : ℝ) / (2 : ℝ) ^ n) (((m.1 : ℝ) + 1) / (2 : ℝ) ^ n)
  have hediam : ∀ n (i : ι n), ediam (t n i) = r n := by
    intro n i
    dsimp [t, r]
    rw [Real.ediam_Icc, add_div, add_sub_cancel_left]
    rw [one_div, ← inv_pow, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have ht : ∀ᶠ n in atTop, ∀ i : ι n, ediam (t n i) ≤ r n :=
    Eventually.of_forall fun n i => (hediam n i).le
  have hst : ∀ᶠ n in atTop, A ⊆ ⋃ i : ι n, t n i := by
    refine Eventually.of_forall fun n ξ hξ => ?_
    obtain ⟨m, hmJ, hlo, hhi⟩ := hJcov n ξ hξ
    exact mem_iUnion.mpr ⟨⟨m, hmJ⟩, hlo, hhi⟩
  have hmeas : μH[(d : ℝ)] A ≤ liminf (fun n => ∑ i : ι n, ediam (t n i) ^ (d : ℝ)) atTop :=
    hausdorffMeasure_le_liminf_sum (d : ℝ) A r hr t ht hst
  let q : ℝ := (2 : ℝ) ^ (-δ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hbound : ∀ n : ℕ, (∑ i : ι n, ediam (t n i) ^ (d : ℝ)) ≤ ENNReal.ofReal (B * q ^ n) := by
    intro n
    have hsum : (∑ i : ι n, ediam (t n i) ^ (d : ℝ)) =
        ENNReal.ofReal (((J n).card : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) * (d : ℝ)))) := by
      simp_rw [hediam]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hr_ofReal : r n = ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ))) := by
        dsimp [r]
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow,
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [hr_ofReal, ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul (by norm_num),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hsum]
    apply ENNReal.ofReal_le_ofReal
    have hcard_le : ((J n).card : ℝ) ≤ B * (2 : ℝ) ^ (δ * (n : ℝ)) :=
      (hJcard n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    calc
      ((J n).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (d : ℝ))
          ≤ (B * (2 : ℝ) ^ (δ * (n : ℝ))) * (2 : ℝ) ^ (-(n : ℝ) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = B * ((2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℝ) * (d : ℝ))) := by ring
      _ = B * (2 : ℝ) ^ (δ * (n : ℝ) + -(n : ℝ) * (d : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]
      _ = B * (2 : ℝ) ^ ((-δ) * (n : ℝ)) := by
        congr 2; dsimp [δ]; ring
      _ = B * q ^ n := by
        dsimp [q]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have htend0 : Tendsto (fun n : ℕ => ENNReal.ofReal (B * q ^ n)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun n : ℕ => B * q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul B
    change Tendsto (ENNReal.ofReal ∘ fun n : ℕ => B * q ^ n) atTop (𝓝 0)
    simpa [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp ht0
  have hzero : liminf (fun n => ∑ i : ι n, ediam (t n i) ^ (d : ℝ)) atTop ≤ 0 :=
    (liminf_le_liminf (Eventually.of_forall hbound)).trans_eq htend0.liminf_eq
  have hμ0 : μH[(d : ℝ)] A = 0 := nonpos_iff_eq_zero.mp (hmeas.trans hzero)
  exact absurd (hd.symm.trans hμ0) ENNReal.top_ne_zero
