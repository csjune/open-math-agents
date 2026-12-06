import OMAStatements.S_mo_382918

namespace MO382918

open MeasureTheory Metric Set Filter OMA.S_mo_382918
open scoped ENNReal NNReal Real

private noncomputable def kernel (z w : ℂ) : ℝ :=
  Real.log (‖z - w‖ / ‖1 - z * star w‖)

private noncomputable def phi (ζ : ℂ) : ℝ :=
  if ‖ζ‖ < 1 then ‖ζ‖ ^ (-(3 : ℝ) / 2) else ‖ζ‖ ^ (-(3 : ℝ))

private lemma phi_nonneg (ζ : ℂ) : 0 ≤ phi ζ := by
  unfold phi; split_ifs <;> positivity

private lemma measurable_phi : Measurable phi :=
  Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    (continuous_norm.measurable.pow_const _) (continuous_norm.measurable.pow_const _)

private lemma integrable_phi : Integrable phi volume := by
  have hmeas : AEStronglyMeasurable phi volume := measurable_phi.aestronglyMeasurable
  let gR : ℝ → ℝ := fun r => if r < 1 then r ^ (-(1 : ℝ) / 2) else r ^ (-(2 : ℝ))
  have hgR1 : IntegrableOn (fun r : ℝ => r ^ (-(1 : ℝ) / 2)) (Ioo (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hgR2 : IntegrableOn (fun r : ℝ => r ^ (-(2 : ℝ))) (Ici (1 : ℝ)) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
  have hgR : IntegrableOn gR (Ioi (0 : ℝ)) volume := by
    have hu : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi zero_lt_one).symm
    rw [hu]
    refine IntegrableOn.union ?_ ?_
    · exact hgR1.congr_fun (fun r hr => by simp [gR, hr.2]) measurableSet_Ioo
    · exact hgR2.congr_fun (fun r hr => by simp [gR, not_lt.mpr (mem_Ici.mp hr)]) measurableSet_Ici
  have hgT : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hprod : IntegrableOn (fun p : ℝ × ℝ => gR p.1 * (1 : ℝ)) Complex.polarCoord.target volume := by
    rw [Complex.polarCoord_target, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hgR.smul_prod hgT
  have hfin : HasFiniteIntegral phi volume := by
    change ∫⁻ ζ, ‖phi ζ‖ₑ < ⊤
    have h1 : (fun ζ => ‖phi ζ‖ₑ) = fun ζ => ENNReal.ofReal (phi ζ) := by
      ext ζ; rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (phi_nonneg ζ)]
    rw [h1, ← Complex.lintegral_comp_polarCoord_symm]
    refine lt_of_le_of_lt (setLIntegral_mono' Complex.polarCoord.open_target.measurableSet ?_)
      hprod.hasFiniteIntegral
    intro p hp
    change p ∈ Complex.polarCoord.target at hp
    rw [Complex.polarCoord_target, mem_prod, mem_Ioi] at hp
    have hp1 : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    have heq : p.1 * phi (Complex.polarCoord.symm p) = gR p.1 * 1 := by
      rw [mul_one]; dsimp [phi, gR]; rw [hnorm]
      split_ifs
      · rw [show p.1 * p.1 ^ (-(3 : ℝ) / 2) = p.1 ^ (1 : ℝ) * p.1 ^ (-(3 : ℝ) / 2) by
          rw [Real.rpow_one], ← Real.rpow_add hp1]; norm_num
      · rw [show p.1 * p.1 ^ (-(3 : ℝ)) = p.1 ^ (1 : ℝ) * p.1 ^ (-(3 : ℝ)) by
          rw [Real.rpow_one], ← Real.rpow_add hp1]; norm_num
    rw [smul_eq_mul, ← ENNReal.ofReal_mul hp1.le, heq, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (show 0 ≤ gR p.1 * 1 from by rw [← heq]; exact mul_nonneg hp1.le (phi_nonneg _))]
  exact ⟨hmeas, hfin⟩

private lemma integrable_phi_scaled (c : ℂ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun w : ℂ => phi (h⁻¹ • (w - c))) volume ∧
      ∫ w : ℂ, phi (h⁻¹ • (w - c)) = h ^ 2 * ∫ ζ : ℂ, phi ζ := by
  have h1 : Integrable (fun w : ℂ => phi (h⁻¹ • w)) volume :=
    integrable_phi.comp_smul (inv_ne_zero hh.ne')
  refine ⟨h1.comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun w : ℂ => phi (h⁻¹ • w)) c,
    Measure.integral_comp_inv_smul_of_nonneg volume phi hh.le,
    Complex.finrank_real_complex, smul_eq_mul]

private lemma norm_sub_lt_norm_one_sub {z w : ℂ} (hz : z ∈ unitDisk) (hw : w ∈ unitDisk) :
    ‖z - w‖ < ‖1 - z * star w‖ := by
  have hz' : Complex.normSq z < 1 := by
    rw [← Complex.sq_norm]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hw' : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]; nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  have hsq : Complex.normSq (z - w) < Complex.normSq (1 - z * star w) := by
    have hdiff : Complex.normSq (1 - z * star w) - Complex.normSq (z - w) =
        (1 - Complex.normSq z) * (1 - Complex.normSq w) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    nlinarith
  rw [Complex.norm_def, Complex.norm_def]
  exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hsq

private lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht.le]; ring
  rw [h1]
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)]

private lemma abs_log_div_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log (a / b)| ≤ |a - b| / min a b ∧
      |Real.log (a / b)| ≤ 2 * Real.sqrt (|a - b| / min a b) := by
  suffices ∀ {x y : ℝ}, 0 < y → y ≤ x →
      Real.log (x / y) ≤ (x - y) / y ∧ Real.log (x / y) ≤ 2 * Real.sqrt ((x - y) / y) by
    rcases le_total b a with hba | hab
    · have h1 := this hb hba
      have hge : 1 ≤ a / b := (one_le_div hb).mpr hba
      rw [abs_of_nonneg (Real.log_nonneg hge), abs_of_nonneg (sub_nonneg.mpr hba),
        min_eq_right hba]
      exact h1
    · have h1 := this ha hab
      have hge : 1 ≤ b / a := (one_le_div ha).mpr hab
      have hneg : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
      rw [hneg, abs_neg, abs_of_nonneg (Real.log_nonneg hge), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hab), min_eq_left hab]
      exact h1
  intro x y hy hyx
  set t := x / y
  have ht1 : 1 ≤ t := (one_le_div hy).mpr hyx
  have htm : (x - y) / y = t - 1 := by dsimp [t]; field_simp [hy.ne']
  rw [htm]
  refine ⟨Real.log_le_sub_one_of_pos (by linarith), ?_⟩
  have h1 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
  have h3 : Real.sqrt t - 1 ≤ Real.sqrt (t - 1) := by
    have hs1 : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ t), Real.sq_sqrt (by linarith : 0 ≤ t - 1),
      Real.sqrt_nonneg (t - 1)]
  linarith

private lemma kernel_diff_cube_le {z₁ z₂ w : ℂ} (hz₁ : z₁ ∈ unitDisk) (hz₂ : z₂ ∈ unitDisk)
    (hw : w ∈ unitDisk) (hne : z₁ ≠ z₂) (hw₁ : w ≠ z₁) (hw₂ : w ≠ z₂) :
    |kernel z₁ w - kernel z₂ w| ^ 3 ≤
      64 * (phi (‖z₁ - z₂‖⁻¹ • (w - z₁)) + phi (‖z₁ - z₂‖⁻¹ • (w - z₂))) := by
  set h := ‖z₁ - z₂‖
  have hh : 0 < h := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have ha₁ : 0 < ‖z₁ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₁.symm)
  have ha₂ : 0 < ‖z₂ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw₂.symm)
  have hab₁ : ‖z₁ - w‖ < ‖1 - z₁ * star w‖ := norm_sub_lt_norm_one_sub hz₁ hw
  have hab₂ : ‖z₂ - w‖ < ‖1 - z₂ * star w‖ := norm_sub_lt_norm_one_sub hz₂ hw
  have hb₁ : 0 < ‖1 - z₁ * star w‖ := ha₁.trans hab₁
  have hb₂ : 0 < ‖1 - z₂ * star w‖ := ha₂.trans hab₂
  have hdiff_eq : kernel z₁ w - kernel z₂ w =
      Real.log (‖z₁ - w‖ / ‖z₂ - w‖) - Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖) := by
    unfold kernel
    rw [Real.log_div ha₁.ne' hb₁.ne', Real.log_div ha₂.ne' hb₂.ne',
      Real.log_div ha₁.ne' ha₂.ne', Real.log_div hb₁.ne' hb₂.ne']
    ring
  have hda : |‖z₁ - w‖ - ‖z₂ - w‖| ≤ h := by
    calc |‖z₁ - w‖ - ‖z₂ - w‖| ≤ ‖(z₁ - w) - (z₂ - w)‖ := abs_norm_sub_norm_le _ _
      _ = h := by rw [show (z₁ - w) - (z₂ - w) = z₁ - z₂ by ring]
  have hdb : |‖1 - z₁ * star w‖ - ‖1 - z₂ * star w‖| ≤ h := by
    calc |‖1 - z₁ * star w‖ - ‖1 - z₂ * star w‖|
        ≤ ‖(1 - z₁ * star w) - (1 - z₂ * star w)‖ := abs_norm_sub_norm_le _ _
      _ = ‖z₁ - z₂‖ * ‖w‖ := by
          rw [show (1 - z₁ * star w) - (1 - z₂ * star w) = -(z₁ - z₂) * star w by ring,
            norm_mul, norm_neg, norm_star]
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw).le hh.le
      _ = h := mul_one _
  set m := min ‖z₁ - w‖ ‖z₂ - w‖
  have hm : 0 < m := lt_min ha₁ ha₂
  have hmb : m ≤ min ‖1 - z₁ * star w‖ ‖1 - z₂ * star w‖ :=
    le_min ((min_le_left _ _).trans hab₁.le) ((min_le_right _ _).trans hab₂.le)
  have hba := abs_log_div_bounds ha₁ ha₂
  have hbb := abs_log_div_bounds hb₁ hb₂
  have hra : |‖z₁ - w‖ - ‖z₂ - w‖| / min ‖z₁ - w‖ ‖z₂ - w‖ ≤ h / m :=
    div_le_div_of_nonneg_right hda hm.le
  have hrb : |‖1 - z₁ * star w‖ - ‖1 - z₂ * star w‖| /
      min ‖1 - z₁ * star w‖ ‖1 - z₂ * star w‖ ≤ h / m :=
    div_le_div₀ hh.le hdb hm hmb
  have hlin : |kernel z₁ w - kernel z₂ w| ≤ 2 * (h / m) := by
    rw [hdiff_eq]
    calc |Real.log (‖z₁ - w‖ / ‖z₂ - w‖) - Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖)|
        ≤ |Real.log (‖z₁ - w‖ / ‖z₂ - w‖)| + |Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖)| :=
          abs_sub _ _
      _ ≤ h / m + h / m := add_le_add (hba.1.trans hra) (hbb.1.trans hrb)
      _ = 2 * (h / m) := by ring
  have hsqrt : |kernel z₁ w - kernel z₂ w| ≤ 4 * Real.sqrt (h / m) := by
    rw [hdiff_eq]
    calc |Real.log (‖z₁ - w‖ / ‖z₂ - w‖) - Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖)|
        ≤ |Real.log (‖z₁ - w‖ / ‖z₂ - w‖)| + |Real.log (‖1 - z₁ * star w‖ / ‖1 - z₂ * star w‖)| :=
          abs_sub _ _
      _ ≤ 2 * Real.sqrt (h / m) + 2 * Real.sqrt (h / m) :=
          add_le_add (hba.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hra) zero_le_two))
            (hbb.2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrb) zero_le_two))
      _ = 4 * Real.sqrt (h / m) := by ring
  set u := m / h
  have hu : 0 < u := div_pos hm hh
  have hinv : h / m = u⁻¹ := by dsimp [u]; rw [inv_div]
  have hphi_u : |kernel z₁ w - kernel z₂ w| ^ 3 ≤
      64 * (if u < 1 then u ^ (-(3 : ℝ) / 2) else u ^ (-(3 : ℝ))) := by
    split_ifs with hlt
    · calc |kernel z₁ w - kernel z₂ w| ^ 3
          ≤ (4 * Real.sqrt (h / m)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hsqrt 3
        _ = 64 * (Real.sqrt u⁻¹) ^ 3 := by rw [hinv]; ring
        _ = 64 * u ^ (-(3 : ℝ) / 2) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hu.le),
              Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]
            norm_num
    · calc |kernel z₁ w - kernel z₂ w| ^ 3
          ≤ (2 * (h / m)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hlin 3
        _ = 8 * (u⁻¹) ^ 3 := by rw [hinv]; ring
        _ ≤ 64 * (u⁻¹) ^ 3 := by nlinarith [pow_nonneg (inv_nonneg.mpr hu.le) 3]
        _ = 64 * u ^ (-(3 : ℝ)) := by
            congr 1
            rw [show -(3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
              Real.rpow_natCast, inv_pow]
  have hnorm1 : ‖h⁻¹ • (w - z₁)‖ = ‖z₁ - w‖ / h := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), norm_sub_rev, inv_mul_eq_div]
  have hnorm2 : ‖h⁻¹ • (w - z₂)‖ = ‖z₂ - w‖ / h := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), norm_sub_rev, inv_mul_eq_div]
  refine hphi_u.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases min_cases ‖z₁ - w‖ ‖z₂ - w‖ with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · have hu1 : u = ‖h⁻¹ • (w - z₁)‖ := by rw [hnorm1]; change min ‖z₁ - w‖ ‖z₂ - w‖ / h = _; rw [hmin]
    rw [hu1]; exact le_add_of_nonneg_right (phi_nonneg _)
  · have hu2 : u = ‖h⁻¹ • (w - z₂)‖ := by rw [hnorm2]; change min ‖z₁ - w‖ ‖z₂ - w‖ / h = _; rw [hmin]
    rw [hu2]; exact le_add_of_nonneg_left (phi_nonneg _)

private lemma kernel_memLp {z : ℂ} (hz : z ∈ unitDisk) :
    MemLp (kernel z) 3 (volume.restrict unitDisk) := by
  have hmeas_m : Measurable (kernel z) :=
    Real.measurable_log.comp ((continuous_const.sub continuous_id).norm.measurable.div
      (continuous_const.sub (continuous_const.mul continuous_star)).norm.measurable)
  have hmeas : AEStronglyMeasurable (kernel z) (volume.restrict unitDisk) :=
    hmeas_m.aestronglyMeasurable
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
    ← integrable_norm_rpow_iff hmeas (by simp) (by simp)]
  have hdom : Integrable (fun w : ℂ => 8 * phi ((2 : ℝ)⁻¹ • (w - z))) (volume.restrict unitDisk) :=
    ((integrable_phi_scaled z zero_lt_two).1.const_mul 8).integrableOn
  refine hdom.mono' (hmeas_m.norm.pow_const _).aestronglyMeasurable ?_
  have hne : ∀ᵐ w : ℂ ∂volume, w ≠ z := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with w hw hwz
  have ha : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz.symm)
  have hab : ‖z - w‖ < ‖1 - z * star w‖ := norm_sub_lt_norm_one_sub hz hw
  have hb2 : ‖1 - z * star w‖ ≤ 2 := by
    have h1 : ‖z * star w‖ < 1 := by
      rw [norm_mul, norm_star]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
        (mem_ball_zero_iff.mp hz) (mem_ball_zero_iff.mp hw).le
    calc ‖1 - z * star w‖ ≤ ‖(1 : ℂ)‖ + ‖z * star w‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hzw2 : ‖z - w‖ < 2 := lt_of_lt_of_le hab hb2
  have hlog : |kernel z w| ≤ 2 * Real.sqrt (2 / ‖z - w‖) := by
    unfold kernel
    have hlt1 : ‖z - w‖ / ‖1 - z * star w‖ < 1 := (div_lt_one (ha.trans hab)).mpr hab
    rw [abs_of_nonpos (Real.log_nonpos (div_pos ha (ha.trans hab)).le hlt1.le),
      ← Real.log_inv, inv_div]
    exact (Real.log_le_log (div_pos (ha.trans hab) ha)
      (div_le_div_of_nonneg_right hb2 ha.le)).trans (log_le_two_sqrt (div_pos zero_lt_two ha))
  have hn2 : ‖(2 : ℝ)⁻¹ • (w - z)‖ = ‖z - w‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev, inv_mul_eq_div]
  have hlt1 : ‖(2 : ℝ)⁻¹ • (w - z)‖ < 1 := by rw [hn2]; linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
    show ENNReal.toReal (ENNReal.ofReal 3) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc |kernel z w| ^ 3 ≤ (2 * Real.sqrt (2 / ‖z - w‖)) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hlog 3
    _ = 8 * (Real.sqrt (‖z - w‖ / 2)⁻¹) ^ 3 := by rw [inv_div]; ring
    _ = 8 * phi ((2 : ℝ)⁻¹ • (w - z)) := by
        unfold phi; rw [if_pos hlt1, hn2]; congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
        norm_num

private theorem main_proof : type_of% @OMA.S_mo_382918.main := by
  intro g hg
  have hpq : Real.HolderConjugate 3 (3 / 2) := by
    constructor <;> norm_num
  have h3_eq : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  have h32_eq : (3 : ℝ≥0∞) / 2 = ENNReal.ofReal (3 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two]; norm_num
  have hg_real : MemLp g (ENNReal.ofReal (3 / 2)) (volume.restrict unitDisk) := by
    rwa [← h32_eq]
  set M := ∫ ζ : ℂ, phi ζ
  have hM : 0 ≤ M := integral_nonneg phi_nonneg
  set Gnorm := (∫ w in unitDisk, ‖g w‖ ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ)
  have hGnorm : 0 ≤ Gnorm := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  set Ctot : ℝ := Real.pi⁻¹ * (128 * M) ^ (1 / 3 : ℝ) * Gnorm
  have hCtot : 0 ≤ Ctot := by positivity
  let C_nn : ℝ≥0 := ⟨Ctot, hCtot⟩
  refine ⟨C_nn, fun z₁ hz₁ z₂ hz₂ => ?_⟩
  have hdist : dist (greenPotential g z₁) (greenPotential g z₂) ≤
      Ctot * dist z₁ z₂ ^ (2 / 3 : ℝ) := by
    by_cases heq : z₁ = z₂
    · subst heq; simp
    have hh : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    have hconj : ENNReal.HolderConjugate 3 (3 / 2) := by
      rw [h32_eq, h3_eq, ENNReal.holderConjugate_iff,
        ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hk1 : MemLp (kernel z₁) 3 (volume.restrict unitDisk) := kernel_memLp hz₁
    have hk2 : MemLp (kernel z₂) 3 (volume.restrict unitDisk) := kernel_memLp hz₂
    have hint1 : Integrable (fun w => kernel z₁ w * g w) (volume.restrict unitDisk) :=
      hk1.integrable_mul hg
    have hint2 : Integrable (fun w => kernel z₂ w * g w) (volume.restrict unitDisk) :=
      hk2.integrable_mul hg
    have hkd_mem : MemLp (fun w => kernel z₁ w - kernel z₂ w) (ENNReal.ofReal 3)
        (volume.restrict unitDisk) := by
      rw [← h3_eq]; exact hk1.sub hk2
    have hkd_cube_int : Integrable (fun w => ‖kernel z₁ w - kernel z₂ w‖ ^ (3 : ℝ))
        (volume.restrict unitDisk) := by
      simpa using (integrable_norm_rpow_iff hkd_mem.aestronglyMeasurable (by simp) (by simp)).mpr hkd_mem
    have hs1 := integrable_phi_scaled z₁ hh
    have hs2 := integrable_phi_scaled z₂ hh
    have hdom_full : Integrable (fun w => 64 * (phi (‖z₁ - z₂‖⁻¹ • (w - z₁)) +
        phi (‖z₁ - z₂‖⁻¹ • (w - z₂)))) volume := (hs1.1.add hs2.1).const_mul 64
    have hkd_bound : ∫ w in unitDisk, ‖kernel z₁ w - kernel z₂ w‖ ^ (3 : ℝ) ≤
        128 * M * ‖z₁ - z₂‖ ^ 2 := by
      have hne1 : ∀ᵐ w : ℂ ∂volume, w ≠ z₁ := by rw [ae_iff]; simp
      have hne2 : ∀ᵐ w : ℂ ∂volume, w ≠ z₂ := by rw [ae_iff]; simp
      calc ∫ w in unitDisk, ‖kernel z₁ w - kernel z₂ w‖ ^ (3 : ℝ)
          ≤ ∫ w in unitDisk, 64 * (phi (‖z₁ - z₂‖⁻¹ • (w - z₁)) +
              phi (‖z₁ - z₂‖⁻¹ • (w - z₂))) := by
            refine integral_mono_ae hkd_cube_int hdom_full.integrableOn ?_
            filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne1,
              ae_restrict_of_ae hne2] with w hw hw₁ hw₂
            rw [Real.norm_eq_abs, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact kernel_diff_cube_le hz₁ hz₂ hw heq hw₁ hw₂
        _ ≤ ∫ w : ℂ, 64 * (phi (‖z₁ - z₂‖⁻¹ • (w - z₁)) +
              phi (‖z₁ - z₂‖⁻¹ • (w - z₂))) :=
            setIntegral_le_integral hdom_full (Eventually.of_forall fun _ =>
              mul_nonneg (by norm_num) (add_nonneg (phi_nonneg _) (phi_nonneg _)))
        _ = 64 * (‖z₁ - z₂‖ ^ 2 * M + ‖z₁ - z₂‖ ^ 2 * M) := by
            rw [integral_const_mul, integral_add hs1.1 hs2.1, hs1.2, hs2.2]
        _ = 128 * M * ‖z₁ - z₂‖ ^ 2 := by ring
    have hholder : ∫ w in unitDisk, ‖kernel z₁ w - kernel z₂ w‖ * ‖g w‖ ≤
        (∫ w in unitDisk, ‖kernel z₁ w - kernel z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) * Gnorm := by
      simpa [Gnorm, show (1 / (3 / 2 : ℝ) : ℝ) = 2 / 3 by norm_num] using
        integral_mul_norm_le_Lp_mul_Lq hpq hkd_mem hg_real
    have hnorm_le : (∫ w in unitDisk, ‖kernel z₁ w - kernel z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) ≤
        (128 * M) ^ (1 / 3 : ℝ) * dist z₁ z₂ ^ (2 / 3 : ℝ) := by
      rw [dist_eq_norm]
      calc (∫ w in unitDisk, ‖kernel z₁ w - kernel z₂ w‖ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
          ≤ (128 * M * ‖z₁ - z₂‖ ^ 2) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hkd_bound (by norm_num)
        _ = (128 * M) ^ (1 / 3 : ℝ) * (‖z₁ - z₂‖ ^ 2) ^ (1 / 3 : ℝ) :=
            Real.mul_rpow (by positivity) (sq_nonneg _)
        _ = (128 * M) ^ (1 / 3 : ℝ) * ‖z₁ - z₂‖ ^ (2 / 3 : ℝ) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
    have hsub : greenPotential g z₁ - greenPotential g z₂ =
        Real.pi⁻¹ * ∫ w in unitDisk, (kernel z₁ w - kernel z₂ w) * g w := by
      simp only [greenPotential, ← mul_sub]
      congr 1
      change (∫ w in unitDisk, kernel z₁ w * g w) - ∫ w in unitDisk, kernel z₂ w * g w = _
      rw [← integral_sub hint1 hint2]
      simp only [sub_mul]
    rw [Real.dist_eq, hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    calc Real.pi⁻¹ * |∫ w in unitDisk, (kernel z₁ w - kernel z₂ w) * g w|
        ≤ Real.pi⁻¹ * ∫ w in unitDisk, ‖(kernel z₁ w - kernel z₂ w) * g w‖ :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      _ = Real.pi⁻¹ * ∫ w in unitDisk, ‖kernel z₁ w - kernel z₂ w‖ * ‖g w‖ := by
          simp_rw [norm_mul]
      _ ≤ Real.pi⁻¹ * ((128 * M) ^ (1 / 3 : ℝ) * dist z₁ z₂ ^ (2 / 3 : ℝ) * Gnorm) :=
          mul_le_mul_of_nonneg_left
            (hholder.trans (mul_le_mul_of_nonneg_right hnorm_le hGnorm)) (by positivity)
      _ = Ctot * dist z₁ z₂ ^ (2 / 3 : ℝ) := by dsimp [Ctot]; ring
  rw [edist_dist, edist_dist]
  calc ENNReal.ofReal (dist (greenPotential g z₁) (greenPotential g z₂))
      ≤ ENNReal.ofReal (Ctot * dist z₁ z₂ ^ (2 / 3 : ℝ)) := ENNReal.ofReal_le_ofReal hdist
    _ = ENNReal.ofReal Ctot * ENNReal.ofReal (dist z₁ z₂ ^ (2 / 3 : ℝ)) :=
        ENNReal.ofReal_mul hCtot
    _ = (C_nn : ℝ≥0∞) *
          (ENNReal.ofReal (dist z₁ z₂)) ^ (((2 : ℝ≥0) / 3 : ℝ≥0) : ℝ) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hCtot,
          ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)]
        simp only [NNReal.coe_div, NNReal.coe_ofNat]; rfl

end MO382918

theorem OMA.solution : type_of% @OMA.S_mo_382918.main :=
  MO382918.main_proof
