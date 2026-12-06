import OMAStatements.S_mo_375813

open Set MeasureTheory Filter OMA.S_mo_375813
open scoped ContDiff ENNReal NNReal

private lemma isOpen_cusp : IsOpen cusp := by
  have h : cusp = {z : ℝ × ℝ | 1 < z.1} ∩ ({z | 0 < z.2} ∩ {z | z.2 * z.1 ^ 2 < 1}) := by
    ext ⟨x, y⟩
    simp only [cusp, mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨hx, hy, hxy⟩ <;> refine ⟨hx, hy, ?_⟩
    · rwa [inv_eq_one_div, lt_div_iff₀ (by positivity : 0 < x ^ 2)] at hxy
    · rwa [inv_eq_one_div, lt_div_iff₀ (by positivity : 0 < x ^ 2)]
  rw [h]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_snd.mul (continuous_fst.pow 2)) continuous_const))

private lemma isConnected_cusp : IsConnected cusp := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 * (p.1 ^ 2)⁻¹)
  have hcont : ContinuousOn φ (Ioi 1 ×ˢ Ioo 0 1) :=
    continuousOn_fst.prodMk (continuousOn_snd.mul
      ((continuousOn_fst.pow 2).inv₀ fun p hp =>
        pow_ne_zero 2 (by have : 1 < p.1 := hp.1; linarith)))
  have himg : φ '' (Ioi 1 ×ˢ Ioo 0 1) = cusp := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, t⟩, ⟨ha, ht0, ht1⟩, h⟩
      rcases Prod.mk.injEq .. |>.mp h with ⟨rfl, rfl⟩
      have ha1 : 1 < a := ha
      have ha2 : 0 < a ^ 2 := by nlinarith
      exact ⟨ha1, mul_pos ht0 (inv_pos.mpr ha2),
        by simpa using mul_lt_mul_of_pos_right ht1 (inv_pos.mpr ha2)⟩
    · rintro ⟨hx, hy, hy2⟩
      have hx2 : 0 < x ^ 2 := by nlinarith
      refine ⟨(x, y * x ^ 2), ⟨hx, mul_pos hy hx2, ?_⟩, ?_⟩
      · rwa [inv_eq_one_div, lt_div_iff₀ hx2] at hy2
      · simp [φ, hx2.ne']
  rw [← himg]
  exact (isConnected_Ioi.prod (isConnected_Ioo zero_lt_one)).image φ hcont

private lemma lintegral_cusp {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in cusp, g z.1 ∂volume = ∫⁻ x in Ioi (1 : ℝ), g x * ENNReal.ofReal ((x ^ 2)⁻¹) := by
  rw [← lintegral_indicator isOpen_cusp.measurableSet]
  change ∫⁻ z, cusp.indicator (fun w : ℝ × ℝ => g w.1) z ∂(volume.prod volume) = _
  rw [MeasureTheory.lintegral_prod (f := cusp.indicator (fun w : ℝ × ℝ => g w.1))
    ((hg.comp measurable_fst).indicator isOpen_cusp.measurableSet).aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext x
  by_cases hx : 1 < x
  · have hind : (fun y : ℝ => cusp.indicator (fun z : ℝ × ℝ => g z.1) (x, y)) =
        (Ioo 0 (x ^ 2)⁻¹).indicator (fun _ => g x) := by
      ext y; by_cases hy : y ∈ Ioo 0 (x ^ 2)⁻¹
      · simp [cusp, hx, hy.1, hy.2]
      · rw [indicator_of_notMem hy, indicator_of_notMem]; exact fun hc => hy ⟨hc.2.1, hc.2.2⟩
    rw [hind, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
      sub_zero, indicator_of_mem (show x ∈ Ioi 1 from hx)]
  · have hind : (fun y : ℝ => cusp.indicator (fun z : ℝ × ℝ => g z.1) (x, y)) = fun _ => 0 := by
      ext y; rw [indicator_of_notMem]; exact fun hc => hx hc.1
    rw [hind, lintegral_zero, indicator_of_notMem (show x ∉ Ioi 1 from hx)]

private lemma lintegral_cusp_Ioo {R : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in cusp, (Ioo 1 R).indicator g z.1 ∂volume =
      ∫⁻ x in Ioo (1 : ℝ) R, g x * ENNReal.ofReal ((x ^ 2)⁻¹) := by
  rw [lintegral_cusp (hg.indicator measurableSet_Ioo),
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  congr 1; ext x
  by_cases hx : x ∈ Ioo (1 : ℝ) R
  · simp [hx, show 1 < x from hx.1]
  · by_cases hx1 : 1 < x <;> simp [hx, hx1]

private lemma inv_sq_eqOn : EqOn (fun x : ℝ => (x ^ 2)⁻¹) (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) :=
  fun _ hx => by dsimp; rw [Real.rpow_neg (by linarith [mem_Ioi.mp hx]), Real.rpow_two]

private lemma integrableOn_inv_sq : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one).congr_fun
    (fun _ hx => (inv_sq_eqOn hx).symm) measurableSet_Ioi

private lemma volume_cusp : volume cusp = 1 := by
  have h := lintegral_cusp (g := fun _ => 1) measurable_const
  simp only [setLIntegral_one, one_mul] at h
  rw [h, ← ofReal_integral_eq_lintegral_ofReal integrableOn_inv_sq (ae_of_all _ fun _ => by positivity),
    setIntegral_congr_fun measurableSet_Ioi inv_sq_eqOn,
    integral_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_375813.main := by
  refine ⟨isOpen_cusp, isConnected_cusp, volume_cusp, fun p hp C => ?_⟩
  have hprob : IsProbabilityMeasure cuspVolume :=
    ⟨by rw [cuspVolume, Measure.restrict_apply_univ, volume_cusp]⟩
  let M : ℝ := 4 * (C : ℝ) + 8
  have hM : 8 ≤ M := by dsimp [M]; linarith [C.coe_nonneg]
  let ε : ℝ := Real.exp (-M)
  have hε : 0 < ε := Real.exp_pos _
  let R : ℝ := Real.exp M
  have hR2 : 2 ≤ R := by dsimp [R]; linarith [Real.add_one_le_exp M]
  have hεR : ε * R = 1 := by simp [ε, R, ← Real.exp_add]
  let f : ℝ → ℝ := fun x => Real.exp (-ε * x)
  have hf_smooth : ContDiff ℝ ∞ f := by fun_prop
  have hf_deriv (x : ℝ) : deriv f x = -ε * Real.exp (-ε * x) := by
    have hd : HasDerivAt f (Real.exp (-ε * x) * (-ε)) x := by
      simpa [f] using ((hasDerivAt_id x).const_mul (-ε)).exp
    rw [hd.deriv, mul_comm]
  have hae : ∀ᵐ z ∂cuspVolume, z ∈ cusp := ae_restrict_mem isOpen_cusp.measurableSet
  have hf_le1 : ∀ᵐ z ∂cuspVolume, f z.1 ≤ 1 := by
    filter_upwards [hae] with z hz
    exact Real.exp_le_one_iff.mpr (by nlinarith [hz.1])
  have hf_mem : MemLp (fun z : ℝ × ℝ => f z.1) p cuspVolume :=
    MemLp.of_bound (hf_smooth.continuous.comp continuous_fst).aestronglyMeasurable 1 <| by
      filter_upwards [hf_le1] with z hz
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hz
  have hfd_bound : ∀ᵐ z ∂cuspVolume, ‖deriv f z.1‖ ≤ ε := by
    filter_upwards [hf_le1] with z hz
    rw [hf_deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hε, abs_of_pos (Real.exp_pos _)]
    nlinarith
  have hfd_mem : MemLp (fun z : ℝ × ℝ => deriv f z.1) p cuspVolume :=
    MemLp.of_bound ((hf_smooth.continuous_deriv (by simp)).comp continuous_fst).aestronglyMeasurable
      ε hfd_bound
  refine ⟨f, hf_smooth, hf_mem, hfd_mem, ?_⟩
  have hderiv_norm : eLpNorm (fun z : ℝ × ℝ => deriv f z.1) p cuspVolume ≤ ENNReal.ofReal ε := by
    simpa [measure_univ] using eLpNorm_le_of_ae_bound (p := p) hfd_bound
  have hf_int : Integrable (fun z : ℝ × ℝ => f z.1) cuspVolume :=
    (hf_mem.mono_exponent hp).integrable le_rfl
  have havg_gap : ε * M / 2 ≤ 1 - ∫ w, f w.1 ∂cuspVolume := by
    have h1mf_nonneg : ∀ᵐ z ∂cuspVolume, 0 ≤ 1 - f z.1 := by
      filter_upwards [hf_le1] with z hz; linarith
    have heq : 1 - ∫ w, f w.1 ∂cuspVolume = ∫ w, (1 - f w.1) ∂cuspVolume := by
      rw [integral_sub (integrable_const 1) hf_int, integral_const, probReal_univ, one_smul]
    have h1mf_int : Integrable (fun z : ℝ × ℝ => 1 - f z.1) cuspVolume :=
      (integrable_const 1).sub hf_int
    rw [heq, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h1mf_nonneg),
      ofReal_integral_eq_lintegral_ofReal h1mf_int h1mf_nonneg]
    have hpt : ∀ᵐ z ∂cuspVolume,
        (Ioo 1 R).indicator (fun x => ENNReal.ofReal (ε * x / 2)) z.1 ≤
          ENNReal.ofReal (1 - f z.1) := by
      filter_upwards [hae] with z hz
      by_cases hx : z.1 ∈ Ioo 1 R
      · rw [indicator_of_mem hx]; apply ENNReal.ofReal_le_ofReal
        have ht0 : 0 ≤ ε * z.1 := mul_nonneg hε.le (by linarith [hx.1])
        have ht1 : ε * z.1 ≤ 1 := by nlinarith [hx.2, hεR]
        have hpos : 0 < 1 + ε * z.1 := by linarith
        have h1 : Real.exp (-ε * z.1) ≤ (1 + ε * z.1)⁻¹ := by
          rw [neg_mul, Real.exp_neg]
          exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (ε * z.1)])
        have h2 : (1 + ε * z.1)⁻¹ ≤ 1 - ε * z.1 / 2 := by
          rw [inv_eq_one_div, div_le_iff₀ hpos]
          nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
        dsimp [f]; linarith
      · rw [indicator_of_notMem hx]; exact bot_le
    have hmul : EqOn (fun x => ENNReal.ofReal (ε * x / 2) * ENNReal.ofReal ((x ^ 2)⁻¹))
        (fun x => ENNReal.ofReal ((ε / 2) * x⁻¹)) (Ioo 1 R) := fun x hx => by
      dsimp; rw [← ENNReal.ofReal_mul (by nlinarith [hx.1])]
      congr 1; have : x ≠ 0 := by linarith [hx.1]
      field_simp
    calc ENNReal.ofReal (ε * M / 2)
        = ∫⁻ x in Ioo (1 : ℝ) R, ENNReal.ofReal (ε * x / 2) * ENNReal.ofReal ((x ^ 2)⁻¹) := by
          rw [setLIntegral_congr_fun measurableSet_Ioo hmul, ← ofReal_integral_eq_lintegral_ofReal]
          · rw [← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ R),
              intervalIntegral.integral_const_mul,
              integral_inv_of_pos zero_lt_one (by linarith : (0 : ℝ) < R),
              div_one, Real.log_exp]
            ring_nf
          · exact (ContinuousOn.integrableOn_Icc
              (continuousOn_const.mul (continuousOn_id.inv₀ fun x hx => by
                dsimp; linarith [hx.1]))).mono_set Ioo_subset_Icc_self
          · exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx =>
              mul_nonneg (by linarith) (inv_nonneg.mpr (by linarith [hx.1]))
      _ = ∫⁻ z in cusp, (Ioo 1 R).indicator (fun x => ENNReal.ofReal (ε * x / 2)) z.1 ∂volume :=
          (lintegral_cusp_Ioo (ENNReal.measurable_ofReal.comp (by fun_prop))).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (1 - f z.1) ∂cuspVolume := lintegral_mono_ae hpt
  let S : Set (ℝ × ℝ) := cusp ∩ {z | z.1 ∈ Ioo 1 2}
  have hS_meas : MeasurableSet S :=
    isOpen_cusp.measurableSet.inter (measurableSet_Ioo.preimage measurable_fst)
  have hS_vol : cuspVolume S = ENNReal.ofReal (1 / 2) := by
    have hset : cuspVolume S =
        ∫⁻ z in cusp, (Ioo 1 2).indicator (fun _ => (1 : ℝ≥0∞)) z.1 ∂volume := by
      rw [cuspVolume, Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr inter_subset_left,
        ← setLIntegral_one, ← lintegral_indicator hS_meas,
        ← lintegral_indicator isOpen_cusp.measurableSet]
      congr 1; ext z; dsimp only [S]
      by_cases h1 : z ∈ cusp <;> by_cases h2 : z.1 ∈ Ioo 1 2 <;> simp [h1, h2]
      · exact h2
      · intro h; by_contra h'; exact h2 ⟨h, not_le.mp h'⟩
    rw [hset, lintegral_cusp_Ioo measurable_const,
      setLIntegral_congr_fun measurableSet_Ioo fun _ _ => one_mul _,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_inv_sq.mono_set fun _ hx => hx.1) (ae_of_all _ fun _ => by positivity),
      setIntegral_congr_fun measurableSet_Ioo (inv_sq_eqOn.mono fun _ hx => hx.1),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      integral_rpow (Or.inr ⟨by norm_num, by norm_num⟩)]
    norm_num
  let c : ℝ := ε * (M / 2 - 2)
  have hc_pos : 0 < c := by dsimp [c]; nlinarith
  have hS_lb : ∀ z, ‖S.indicator (fun _ => c) z‖ₑ ≤ ‖f z.1 - ∫ w, f w.1 ∂cuspVolume‖ₑ := fun z => by
    by_cases hzs : z ∈ S
    · rw [indicator_of_mem hzs, Real.enorm_eq_ofReal hc_pos.le, Real.enorm_eq_ofReal_abs]
      apply ENNReal.ofReal_le_ofReal
      have h1mf_le : 1 - f z.1 ≤ 2 * ε := by
        dsimp [f]; nlinarith [Real.add_one_le_exp (-ε * z.1), hzs.2.2]
      exact (show c ≤ f z.1 - ∫ w, f w.1 ∂cuspVolume by dsimp [c]; linarith).trans (le_abs_self _)
    · rw [indicator_of_notMem hzs, enorm_zero]; exact bot_le
  have hnorm_lb : ENNReal.ofReal (c / 2) ≤
      eLpNorm (fun z : ℝ × ℝ => f z.1 - ∫ w, f w.1 ∂cuspVolume) p cuspVolume := by
    have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
    refine le_trans ?_ (eLpNorm_mono_enorm hS_lb)
    by_cases hptop : p = ⊤
    · subst hptop; rw [eLpNorm_exponent_top]
      have hle : ENNReal.ofReal c ≤ eLpNormEssSup (S.indicator (fun _ => c)) cuspVolume := by
        by_contra hlt; push Not at hlt
        have h0 : cuspVolume S = 0 := measure_mono_null (fun z hz => by
          rw [mem_ofPred_eq, indicator_of_mem hz, Real.enorm_eq_ofReal hc_pos.le]
          exact not_le_of_gt hlt)
          (ae_iff.mp (ae_le_eLpNormEssSup (f := S.indicator (fun _ => c)) (μ := cuspVolume)))
        rw [hS_vol] at h0; simp at h0
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hle
    · rw [eLpNorm_indicator_const hS_meas hp0 hptop, Real.enorm_eq_ofReal hc_pos.le, hS_vol,
        show c / 2 = c * (1 / 2) by ring, ENNReal.ofReal_mul hc_pos.le,
        ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      gcongr
      have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by
            rw [div_le_one (by linarith)]; exact hp1)
  calc (C : ℝ≥0∞) * eLpNorm (fun z : ℝ × ℝ => deriv f z.1) p cuspVolume
      ≤ (C : ℝ≥0∞) * ENNReal.ofReal ε := by gcongr
    _ = ENNReal.ofReal ((C : ℝ) * ε) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ < ENNReal.ofReal (c / 2) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by
        dsimp [c, M]; nlinarith)
    _ ≤ eLpNorm (fun z : ℝ × ℝ => f z.1 - ∫ w, f w.1 ∂cuspVolume) p cuspVolume := hnorm_lb
