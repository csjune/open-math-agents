import OMAStatements.S_mo_408141

-- Reduction mo-408141.R1 of Approximation for the nth nontrivial zero of zeta(s)
-- Credit: @csjune
-- Reduces the Lambert-W zero-ordinate error bound t_n - (n - 11/8)/W((n - 11/8)/e) = O((log n)^s) (s > -1/2)
-- to two-sided sub-square-root-log bounds on the Riemann-von Mangoldt zero-counting remainder (H1 upper, H2 lower).

namespace OMA.R_mo_408141_R1

open Filter Asymptotics OMA.S_mo_408141

/-- Upper bound on the Riemann-von Mangoldt remainder: for every `ε > 0`,
`zeroCount T ≤ (T / (2π)) * log (T / (2πe)) + O((log T)^(1/2 + ε))`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
    (zeroCount T : ℝ) ≤
      T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) +
        C * Real.log T ^ ((1 : ℝ) / 2 + ε)

/-- Lower bound on the Riemann-von Mangoldt remainder: for every `ε > 0`,
`(T / (2π)) * log (T / (2πe)) - O((log T)^(1/2 + ε)) ≤ zeroCount T`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
    T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) -
      C * Real.log T ^ ((1 : ℝ) / 2 + ε) ≤ (zeroCount T : ℝ)

section Helpers

private lemma zeros_strip_finite (T : ℝ) :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T}.Finite := by
  refine (isCompact_closedBall (0 : ℂ) (1 + max T 0)).inter_riemannZetaZeros_finite.subset ?_
  rintro ρ ⟨hζ, him0, himT⟩
  refine ⟨?_, hζ⟩
  have hre_lt : ρ.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hζ
  have hre_gt : 0 < ρ.re := by
    by_contra h
    have hle : ρ.re ≤ 0 := not_lt.mp h
    have hneg : ∀ n : ℕ, ρ ≠ -(n : ℂ) := by
      intro n hn
      have := congrArg Complex.im hn
      simp at this
      linarith
    have hne1 : ρ ≠ 1 := by
      intro h1
      have := congrArg Complex.im h1
      simp at this
      linarith
    have h1sub : riemannZeta (1 - ρ) = 0 := by
      rw [riemannZeta_one_sub hneg hne1, hζ, mul_zero]
    have hre1 : 1 ≤ (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hre1 h1sub
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
  rw [abs_of_pos hre_gt, abs_of_pos him0] at hnorm
  have : ρ.im ≤ max T 0 := le_trans himT (le_max_left T 0)
  linarith

private lemma zeroCount_eq_zero_of_nonpos {T : ℝ} (hT : T ≤ 0) : zeroCount T = 0 := by
  classical
  have hf := zeros_strip_finite T
  have h1 : zeroCount T = ∑ ρ ∈ hf.toFinset, analyticOrderNatAt riemannZeta ρ := by
    unfold zeroCount
    exact finsum_mem_eq_finite_toFinset_sum _ hf
  have hemp : hf.toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    linarith [hρ.2.1, hρ.2.2]
  rw [h1, hemp, Finset.sum_empty]

private lemma zeroCount_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) : zeroCount T₁ ≤ zeroCount T₂ := by
  classical
  have hf1 := zeros_strip_finite T₁
  have hf2 := zeros_strip_finite T₂
  have h1 : zeroCount T₁ = ∑ ρ ∈ hf1.toFinset, analyticOrderNatAt riemannZeta ρ := by
    unfold zeroCount
    exact finsum_mem_eq_finite_toFinset_sum _ hf1
  have h2 : zeroCount T₂ = ∑ ρ ∈ hf2.toFinset, analyticOrderNatAt riemannZeta ρ := by
    unfold zeroCount
    exact finsum_mem_eq_finite_toFinset_sum _ hf2
  rw [h1, h2]
  refine Finset.sum_le_sum_of_subset ?_
  intro ρ hρ
  rw [Set.Finite.mem_toFinset] at hρ ⊢
  exact ⟨hρ.1, hρ.2.1, hρ.2.2.trans h⟩

private lemma lambertW_pos_and_mul_exp {x : ℝ} (hx : 0 < x) :
    0 < lambertW x ∧ lambertW x * Real.exp (lambertW x) = x := by
  let g : ℝ → ℝ := fun w => w * Real.exp w
  have hg_cont : ContinuousOn g (Set.Icc 0 x) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : x ≤ g x := by
    dsimp [g]
    have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx.le
    nlinarith
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := intermediate_value_Icc hx.le hg_cont ⟨by rw [hg0]; exact hx.le, hgx⟩
  have hw₀_pos : 0 < w₀ := by
    rcases eq_or_lt_of_le hw₀_mem.1 with h0 | hpos
    · rw [← h0, hg0] at hw₀_eq
      linarith
    · exact hpos
  let S : Set ℝ := {w : ℝ | -1 ≤ w ∧ w * Real.exp w ≤ x}
  have hw₀_in : w₀ ∈ S := ⟨by linarith, hw₀_eq.le⟩
  have hbdd : ∀ w ∈ S, w ≤ w₀ := by
    intro w hw
    by_contra hlt
    have hgt : w₀ < w := lt_of_not_ge hlt
    have hw_pos : 0 < w := lt_trans hw₀_pos hgt
    have hexp_lt : Real.exp w₀ < Real.exp w := Real.exp_lt_exp.mpr hgt
    have hmul_lt : w₀ * Real.exp w₀ < w * Real.exp w :=
      mul_lt_mul hgt hexp_lt.le (Real.exp_pos w₀) hw_pos.le
    have hweq : w₀ * Real.exp w₀ = x := hw₀_eq
    linarith [hw.2]
  have hW_eq : lambertW x = w₀ := by
    unfold lambertW
    exact le_antisymm (csSup_le ⟨w₀, hw₀_in⟩ hbdd) (le_csSup ⟨w₀, hbdd⟩ hw₀_in)
  rw [hW_eq]
  exact ⟨hw₀_pos, hw₀_eq⟩

private lemma lambertW_gt_of_mul_exp_lt {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c)
    (h : c * Real.exp c < x) : c < lambertW x := by
  obtain ⟨hw_pos, hw_eq⟩ := lambertW_pos_and_mul_exp hx
  by_contra hle
  have hw_le : lambertW x ≤ c := not_lt.mp hle
  have hexp_le : Real.exp (lambertW x) ≤ Real.exp c := Real.exp_le_exp.mpr hw_le
  have hmul_le : lambertW x * Real.exp (lambertW x) ≤ c * Real.exp c :=
    mul_le_mul hw_le hexp_le (Real.exp_pos _).le hc
  linarith

private lemma phi_sub_ge_mul_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) * Real.log a ≤
      b * Real.log (b / Real.exp 1) - a * Real.log (a / Real.exp 1) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hlog_a : Real.log (a / Real.exp 1) = Real.log a - 1 := by
    rw [Real.log_div ha.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_b : Real.log (b / Real.exp 1) = Real.log b - 1 := by
    rw [Real.log_div hb.ne' (Real.exp_pos 1).ne', Real.log_exp]
  rw [hlog_a, hlog_b]
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : b - a ≤ b * (Real.log b - Real.log a) := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    have hdiv : b * (a / b - 1) = a - b := by field_simp [hb.ne']
    linarith
  nlinarith

private lemma phi_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * Real.log (a / Real.exp 1) ≤ b * Real.log (b / Real.exp 1) := by
  have h1 := phi_sub_ge_mul_log (by linarith : 0 < a) hab
  have hlog : 0 ≤ Real.log a := Real.log_nonneg ha
  have hprod : 0 ≤ (b - a) * Real.log a := mul_nonneg (by linarith) hlog
  linarith

private lemma lambert_inv_identity {u : ℝ} (hu : 0 < u) :
    let w := lambertW (u / Real.exp 1)
    let x := u / w
    0 < w ∧ x = Real.exp (w + 1) ∧ x * Real.log (x / Real.exp 1) = u ∧ u ≤ x ^ 2 := by
  intro w x
  obtain ⟨hw_pos, hw_eq⟩ := lambertW_pos_and_mul_exp (div_pos hu (Real.exp_pos 1))
  have hx_eq : x = Real.exp (w + 1) := by
    have hu_eq : u = w * Real.exp (w + 1) := by
      have h1 := congrArg (· * Real.exp 1) hw_eq
      have h2 : u / Real.exp 1 * Real.exp 1 = u := div_mul_cancel₀ u (Real.exp_pos 1).ne'
      rw [h2] at h1
      rw [← h1, mul_assoc, ← Real.exp_add]
    dsimp [x]
    rw [hu_eq, mul_div_cancel_left₀ _ hw_pos.ne']
  have hphi : x * Real.log (x / Real.exp 1) = u := by
    have hx_pos : 0 < x := by rw [hx_eq]; exact Real.exp_pos _
    rw [Real.log_div hx_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, hx_eq, Real.log_exp]
    have : w + 1 - 1 = w := by ring
    rw [this, ← hx_eq]
    dsimp [x]
    exact div_mul_cancel₀ u hw_pos.ne'
  have hu_le : u ≤ x ^ 2 := by
    have hu_eq : u = w * x := by
      dsimp [x]
      exact (mul_div_cancel₀ u hw_pos.ne').symm
    have hw_le_x : w ≤ x := by
      rw [hx_eq]
      have h1 : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
      have h2 : Real.exp w ≤ Real.exp (w + 1) := Real.exp_le_exp.mpr (by linarith)
      linarith
    rw [hu_eq, sq]
    exact mul_le_mul_of_nonneg_right hw_le_x (by rw [hx_eq]; exact (Real.exp_pos _).le)
  exact ⟨hw_pos, hx_eq, hphi, hu_le⟩

private lemma log_eight_lt_three : Real.log 8 < 3 := by
  have h8lt : (8 : ℝ) < Real.exp 3 := by
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    linarith
  have h := Real.log_lt_log (by norm_num) h8lt
  rwa [Real.log_exp] at h

private lemma log_xsub_ge_third {n_real x Δ : ℝ} (hn : 100 ≤ n_real)
    (hlogn_gt20 : 20 < Real.log n_real)
    (hx_sq : n_real / 2 ≤ x ^ 2) (hsub : x / 2 ≤ x - Δ) (hx_pos : 0 < x) :
    (1 / 3 : ℝ) * Real.log n_real ≤ Real.log (x - Δ) := by
  have hsq : n_real / 8 ≤ (x - Δ) ^ 2 := by
    calc n_real / 8 = n_real / 2 / 4 := by ring
      _ ≤ x ^ 2 / 4 := by linarith
      _ = (x / 2) ^ 2 := by ring
      _ ≤ (x - Δ) ^ 2 := pow_le_pow_left₀ (by positivity) hsub 2
  have hlog_sq : Real.log (n_real / 8) ≤ Real.log ((x - Δ) ^ 2) :=
    Real.log_le_log (by linarith) hsq
  rw [Real.log_div (by linarith) (by norm_num), Real.log_pow] at hlog_sq
  have hlog8 := log_eight_lt_three
  push_cast at hlog_sq
  linarith

private lemma upper_zeroCount_ge {n : ℕ} {x Δ K C2 s' T0 : ℝ}
    (hK10_nn : 0 ≤ K - 10) (hC2_le : C2 ≤ K - 10)
    (hx_pos : 0 < x) (hΔ_pos : 0 < Δ)
    (hlogn_pos : 0 < Real.log (n : ℝ)) (hexp_pos : 0 < s' + 1)
    (hT0_pos : 0 < T0) (hlogT0_ge1 : 1 ≤ Real.log T0)
    (hT2_ge_T0 : T0 ≤ 2 * Real.pi * (x + Δ))
    (hlogT2_le : Real.log (2 * Real.pi * (x + Δ)) ≤ Real.log (n : ℝ))
    (hlog_x : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log x)
    (hΔ_eq : Δ = 6 * K * Real.log (n : ℝ) ^ s')
    (hphi_x : x * Real.log (x / Real.exp 1) = (n : ℝ) - 11 / 8)
    (hdiff_ge : 10 ≤ 2 * K * Real.log (n : ℝ) ^ (s' + 1) - (K - 10) * Real.log (n : ℝ) ^ (s' + 1))
    (hlow : 2 * Real.pi * (x + Δ) / (2 * Real.pi) *
        Real.log (2 * Real.pi * (x + Δ) / (2 * Real.pi * Real.exp 1)) -
        C2 * Real.log (2 * Real.pi * (x + Δ)) ^ (s' + 1) ≤ (zeroCount (2 * Real.pi * (x + Δ)) : ℝ)) :
    n ≤ zeroCount (2 * Real.pi * (x + Δ)) := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hdiv1 : 2 * Real.pi * (x + Δ) / (2 * Real.pi) = x + Δ := mul_div_cancel_left₀ _ hpi_pos.ne'
  have hdiv2 : 2 * Real.pi * (x + Δ) / (2 * Real.pi * Real.exp 1) = (x + Δ) / Real.exp 1 := by
    field_simp [hpi_pos.ne', (Real.exp_pos 1).ne']
  rw [hdiv1, hdiv2] at hlow
  have hphi_inc : Δ * Real.log x ≤
      (x + Δ) * Real.log ((x + Δ) / Real.exp 1) - x * Real.log (x / Real.exp 1) := by
    simpa using phi_sub_ge_mul_log hx_pos (by linarith : x ≤ x + Δ)
  have hΔlog : 2 * K * Real.log (n : ℝ) ^ (s' + 1) ≤ Δ * Real.log x := by
    have h1 : Δ * ((1 / 3 : ℝ) * Real.log (n : ℝ)) ≤ Δ * Real.log x :=
      mul_le_mul_of_nonneg_left hlog_x hΔ_pos.le
    have h2 : Δ * ((1 / 3 : ℝ) * Real.log (n : ℝ)) = 2 * K * Real.log (n : ℝ) ^ (s' + 1) := by
      rw [hΔ_eq, Real.rpow_add hlogn_pos, Real.rpow_one]
      ring
    linarith
  have hC2_term : C2 * Real.log (2 * Real.pi * (x + Δ)) ^ (s' + 1) ≤
      (K - 10) * Real.log (n : ℝ) ^ (s' + 1) := by
    have hlogT2_pos : 0 ≤ Real.log (2 * Real.pi * (x + Δ)) := by
      have := Real.log_le_log hT0_pos hT2_ge_T0
      linarith
    have hrpow_le : Real.log (2 * Real.pi * (x + Δ)) ^ (s' + 1) ≤ Real.log (n : ℝ) ^ (s' + 1) :=
      Real.rpow_le_rpow hlogT2_pos hlogT2_le hexp_pos.le
    calc C2 * Real.log (2 * Real.pi * (x + Δ)) ^ (s' + 1)
        ≤ (K - 10) * Real.log (2 * Real.pi * (x + Δ)) ^ (s' + 1) :=
          mul_le_mul_of_nonneg_right hC2_le (Real.rpow_nonneg hlogT2_pos _)
      _ ≤ (K - 10) * Real.log (n : ℝ) ^ (s' + 1) :=
          mul_le_mul_of_nonneg_left hrpow_le hK10_nn
  have hreal : (n : ℝ) ≤ (zeroCount (2 * Real.pi * (x + Δ)) : ℝ) := by
    rw [hphi_x] at hphi_inc
    linarith
  exact_mod_cast hreal

private lemma lower_zeroCount_lt {n : ℕ} {x Δ K C1 s' T0 T : ℝ}
    (hK10_nn : 0 ≤ K - 10) (hC1_le : C1 ≤ K - 10)
    (hx_sub_pos : 0 < x - Δ) (hΔ_pos : 0 < Δ)
    (hlogn_pos : 0 < Real.log (n : ℝ)) (hexp_pos : 0 < s' + 1)
    (hT0_pos : 0 < T0) (hT0_ge_exp : 2 * Real.pi * Real.exp 2 ≤ T0) (hlogT0_ge1 : 1 ≤ Real.log T0)
    (hT_ge_T0 : T0 ≤ T) (hTlt : T < 2 * Real.pi * (x - Δ))
    (hlogT1_le : Real.log (2 * Real.pi * (x - Δ)) ≤ Real.log (n : ℝ))
    (hlog_xsub : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (x - Δ))
    (hΔ_eq : Δ = 6 * K * Real.log (n : ℝ) ^ s')
    (hphi_x : x * Real.log (x / Real.exp 1) = (n : ℝ) - 11 / 8)
    (hdiff_ge : 10 ≤ 2 * K * Real.log (n : ℝ) ^ (s' + 1) - (K - 10) * Real.log (n : ℝ) ^ (s' + 1))
    (hup : (zeroCount T : ℝ) ≤ T / (2 * Real.pi) *
        Real.log (T / (2 * Real.pi * Real.exp 1)) + C1 * Real.log T ^ (s' + 1)) :
    zeroCount T < n := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hT_pos : 0 < T := lt_of_lt_of_le hT0_pos hT_ge_T0
  have hdiv_ge1 : 1 ≤ T / (2 * Real.pi) := by
    rw [le_div_iff₀ hpi_pos]
    have he1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    calc 1 * (2 * Real.pi) = 2 * Real.pi * 1 := by ring
      _ ≤ 2 * Real.pi * Real.exp 2 := mul_le_mul_of_nonneg_left he1 hpi_pos.le
      _ ≤ T0 := hT0_ge_exp
      _ ≤ T := hT_ge_T0
  have hdiv_le : T / (2 * Real.pi) ≤ x - Δ := by
    rw [div_le_iff₀ hpi_pos]
    linarith
  have hphi_le : T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1)) ≤
      (x - Δ) * Real.log ((x - Δ) / Real.exp 1) := by
    have hrew : T / (2 * Real.pi * Real.exp 1) = (T / (2 * Real.pi)) / Real.exp 1 := by
      field_simp [hpi_pos.ne', (Real.exp_pos 1).ne']
    rw [hrew]
    exact phi_mono hdiv_ge1 hdiv_le
  have hphi_dec : Δ * Real.log (x - Δ) ≤
      x * Real.log (x / Real.exp 1) - (x - Δ) * Real.log ((x - Δ) / Real.exp 1) := by
    simpa using phi_sub_ge_mul_log hx_sub_pos (by linarith : x - Δ ≤ x)
  have hΔlog : 2 * K * Real.log (n : ℝ) ^ (s' + 1) ≤ Δ * Real.log (x - Δ) := by
    have h1 : Δ * ((1 / 3 : ℝ) * Real.log (n : ℝ)) ≤ Δ * Real.log (x - Δ) :=
      mul_le_mul_of_nonneg_left hlog_xsub hΔ_pos.le
    have h2 : Δ * ((1 / 3 : ℝ) * Real.log (n : ℝ)) = 2 * K * Real.log (n : ℝ) ^ (s' + 1) := by
      rw [hΔ_eq, Real.rpow_add hlogn_pos, Real.rpow_one]
      ring
    linarith
  have hlogT_pos : 0 ≤ Real.log T := by
    have := Real.log_le_log hT0_pos hT_ge_T0
    linarith
  have hlogT_le : Real.log T ≤ Real.log (n : ℝ) :=
    le_trans (Real.log_le_log hT_pos hTlt.le) hlogT1_le
  have hC1_term : C1 * Real.log T ^ (s' + 1) ≤ (K - 10) * Real.log (n : ℝ) ^ (s' + 1) := by
    have hrpow_le : Real.log T ^ (s' + 1) ≤ Real.log (n : ℝ) ^ (s' + 1) :=
      Real.rpow_le_rpow hlogT_pos hlogT_le hexp_pos.le
    calc C1 * Real.log T ^ (s' + 1)
        ≤ (K - 10) * Real.log T ^ (s' + 1) :=
          mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hlogT_pos _)
      _ ≤ (K - 10) * Real.log (n : ℝ) ^ (s' + 1) :=
          mul_le_mul_of_nonneg_left hrpow_le hK10_nn
  have hreal : (zeroCount T : ℝ) < (n : ℝ) := by
    rw [hphi_x] at hphi_dec
    linarith
  exact_mod_cast hreal

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_mo_408141.main := by
  intro h1 h2 s hs
  let s' : ℝ := min s 0
  have hs'_gt : -1 / 2 < s' := lt_min hs (by norm_num)
  have hs'_le0 : s' ≤ 0 := min_le_right s 0
  have hs'_le : s' ≤ s := min_le_left s 0
  let ε : ℝ := s' + 1 / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [hs'_gt]
  have hexp_eq : (1 : ℝ) / 2 + ε = s' + 1 := by dsimp [ε]; ring
  have hexp_pos : 0 < s' + 1 := by linarith only [hs'_gt]
  obtain ⟨C1, hC1⟩ := h1 ε hε
  obtain ⟨C2, hC2⟩ := h2 ε hε
  rw [Filter.eventually_atTop] at hC1 hC2
  obtain ⟨T1_0, hT1_0⟩ := hC1
  obtain ⟨T2_0, hT2_0⟩ := hC2
  let K : ℝ := max (max C1 C2) 0 + 10
  have hK10_nn : 0 ≤ K - 10 := by dsimp [K]; linarith only [le_max_right (max C1 C2) 0]
  have hK_pos : 0 < K := by linarith only [hK10_nn]
  have hC1_le : C1 ≤ K - 10 := by
    dsimp [K]
    linarith only [le_max_left C1 C2, le_max_left (max C1 C2) 0]
  have hC2_le : C2 ≤ K - 10 := by
    dsimp [K]
    linarith only [le_max_right C1 C2, le_max_left (max C1 C2) 0]
  let T0 : ℝ := max (max T1_0 T2_0) (2 * Real.pi * Real.exp 2)
  have hT0_ge1 : T1_0 ≤ T0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hT0_ge2 : T2_0 ≤ T0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT0_ge_exp : 2 * Real.pi * Real.exp 2 ≤ T0 := le_max_right _ _
  have hT0_pos : 0 < T0 := lt_of_lt_of_le (by positivity) hT0_ge_exp
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hlogT0_ge1 : (1 : ℝ) ≤ Real.log T0 := by
    have h1 : Real.exp 1 ≤ T0 := by
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
      have he : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      calc Real.exp 1 ≤ 1 * Real.exp 2 := by linarith only [he]
        _ ≤ 2 * Real.pi * Real.exp 2 := mul_le_mul_of_nonneg_right h2pi (Real.exp_pos 2).le
        _ ≤ T0 := hT0_ge_exp
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let M0 : ℕ := zeroCount T0
  have hN_exists : ∃ N0 : ℕ,
      (M0 : ℝ) + 10 < (N0 : ℝ) ∧
      (100 : ℝ) < (N0 : ℝ) ∧
      2 * (2 * Real.pi * (6 * K) + 2) < (N0 : ℝ) ∧
      2 * Real.exp 1 * (4 * Real.pi) * Real.exp (4 * Real.pi) + 2 < (N0 : ℝ) ∧
      2 * (2 * (T0 / (2 * Real.pi) + 6 * K + 1)) ^ 2 + 2 < (N0 : ℝ) ∧
      Real.exp 20 < (N0 : ℝ) := by
    obtain ⟨N0, hN0⟩ := exists_nat_gt
      (max (max (max (max (max ((M0 : ℝ) + 10) 100) (2 * (2 * Real.pi * (6 * K) + 2)))
        (2 * Real.exp 1 * (4 * Real.pi) * Real.exp (4 * Real.pi) + 2))
        (2 * (2 * (T0 / (2 * Real.pi) + 6 * K + 1)) ^ 2 + 2))
        (Real.exp 20))
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))) hN0
    · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))) hN0
    · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))) hN0
    · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN0
    · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
    · exact lt_of_le_of_lt (le_max_right _ _) hN0
  obtain ⟨N0, hN_M0, hN_100, hN_Δ, hN_4pi, hN_T0, hN_exp20⟩ := hN_exists
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * K, Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩⟩
  have hNn : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_ge100 : (100 : ℝ) ≤ (n : ℝ) := by linarith only [hN_100, hNn]
  have hn_gt_M0 : (M0 : ℝ) + 10 < (n : ℝ) := by linarith only [hN_M0, hNn]
  have hn_gt_exp20 : Real.exp 20 < (n : ℝ) := by linarith only [hN_exp20, hNn]
  have hlogn_gt20 : (20 : ℝ) < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 20) hn_gt_exp20
    rwa [Real.log_exp] at h
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn_gt20]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_gt20]
  have hn_ge1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith only [hn_ge100]
    exact_mod_cast this
  set u : ℝ := (n : ℝ) - 11 / 8
  have hu_ge_half : (n : ℝ) / 2 ≤ u := by dsimp [u]; linarith only [hn_ge100]
  have hu_pos : 0 < u := by linarith only [hn_ge100, hu_ge_half]
  set w : ℝ := lambertW (u / Real.exp 1)
  set x : ℝ := u / w
  obtain ⟨hw_pos, _, hphi_x, hu_le_x2⟩ := lambert_inv_identity hu_pos
  have hx_pos : 0 < x := div_pos hu_pos hw_pos
  have hw_gt_4pi : 4 * Real.pi < w := by
    apply lambertW_gt_of_mul_exp_lt (div_pos hu_pos (Real.exp_pos 1)) (by positivity)
    have hpos_term : 0 < Real.exp 1 * (4 * Real.pi) * Real.exp (4 * Real.pi) := by positivity
    rw [lt_div_iff₀ (Real.exp_pos 1)]
    dsimp [u]
    linarith only [hN_4pi, hNn, hpos_term]
  set Δ : ℝ := 6 * K * Real.log (n : ℝ) ^ s'
  have hΔ_pos : 0 < Δ := mul_pos (by linarith only [hK_pos]) (Real.rpow_pos_of_pos hlogn_pos s')
  have hΔ_le_6K : Δ ≤ 6 * K := by
    have h1 : Real.log (n : ℝ) ^ s' ≤ 1 := by
      calc Real.log (n : ℝ) ^ s' ≤ Real.log (n : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hlogn_ge1 hs'_le0
        _ = 1 := Real.rpow_zero _
    calc Δ = 6 * K * Real.log (n : ℝ) ^ s' := rfl
      _ ≤ 6 * K * 1 := mul_le_mul_of_nonneg_left h1 (by linarith only [hK_pos])
      _ = 6 * K := mul_one _
  have hx_large : 2 * (T0 / (2 * Real.pi) + 6 * K + 1) ≤ x := by
    have hnn : 0 ≤ 2 * (T0 / (2 * Real.pi) + 6 * K + 1) := by positivity
    have hsq_nn : 0 ≤ (2 * (T0 / (2 * Real.pi) + 6 * K + 1)) ^ 2 := sq_nonneg _
    have h1 : (2 * (T0 / (2 * Real.pi) + 6 * K + 1)) ^ 2 ≤ u := by
      dsimp [u]; linarith only [hN_T0, hNn, hsq_nn]
    exact (sq_le_sq₀ hnn hx_pos.le).mp (le_trans h1 hu_le_x2)
  have hx_sub_ge_T0 : T0 ≤ 2 * Real.pi * (x - Δ) := by
    have h0 : 0 ≤ T0 / (2 * Real.pi) := div_nonneg hT0_pos.le hpi_pos.le
    have h1 : T0 / (2 * Real.pi) ≤ x - Δ := by linarith only [hx_large, hΔ_le_6K, hK_pos, h0]
    have h2 := mul_le_mul_of_nonneg_left h1 hpi_pos.le
    rwa [mul_div_cancel₀ _ hpi_pos.ne'] at h2
  have hx_sub_pos : 0 < x - Δ :=
    pos_of_mul_pos_right (lt_of_lt_of_le hT0_pos hx_sub_ge_T0) hpi_pos.le
  have hx_sub_ge_half : x / 2 ≤ x - Δ := by
    have h0 : 0 ≤ T0 / (2 * Real.pi) := div_nonneg hT0_pos.le hpi_pos.le
    linarith only [hx_large, hΔ_le_6K, hK_pos, h0]
  have hlog_xsub : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log (x - Δ) :=
    log_xsub_ge_third hn_ge100 hlogn_gt20 (le_trans hu_ge_half hu_le_x2) hx_sub_ge_half hx_pos
  have hlog_x : (1 / 3 : ℝ) * Real.log (n : ℝ) ≤ Real.log x :=
    le_trans hlog_xsub (Real.log_le_log hx_sub_pos (by linarith only [hΔ_pos]))
  have hT2_le_n : 2 * Real.pi * (x + Δ) ≤ (n : ℝ) := by
    have h2pix : 2 * Real.pi * x ≤ u / 2 := by
      have h2 : 2 * Real.pi / w ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hw_pos (by norm_num)]
        linarith only [hw_gt_4pi]
      calc 2 * Real.pi * x = u * (2 * Real.pi / w) := by dsimp [x]; ring
        _ ≤ u * (1 / 2) := mul_le_mul_of_nonneg_left h2 hu_pos.le
        _ = u / 2 := by ring
    have h2piΔ : 2 * Real.pi * Δ ≤ (n : ℝ) / 2 := by
      have h1 : 2 * Real.pi * Δ ≤ 2 * Real.pi * (6 * K) := mul_le_mul_of_nonneg_left hΔ_le_6K hpi_pos.le
      linarith only [h1, hN_Δ, hNn]
    dsimp [u] at h2pix
    linarith only [h2pix, h2piΔ]
  have hT1_pos : 0 < 2 * Real.pi * (x - Δ) := lt_of_lt_of_le hT0_pos hx_sub_ge_T0
  have hT2_pos : 0 < 2 * Real.pi * (x + Δ) := mul_pos hpi_pos (by linarith only [hx_pos, hΔ_pos])
  have hT2_ge_T0 : T0 ≤ 2 * Real.pi * (x + Δ) :=
    le_trans hx_sub_ge_T0 (mul_le_mul_of_nonneg_left (by linarith only [hΔ_pos]) hpi_pos.le)
  have hlogT2_le : Real.log (2 * Real.pi * (x + Δ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hT2_pos hT2_le_n
  have hlogT1_le : Real.log (2 * Real.pi * (x - Δ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hT1_pos (le_trans (mul_le_mul_of_nonneg_left (by linarith only [hΔ_pos]) hpi_pos.le) hT2_le_n)
  have hlogn_rpow_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ (s' + 1) :=
    Real.one_le_rpow hlogn_ge1 hexp_pos.le
  have hdiff_ge : (10 : ℝ) ≤
      2 * K * Real.log (n : ℝ) ^ (s' + 1) - (K - 10) * Real.log (n : ℝ) ^ (s' + 1) := by
    have heq : 2 * K * Real.log (n : ℝ) ^ (s' + 1) - (K - 10) * Real.log (n : ℝ) ^ (s' + 1) =
        (K + 10) * Real.log (n : ℝ) ^ (s' + 1) := by ring
    rw [heq]
    calc (10 : ℝ) = 10 * 1 := by ring
      _ ≤ (K + 10) * Real.log (n : ℝ) ^ (s' + 1) :=
        mul_le_mul (by linarith only [hK_pos]) hlogn_rpow_ge1 (by norm_num) (by linarith only [hK_pos])
  have hT2_mem : n ≤ zeroCount (2 * Real.pi * (x + Δ)) :=
    upper_zeroCount_ge hK10_nn hC2_le hx_pos hΔ_pos hlogn_pos hexp_pos hT0_pos hlogT0_ge1
      hT2_ge_T0 hlogT2_le hlog_x rfl hphi_x hdiff_ge
      (by simpa only [hexp_eq] using hT2_0 (2 * Real.pi * (x + Δ)) (le_trans hT0_ge2 hT2_ge_T0))
  have hT1_below : ∀ T : ℝ, T < 2 * Real.pi * (x - Δ) → zeroCount T < n := by
    intro T hTlt
    by_cases hT_le_T0 : T ≤ T0
    · have hmono : zeroCount T ≤ M0 := zeroCount_mono hT_le_T0
      have hM0_lt : (M0 : ℝ) < (n : ℝ) := by linarith only [hn_gt_M0]
      exact lt_of_le_of_lt hmono (by exact_mod_cast hM0_lt)
    · have hT_ge_T0 : T0 ≤ T := le_of_not_ge hT_le_T0
      exact lower_zeroCount_lt hK10_nn hC1_le hx_sub_pos hΔ_pos hlogn_pos hexp_pos
        hT0_pos hT0_ge_exp hlogT0_ge1 hT_ge_T0 hTlt hlogT1_le hlog_xsub rfl hphi_x hdiff_ge
        (by simpa only [hexp_eq] using hT1_0 T (le_trans hT0_ge1 hT_ge_T0))
  have hbdd : BddBelow {T : ℝ | n ≤ zeroCount T} := by
    refine ⟨0, fun T hT => ?_⟩
    by_contra hneg
    have h0 : zeroCount T = 0 := zeroCount_eq_zero_of_nonpos (le_of_not_ge hneg)
    have : n ≤ 0 := by simpa [h0] using hT
    omega
  have hord_le : ordinate n ≤ 2 * Real.pi * (x + Δ) := csInf_le hbdd hT2_mem
  have hord_ge : 2 * Real.pi * (x - Δ) ≤ ordinate n := by
    refine le_csInf ⟨2 * Real.pi * (x + Δ), hT2_mem⟩ fun T hT => ?_
    by_contra hlt
    exact not_lt_of_ge hT (hT1_below T (lt_of_not_ge hlt))
  have ht_le : t n ≤ x + Δ := by
    unfold t
    rw [div_le_iff₀ hpi_pos]
    linarith only [hord_le]
  have ht_ge : x - Δ ≤ t n := by
    unfold t
    rw [le_div_iff₀ hpi_pos]
    linarith only [hord_ge]
  have hnorm_le : ‖t n - x‖ ≤ Δ := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [ht_ge], by linarith only [ht_le]⟩
  have hrpow_s : Real.log (n : ℝ) ^ s' ≤ Real.log (n : ℝ) ^ s :=
    Real.rpow_le_rpow_of_exponent_le hlogn_ge1 hs'_le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogn_pos.le s)]
  calc ‖t n - x‖ ≤ Δ := hnorm_le
    _ = 6 * K * Real.log (n : ℝ) ^ s' := rfl
    _ ≤ 6 * K * Real.log (n : ℝ) ^ s := mul_le_mul_of_nonneg_left hrpow_s (by linarith only [hK_pos])

end OMA.R_mo_408141_R1
