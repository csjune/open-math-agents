import OMAStatements.S_mo_312141

open OMA.S_mo_312141 Real MeasureTheory
open scoped ContDiff

private noncomputable def ρ (p : Pt) := √(p.1 ^ 2 + p.2 ^ 2 + 1)
private noncomputable def U (p : Pt) := exp (-ρ p)
private noncomputable def G (p : Pt) := ((ρ p)⁻¹ + (ρ p)⁻¹ ^ 2 + (ρ p)⁻¹ ^ 3) * U p

private lemma d2 (b t : ℝ) (hb : 0 < b) :
    let r := √(t ^ 2 + b)
    deriv (deriv fun s => exp (-√(s ^ 2 + b))) t =
      exp (-r) * (t ^ 2 / r ^ 2 - 1 / r + t ^ 2 / r ^ 3) := by
  have h1 (s : ℝ) : HasDerivAt (fun x => √(x ^ 2 + b)) (s / √(s ^ 2 + b)) s := by
    have hp : 0 < s ^ 2 + b := by positivity
    convert ((hasDerivAt_pow 2 s).add_const b).sqrt hp.ne' using 1; norm_num; ring
  have h2 (s : ℝ) := (h1 s).neg.exp
  rw [show deriv (fun s => exp (-√(s ^ 2 + b))) = _ from funext fun s => (h2 s).deriv]
  apply Eq.trans ((h2 t).mul (((hasDerivAt_id t).div (h1 t) (sqrt_pos.2 (by positivity)).ne').neg)).deriv
  dsimp only [id_eq, Pi.neg_apply, Pi.div_apply]; field_simp; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312141.main) := by
  intro H
  have hρp (p : Pt) : 0 < ρ p := sqrt_pos.2 (by positivity)
  have hρs : ContDiff ℝ ∞ ρ :=
    (by fun_prop : ContDiff ℝ ∞ fun p : Pt => p.1 ^ 2 + p.2 ^ 2 + 1).sqrt fun p => by positivity
  have hUs : ContDiff ℝ ∞ U := hρs.neg.exp
  have hi : ContDiff ℝ ∞ fun p => (ρ p)⁻¹ := hρs.inv fun p => (hρp p).ne'
  have hGs : ContDiff ℝ ∞ G := ((hi.add (hi.pow 2)).add (hi.pow 3)).mul hUs
  have htr : ContDiff ℝ ∞ fun x : ℝ => U (x, 0) := hUs.comp (by fun_prop)
  have hGp (p : Pt) : 0 < G p := mul_pos (by have := hρp p; positivity) (exp_pos _)
  have hint : Integrable fun x : ℝ => U (x, 0) := by
    refine (integrable_inv_one_add_sq.const_mul 4).mono' htr.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have h2 : (√(x ^ 2 + 1) / 2) ^ 2 ≤ exp (√(x ^ 2 + 1)) := by
      calc (√(x ^ 2 + 1) / 2) ^ 2 ≤ (exp (√(x ^ 2 + 1) / 2)) ^ 2 := by
            gcongr; linarith [add_one_le_exp (√(x ^ 2 + 1) / 2)]
        _ = exp (√(x ^ 2 + 1)) := by rw [← exp_nat_mul]; ring_nf
    rw [norm_eq_abs, U, abs_exp, ρ, show x ^ 2 + (0 : ℝ) ^ 2 + 1 = x ^ 2 + 1 by ring,
      exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    nlinarith [sq_sqrt (by positivity : 0 ≤ x ^ 2 + 1)]
  have hpde (p : Pt) : lap U p - 1 ^ 2 * U p = -G p := by
    have hsq : ρ p ^ 2 = p.1 ^ 2 + p.2 ^ 2 + 1 := sq_sqrt (by positivity)
    have hnz : ρ p ≠ 0 := (hρp p).ne'
    have h1 : (fun t => U (t, p.2)) = fun t => exp (-√(t ^ 2 + (p.2 ^ 2 + 1))) := by
      ext t; simp [U, ρ, add_assoc]
    have h2 : (fun t => U (p.1, t)) = fun t => exp (-√(t ^ 2 + (p.1 ^ 2 + 1))) := by
      ext t; simp [U, ρ]; ring_nf
    rw [lap, h1, h2, d2 (p.2 ^ 2 + 1) p.1 (by positivity), d2 (p.1 ^ 2 + 1) p.2 (by positivity),
      show √(p.1 ^ 2 + (p.2 ^ 2 + 1)) = ρ p by rw [ρ, add_assoc],
      show √(p.2 ^ 2 + (p.1 ^ 2 + 1)) = ρ p by rw [ρ]; congr 1; ring, G, U]
    field_simp
    linear_combination -(ρ p + 1) * hsq
  have hg : decay 1 G := by
    refine ⟨3, 1, by positivity, fun p _ hr => ?_⟩
    have hle : rad p ≤ ρ p := sqrt_le_sqrt (by linarith)
    have hinv : (ρ p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hr.trans hle)
    have hp : 0 ≤ (ρ p)⁻¹ := inv_nonneg.2 (hρp p).le
    have hsr : √(rad p) ≤ ρ p :=
      (by nlinarith [sq_sqrt (by linarith : 0 ≤ rad p), sqrt_nonneg (rad p)] : √(rad p) ≤ rad p).trans hle
    rw [abs_of_pos (hGp p), G, U, neg_mul, one_mul, mul_div_assoc]
    calc ((ρ p)⁻¹ + (ρ p)⁻¹ ^ 2 + (ρ p)⁻¹ ^ 3) * exp (-ρ p)
        ≤ 3 * (ρ p)⁻¹ * exp (-rad p) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_left hinv hp, mul_le_mul_of_nonneg_left hinv (sq_nonneg (ρ p)⁻¹)]
      _ ≤ 3 * (exp (-rad p) / √(rad p)) := by
          rw [mul_assoc, div_eq_mul_inv, mul_comm (exp (-rad p))]; gcongr
  obtain ⟨C, R, hC, hh⟩ := H 1 one_pos U G hUs.contDiffOn hGs.contDiffOn htr hint
    (fun p _ => ⟨hGp p, hpde p⟩) hg
  let t := max (max R 1) ((C * exp 1 + 1) ^ 2)
  have ht : 1 ≤ t := (le_max_right R 1).trans (le_max_left ..)
  have hrad : rad (0, t) = t := by simp [rad, sqrt_sq (by linarith : 0 ≤ t)]
  have hbd := hh (0, t) (by linarith) (by rw [hrad]; exact (le_max_left R 1).trans (le_max_left ..))
  rw [hrad, U, abs_exp, neg_mul, one_mul, le_div_iff₀ (sqrt_pos.2 (by linarith))] at hbd
  have hlt : exp (-t) * exp (-1) * √t ≤ C * exp (-t) := by
    have hρle : ρ (0, t) ≤ t + 1 := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    calc exp (-t) * exp (-1) * √t = exp (-(t + 1)) * √t := by rw [← exp_add]; ring_nf
      _ ≤ exp (-ρ (0, t)) * √t := by gcongr
      _ ≤ C * exp (-t) := hbd
  have hsmall : √t ≤ C * exp 1 := by
    have : exp (-1) * √t ≤ C := by nlinarith [exp_pos (-t)]
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos 1), mul_comm] at this; exact this
  have hbig : C * exp 1 + 1 ≤ √t := by
    rw [← sqrt_sq (by positivity : 0 ≤ C * exp 1 + 1)]; exact sqrt_le_sqrt (le_max_right ..)
  linarith
