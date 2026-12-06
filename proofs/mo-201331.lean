import OMAStatements.S_mo_201331
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open OMA.S_mo_201331 Filter MeasureTheory Set Metric Finset
open scoped ContDiff Topology

namespace MO201331

abbrev E := Space 1
def b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
noncomputable def bk (k : ℕ) (x : E) : ℝ := b (((4 : ℝ) ^ k)⁻¹ • x)
noncomputable def u (n : ℕ) : E → ℝ :=
  ((-1 : ℝ) ^ n / (n + 1)) • ∑ k ∈ range (n + 1), bk (n + k)
noncomputable def en (f : E → ℝ) : ℝ := ∫ x, ‖fderiv ℝ f x‖ ^ 2

lemma norm_inv4 (k : ℕ) (x : E) : ‖((4 : ℝ) ^ k)⁻¹ • x‖ = ‖x‖ / (4 : ℝ) ^ k := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div]

lemma bk_one {k : ℕ} {x : E} (h : ‖x‖ ≤ (4 : ℝ) ^ k) : bk k x = 1 :=
  b.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff, norm_inv4, div_le_iff₀ (by positivity)]
    exact h.trans (by simp [b]))

lemma bk_test (k : ℕ) : test (bk k) :=
  ⟨b.contDiff.comp (contDiff_id.const_smul _), b.hasCompactSupport.comp_smul (by positivity)⟩

lemma u_test (n : ℕ) : test (u n) :=
  ⟨contDiff_const.smul (by convert ContDiff.sum (s := range (n + 1)) fun k _ => (bk_test (n + k)).1 using 1; ext; simp),
    (HasCompactSupport.finset_sum fun _ _ => (bk_test _).2).smul_left⟩

lemma sq_int {F : E → (E →L[ℝ] ℝ)} (hc : Continuous F) (hs : HasCompactSupport F) :
    Integrable fun x => ‖F x‖ ^ 2 :=
  (hc.norm.pow 2).integrable_of_hasCompactSupport (by simpa only [sq] using hs.norm.mul_right)

lemma bk_fd_zero {k : ℕ} {x : E} (h : ‖x‖ < (4 : ℝ) ^ k ∨ 2 * (4 : ℝ) ^ k < ‖x‖) :
    fderiv ℝ (bk k) x = 0 := by
  rcases h with hx | hx
  · refine (EventuallyEq.fderiv_eq ?_).trans (fderiv_const_apply 1)
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact bk_one hy.le
  · refine (EventuallyEq.fderiv_eq ?_).trans (fderiv_const_apply 0)
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact b.zero_of_le_dist (by rw [dist_zero_right, norm_inv4, le_div_iff₀ (by positivity)]; exact hy.le)

lemma en_bk (k : ℕ) : en (bk k) = en b := by
  set t : ℝ := ((4 : ℝ) ^ k)⁻¹
  have ht : 0 < t := by positivity
  unfold en
  simp_rw [show ∀ x : E, fderiv ℝ (bk k) x = t • fderiv ℝ (⇑b) (t • x) from
      fun _ => fderiv_comp_smul (f := ⇑b) t,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun z : E => ‖fderiv ℝ (⇑b) z‖ ^ 2) t (hR := ht.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma en_u (n : ℕ) : en (u n) = en b / (n + 1) := by
  have hlt {j k} (h : j < k) (x : E) : fderiv ℝ (bk j) x = 0 ∨ fderiv ℝ (bk k) x = 0 := by
    have h4 : 2 * (4 : ℝ) ^ j < (4 : ℝ) ^ k := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) h
      rw [pow_succ] at this; linarith [show (0 : ℝ) < (4 : ℝ) ^ j by positivity]
    exact (lt_or_ge ‖x‖ ((4 : ℝ) ^ k)).elim
      (fun h => Or.inr (bk_fd_zero (Or.inl h)))
      (fun h => Or.inl (bk_fd_zero (Or.inr (h4.trans_le h))))
  have hnorm (x : E) :
      ‖fderiv ℝ (u n) x‖ ^ 2 =
        ((n : ℝ) + 1)⁻¹ ^ 2 * ∑ k ∈ range (n + 1), ‖fderiv ℝ (bk (n + k)) x‖ ^ 2 := by
    let D (k) := fderiv ℝ (bk (n + k)) x
    have hd (k) := (bk_test k).1.differentiable (by simp) x
    rw [u, fderiv_const_smul (DifferentiableAt.sum fun _ _ => hd _),
      fderiv_sum fun _ _ => hd _, norm_smul, mul_pow,
      show ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1)‖ ^ 2 = ((n : ℝ) + 1)⁻¹ ^ 2 by simp [sq_abs, one_div]]
    congr 1
    change ‖∑ k ∈ range (n + 1), D k‖ ^ 2 = ∑ k ∈ range (n + 1), ‖D k‖ ^ 2
    generalize range (n + 1) = s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]
      by_cases hDa : D a = 0
      · simp [hDa, ih]
      · have h0 : ∀ k ∈ s, D k = 0 := fun k hk =>
          (lt_or_gt_of_ne (ne_of_mem_of_not_mem hk ha)).elim
            (fun _ => (hlt (by omega) x).resolve_right hDa)
            (fun _ => (hlt (by omega) x).resolve_left hDa)
        rw [sum_eq_zero h0, add_zero, sum_eq_zero fun k hk => by simp [h0 k hk], add_zero]
  unfold en
  simp_rw [hnorm]
  rw [integral_const_mul, integral_finsetSum _ fun _ _ =>
    sq_int ((bk_test _).1.continuous_fderiv (by simp)) ((bk_test _).2.fderiv (𝕜 := ℝ))]
  have := en_bk; unfold en at this
  simp [this]; field_simp

lemma u_cauchy : energyCauchy 1 u := by
  intro ε hε
  have ht : Tendsto (fun n : ℕ => en b / (n + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (en b)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually_lt_const (show 0 < ε / 4 by positivity))
  refine ⟨M, fun i hi j hj => ?_⟩
  rw [show weight 1 1 = volume.restrict (halfSpace 1) by simp [weight]]
  let d (k) := fderiv ℝ (u k)
  have hc (k) := (u_test k).1.continuous_fderiv (by simp)
  have hs (k) := (u_test k).2.fderiv (𝕜 := ℝ)
  have hI (k) := sq_int (hc k) (hs k)
  have iD := sq_int ((hc i).sub (hc j)) ((hs i).sub (hs j))
  calc (∫ x in halfSpace 1, ‖d i x - d j x‖ ^ 2)
      ≤ ∫ x, ‖d i x - d j x‖ ^ 2 :=
        setIntegral_le_integral iD (Eventually.of_forall fun _ => sq_nonneg _)
    _ ≤ ∫ x, 2 * (‖d i x‖ ^ 2 + ‖d j x‖ ^ 2) :=
        integral_mono iD (((hI i).add (hI j)).const_mul 2) fun x => by
          nlinarith [norm_sub_le (d i x) (d j x), norm_nonneg (d i x - d j x), sq_nonneg (‖d i x‖ - ‖d j x‖)]
    _ = 2 * (en (u i) + en (u j)) := by rw [integral_const_mul, integral_add (hI i) (hI j)]; rfl
    _ < ε := by rw [en_u, en_u]; linarith [hM i hi, hM j hj]

lemma no_limit (x : E) (v : ℝ) : ¬ Tendsto (fun n => u n x) atTop (𝓝 v) := by
  intro hv
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hv (1 / 2) (by norm_num)
  obtain ⟨K, hK⟩ := exists_nat_ge ‖x‖
  let m := max M K
  have h0 (n) (hn : m ≤ n) : |(-1 : ℝ) ^ n - v| < 1 / 2 := by
    have h1 : ∀ k ∈ range (n + 1), bk (n + k) x = 1 := fun k _ => bk_one <| hK.trans <| by
      exact_mod_cast ((le_max_right M K).trans (hn.trans (Nat.le_add_right n k))).trans
        (Nat.lt_pow_self (by decide : 1 < 4)).le
    have hu : u n x = (-1 : ℝ) ^ n := by
      simp [u, sum_congr rfl h1]; exact div_mul_cancel₀ _ (by positivity)
    simpa [hu, Real.dist_eq] using hM n ((le_max_left M K).trans hn)
  have ha : |1 - v| < 1 / 2 := by simpa [pow_mul] using h0 (2 * m) (by omega)
  have hb : |-1 - v| < 1 / 2 := by
    have := h0 (2 * m + 1) (by omega); rw [pow_succ, pow_mul] at this; norm_num at this; exact this
  linarith [(abs_lt.mp ha).2, (abs_lt.mp hb).1]

end MO201331

open MO201331 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201331.main) := by
  intro hall
  obtain ⟨f, hf, _⟩ := hall 1 (by decide) 1 (by norm_num) (by norm_num) u u_test u_cauchy
  have ho : IsOpen (halfSpace 1) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 1)).continuous
  simpa [ae_iff, (ho.measure_pos volume ⟨EuclideanSpace.single (Fin.last 1) 1, by simp [halfSpace]⟩).ne'] using
    hf.mono fun x h => no_limit x (f x) h
