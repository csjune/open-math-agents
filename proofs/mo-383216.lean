import OMAStatements.S_mo_383216

namespace MO383216

open OMA.S_mo_383216 Complex

private noncomputable def wt (z : ℤ × ℤ) : ℝ :=
  1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2

private def l1 (z : ℤ × ℤ) : ℝ :=
  ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)

private noncomputable def phase (θ : ℝ) (a b : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ * (a : ℂ) * (b : ℂ))

private lemma wt_pos (z : ℤ × ℤ) : 0 < wt z := by
  unfold wt; positivity

private lemma l1_nonneg (z : ℤ × ℤ) : 0 ≤ l1 z := by
  unfold l1; positivity

private lemma norm_phase (θ : ℝ) (a b : ℤ) : ‖phase θ a b‖ = 1 := by
  unfold phase
  have h : (2 : ℂ) * Real.pi * I * θ * (a : ℂ) * (b : ℂ) =
      ((2 * Real.pi * θ * (a : ℝ) * (b : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, norm_exp_ofReal_mul_I]

private lemma int_abs_eq_natAbs (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma int_sq_eq_natAbs_sq (k : ℤ) : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
  rw [← sq_abs (k : ℝ), int_abs_eq_natAbs]

private lemma wt_le_peetre (z u : ℤ × ℤ) :
    wt z ≤ 2 * wt u * wt (z.1 - u.1, z.2 - u.2) := by
  unfold wt
  have h1 : (z.1 : ℝ) = (u.1 : ℝ) + ((z.1 - u.1 : ℤ) : ℝ) := by push_cast; ring
  have h2 : (z.2 : ℝ) = (u.2 : ℝ) + ((z.2 - u.2 : ℤ) : ℝ) := by push_cast; ring
  rw [h1, h2]
  nlinarith [sq_nonneg ((u.1 : ℝ) - ((z.1 - u.1 : ℤ) : ℝ)),
    sq_nonneg ((u.2 : ℝ) - ((z.2 - u.2 : ℤ) : ℝ)),
    sq_nonneg (u.1 : ℝ), sq_nonneg (u.2 : ℝ),
    sq_nonneg ((z.1 - u.1 : ℤ) : ℝ), sq_nonneg ((z.2 - u.2 : ℤ) : ℝ)]

private lemma l1_le_add (z u : ℤ × ℤ) :
    l1 z ≤ l1 u + l1 (z.1 - u.1, z.2 - u.2) := by
  unfold l1
  have h1 : z.1.natAbs ≤ u.1.natAbs + (z.1 - u.1).natAbs := by
    simpa [add_sub_cancel] using Int.natAbs_add_le u.1 (z.1 - u.1)
  have h2 : z.2.natAbs ≤ u.2.natAbs + (z.2 - u.2).natAbs := by
    simpa [add_sub_cancel] using Int.natAbs_add_le u.2 (z.2 - u.2)
  exact_mod_cast (show z.1.natAbs + z.2.natAbs ≤
    (u.1.natAbs + u.2.natAbs) + ((z.1 - u.1).natAbs + (z.2 - u.2).natAbs) by omega)

private lemma wt_le_one_add_l1_sq (z : ℤ × ℤ) : wt z ≤ (1 + l1 z) ^ 2 := by
  unfold wt l1
  rw [int_sq_eq_natAbs_sq z.1, int_sq_eq_natAbs_sq z.2, Nat.cast_add]
  nlinarith [Nat.cast_nonneg (α := ℝ) z.1.natAbs, Nat.cast_nonneg (α := ℝ) z.2.natAbs]

private lemma l1_le_wt (z : ℤ × ℤ) : l1 z ≤ wt z := by
  unfold l1 wt
  rw [int_sq_eq_natAbs_sq z.1, int_sq_eq_natAbs_sq z.2, Nat.cast_add]
  nlinarith [sq_nonneg ((z.1.natAbs : ℝ) - 1 / 2), sq_nonneg ((z.2.natAbs : ℝ) - 1 / 2)]

private lemma pow_le_const_mul_exp {c : ℝ} (hc : 0 < c) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ m ≤ ((m.factorial : ℝ) * Real.exp c / c ^ m) * Real.exp (c * t) := by
  have h1 : (c * (1 + t)) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * (1 + t)) :=
    Real.pow_div_factorial_le_exp (c * (1 + t)) (by positivity) m
  rw [mul_pow, mul_add, mul_one, Real.exp_add,
    div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < c ^ m)]
  linarith

private lemma summable_wt_inv_sq : Summable (fun z : ℤ × ℤ => (wt z ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)))
    gcongr; linarith
  have hint : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) :=
    summable_int_iff_summable_nat_and_neg.2 ⟨hnat, by simpa using hnat⟩
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_)
    (hint.mul_of_nonneg hint (fun _ => by positivity) (fun _ => by positivity))
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  unfold wt; nlinarith [sq_nonneg (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]

private lemma smooth_wt_pow_summable {a : ℤ × ℤ → ℂ} (ha : a ∈ A_smooth) (k : ℕ) :
    Summable (fun z : ℤ × ℤ => wt z ^ k * ‖a z‖) := by
  obtain ⟨C, hC⟩ := ha (k + 2)
  refine Summable.of_nonneg_of_le (fun z => by have := wt_pos z; positivity) (fun z => ?_)
    (summable_wt_inv_sq.mul_left (max C 0))
  have hw2 : 0 < wt z ^ 2 := by have := wt_pos z; positivity
  have hle : wt z ^ 2 * (wt z ^ k * ‖a z‖) ≤ max C 0 := by
    have heq : wt z ^ 2 * (wt z ^ k * ‖a z‖) =
        (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (k + 2) * ‖a z‖ := by unfold wt; ring
    rw [heq]; exact (hC z).trans (le_max_left _ _)
  simpa [div_eq_mul_inv] using (le_div_iff₀' hw2).2 hle

private lemma smooth_isL1 {a : ℤ × ℤ → ℂ} (ha : a ∈ A_smooth) : IsL1 a := by
  simpa [IsL1] using smooth_wt_pow_summable ha 0

private lemma alg_subset_hol : A_alg ⊆ A_hol := by
  intro a ha
  refine ⟨1, one_pos, ∑ z ∈ ha.toFinset, Real.exp (l1 z) * ‖a z‖, fun z => ?_⟩
  simp only [one_mul]
  change Real.exp (l1 z) * ‖a z‖ ≤ _
  by_cases hz : z ∈ ha.toFinset
  · exact Finset.single_le_sum (f := fun u => Real.exp (l1 u) * ‖a u‖)
      (fun u _ => by positivity) hz
  · have ha0 : a z = 0 := by by_contra hne; exact hz (ha.mem_toFinset.2 hne)
    rw [ha0, norm_zero, mul_zero]
    exact Finset.sum_nonneg (fun u _ => by positivity)

private lemma hol_subset_smooth : A_hol ⊆ A_smooth := by
  rintro a ⟨c, hc, C, hC⟩ k
  set M := ((2 * k).factorial : ℝ) * Real.exp c / c ^ (2 * k)
  refine ⟨M * max C 0, fun z => ?_⟩
  have h1 : wt z ^ k ≤ (1 + l1 z) ^ (2 * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (wt_pos z).le (wt_le_one_add_l1_sq z) k
  have h2 := pow_le_const_mul_exp hc (2 * k) (l1 z) (l1_nonneg z)
  have h3 : Real.exp (c * l1 z) * ‖a z‖ ≤ max C 0 := (hC z).trans (le_max_left _ _)
  calc wt z ^ k * ‖a z‖
      ≤ (1 + l1 z) ^ (2 * k) * ‖a z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ M * (Real.exp (c * l1 z) * ‖a z‖) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ ≤ M * max C 0 := mul_le_mul_of_nonneg_left h3 (by positivity)

private lemma alg_dense : IsL1Dense A_alg := by
  intro a ha ε hε
  have hsum : HasSum (fun z : ℤ × ℤ => ‖a z‖) (l1Norm a) := ha.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsum
  obtain ⟨F, hF⟩ := hsum ε hε
  let s : ℤ × ℤ → ℂ := fun z => if z ∈ F then a z else 0
  have hs_alg : s ∈ A_alg :=
    F.finite_toSet.subset (fun z hz => by
      simp only [Function.mem_support, s] at hz
      by_contra hnot; exact hz (if_neg hnot))
  have hs_l1 : IsL1 s := smooth_isL1 (hol_subset_smooth (alg_subset_hol hs_alg))
  have hdiff_l1 : IsL1 (a - s) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun z => by by_cases hz : z ∈ F <;> simp [s, hz]) ha
  have hsum_eq : l1Norm a = l1Norm s + l1Norm (a - s) := by
    unfold l1Norm
    rw [← hs_l1.tsum_add hdiff_l1]
    exact tsum_congr fun z => by by_cases hz : z ∈ F <;> simp [s, hz]
  have hs_norm : l1Norm s = ∑ z ∈ F, ‖a z‖ := by
    unfold l1Norm
    rw [tsum_eq_sum (s := F) (fun z hz => by simp [s, hz])]
    exact Finset.sum_congr rfl (fun z hz => by simp [s, hz])
  have hclose := hF F le_rfl
  rw [Real.dist_eq] at hclose
  refine ⟨s, hs_alg, hs_l1, ?_⟩
  linarith [neg_abs_le (∑ z ∈ F, ‖a z‖ - l1Norm a)]

private lemma dense_mono {S T : Set (ℤ × ℤ → ℂ)} (hST : S ⊆ T) (hS : IsL1Dense S) :
    IsL1Dense T := by
  intro a ha ε hε
  obtain ⟨s, hs, hsl1, hlt⟩ := hS a ha ε hε
  exact ⟨s, hST hs, hsl1, hlt⟩

private lemma zero_mem_alg : (0 : ℤ × ℤ → ℂ) ∈ A_alg := by simp [A_alg]

private lemma unitElem_mem_alg : unitElem ∈ A_alg :=
  (Set.finite_singleton ((0 : ℤ), (0 : ℤ))).subset fun z hz => by
    simp only [Function.mem_support, unitElem] at hz
    by_contra hne; exact hz (if_neg hne)

private lemma alg_closed (θ : ℝ) : IsClosedDenseStarSubalg θ A_alg := by
  refine ⟨fun a ha => smooth_isL1 (hol_subset_smooth (alg_subset_hol ha)),
    zero_mem_alg, unitElem_mem_alg,
    fun a ha b hb => (ha.union hb).subset (Function.support_add a b),
    fun c a ha => ha.subset (fun z hz => right_ne_zero_of_mul (by simpa using hz)),
    ?_, ?_, ?_, ?_, alg_dense⟩
  · intro a ha b hb
    let P := ha.toFinset.product hb.toFinset
    refine (P.image (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (p.1.1 + p.2.1, p.1.2 + p.2.2))).finite_toSet.subset ?_
    intro z hz
    simp only [Function.mem_support, twistedMul] at hz
    by_contra hnot
    apply hz
    refine (tsum_congr fun u => ?_).trans tsum_zero
    by_cases hu : u ∈ ha.toFinset
    · by_cases hv : (z.1 - u.1, z.2 - u.2) ∈ hb.toFinset
      · exfalso; apply hnot
        simp only [Finset.mem_coe, Finset.mem_image]
        exact ⟨(u, (z.1 - u.1, z.2 - u.2)), Finset.mem_product.2 ⟨hu, hv⟩, by ext <;> simp⟩
      · have h0 : b (z.1 - u.1, z.2 - u.2) = 0 := by
          by_contra hne; exact hv (hb.mem_toFinset.2 hne)
        simp [h0]
    · have h0 : a u = 0 := by by_contra hne; exact hu (ha.mem_toFinset.2 hne)
      simp [h0]
  · intro a ha
    refine (ha.toFinset.image (fun u : ℤ × ℤ => (-u.1, -u.2))).finite_toSet.subset ?_
    intro z hz
    simp only [Function.mem_support, twistedStar] at hz
    have hne : a (-z.1, -z.2) ≠ 0 := by intro h0; apply hz; simp [h0]
    simp only [Finset.mem_coe, Finset.mem_image]
    exact ⟨(-z.1, -z.2), ha.mem_toFinset.2 hne, by ext <;> simp⟩
  · intro a ha
    exact ha.subset fun z hz => (by simp [delta1] at hz; exact hz.2)
  · intro a ha
    exact ha.subset fun z hz => (by simp [delta2] at hz; exact hz.2)

private lemma delta_norm_le (f : ℤ × ℤ → ℂ) (k : ℤ × ℤ → ℤ)
    (hk : ∀ z, (k z).natAbs ≤ z.1.natAbs + z.2.natAbs) (z : ℤ × ℤ) :
    ‖(2 * Real.pi * I * (k z : ℂ)) * f z‖ ≤ 2 * Real.pi * l1 z * ‖f z‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
    int_abs_eq_natAbs]
  have hle : ((k z).natAbs : ℝ) ≤ l1 z := by unfold l1; exact_mod_cast hk z
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hf : 0 ≤ ‖f z‖ := norm_nonneg (f z)
  gcongr

private lemma hol_of_bound_l1 {a b : ℤ × ℤ → ℂ} (ha : a ∈ A_hol)
    (hb : ∀ z, ‖b z‖ ≤ 2 * Real.pi * l1 z * ‖a z‖) : b ∈ A_hol := by
  obtain ⟨c, hc, C, hC⟩ := ha
  refine ⟨c / 2, by positivity, (4 * Real.pi / c) * max C 0, fun z => ?_⟩
  have hlin : (c / 2) * l1 z ≤ Real.exp ((c / 2) * l1 z) := by
    linarith [Real.add_one_le_exp ((c / 2) * l1 z)]
  have hmul : Real.exp ((c / 2) * l1 z) * l1 z ≤ (2 / c) * Real.exp (c * l1 z) := by
    have h1 := mul_le_mul_of_nonneg_left hlin (Real.exp_pos ((c / 2) * l1 z)).le
    rw [← Real.exp_add, show (c / 2) * l1 z + (c / 2) * l1 z = c * l1 z by ring] at h1
    have h2 : Real.exp ((c / 2) * l1 z) * l1 z * (c / 2) ≤ Real.exp (c * l1 z) := by linarith
    calc Real.exp ((c / 2) * l1 z) * l1 z
        ≤ Real.exp (c * l1 z) / (c / 2) := (le_div_iff₀ (by positivity : 0 < c / 2)).2 h2
      _ = (2 / c) * Real.exp (c * l1 z) := by ring
  have hC' : Real.exp (c * l1 z) * ‖a z‖ ≤ max C 0 := (hC z).trans (le_max_left _ _)
  calc Real.exp ((c / 2) * l1 z) * ‖b z‖
      ≤ Real.exp ((c / 2) * l1 z) * (2 * Real.pi * l1 z * ‖a z‖) :=
        mul_le_mul_of_nonneg_left (hb z) (Real.exp_pos _).le
    _ = 2 * Real.pi * (Real.exp ((c / 2) * l1 z) * l1 z) * ‖a z‖ := by ring
    _ ≤ 2 * Real.pi * ((2 / c) * Real.exp (c * l1 z)) * ‖a z‖ := by
        have : 0 ≤ 2 * Real.pi := by positivity
        have : 0 ≤ ‖a z‖ := norm_nonneg _
        gcongr
    _ = (4 * Real.pi / c) * (Real.exp (c * l1 z) * ‖a z‖) := by ring
    _ ≤ (4 * Real.pi / c) * max C 0 := mul_le_mul_of_nonneg_left hC' (by positivity)

private lemma smooth_of_bound_l1 {a b : ℤ × ℤ → ℂ} (ha : a ∈ A_smooth)
    (hb : ∀ z, ‖b z‖ ≤ 2 * Real.pi * l1 z * ‖a z‖) : b ∈ A_smooth := by
  intro k
  obtain ⟨C, hC⟩ := ha (k + 1)
  refine ⟨2 * Real.pi * max C 0, fun z => ?_⟩
  have hw : 0 ≤ wt z ^ k := by have := wt_pos z; positivity
  calc wt z ^ k * ‖b z‖
      ≤ wt z ^ k * (2 * Real.pi * l1 z * ‖a z‖) := mul_le_mul_of_nonneg_left (hb z) hw
    _ ≤ wt z ^ k * (2 * Real.pi * wt z * ‖a z‖) := by
        have : 0 ≤ 2 * Real.pi := by positivity
        have : 0 ≤ ‖a z‖ := norm_nonneg _
        have := l1_le_wt z
        gcongr
    _ = 2 * Real.pi * (wt z ^ (k + 1) * ‖a z‖) := by ring
    _ ≤ 2 * Real.pi * max C 0 :=
        mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left _ _)) (by positivity)

private lemma norm_twistedStar (θ : ℝ) (a : ℤ × ℤ → ℂ) (z : ℤ × ℤ) :
    ‖twistedStar θ a z‖ = ‖a (-z.1, -z.2)‖ := by
  unfold twistedStar
  rw [norm_mul, norm_star, show Complex.exp (2 * Real.pi * I * θ * (z.1 : ℂ) * (z.2 : ℂ)) =
    phase θ z.1 z.2 from rfl, norm_phase, mul_one]

private lemma hol_closed (θ : ℝ) : IsClosedDenseStarSubalg θ A_hol := by
  refine ⟨fun a ha => smooth_isL1 (hol_subset_smooth ha),
    alg_subset_hol zero_mem_alg, alg_subset_hol unitElem_mem_alg, ?_, ?_, ?_, ?_,
    fun a ha => hol_of_bound_l1 ha (delta_norm_le a Prod.fst (fun z => Nat.le_add_right _ _)),
    fun a ha => hol_of_bound_l1 ha (delta_norm_le a Prod.snd (fun z => Nat.le_add_left _ _)),
    dense_mono alg_subset_hol alg_dense⟩
  · rintro a ⟨c1, hc1, C1, hC1⟩ b ⟨c2, hc2, C2, hC2⟩
    set c := min c1 c2
    refine ⟨c, lt_min hc1 hc2, max C1 0 + max C2 0, fun z => ?_⟩
    have ha' : Real.exp (c * l1 z) * ‖a z‖ ≤ max C1 0 :=
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (l1_nonneg z)))
        (norm_nonneg _)).trans ((hC1 z).trans (le_max_left _ _))
    have hb' : Real.exp (c * l1 z) * ‖b z‖ ≤ max C2 0 :=
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _) (l1_nonneg z)))
        (norm_nonneg _)).trans ((hC2 z).trans (le_max_left _ _))
    calc Real.exp (c * l1 z) * ‖(a + b) z‖
        ≤ Real.exp (c * l1 z) * (‖a z‖ + ‖b z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
      _ ≤ max C1 0 + max C2 0 := by linarith
  · rintro d a ⟨c, hc, C, hC⟩
    refine ⟨c, hc, ‖d‖ * max C 0, fun z => ?_⟩
    change Real.exp (c * l1 z) * ‖d * a z‖ ≤ _
    rw [norm_mul]
    calc Real.exp (c * l1 z) * (‖d‖ * ‖a z‖) = ‖d‖ * (Real.exp (c * l1 z) * ‖a z‖) := by ring
      _ ≤ ‖d‖ * max C 0 := mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left _ _)) (norm_nonneg _)
  · rintro a ⟨c1, hc1, C1, hC1⟩ b ⟨c2, hc2, C2, hC2⟩
    set c := min c1 c2 / 2
    have hc : 0 < c := by positivity
    let a' : ℤ × ℤ → ℂ := fun u => (Real.exp (c * l1 u) : ℂ) * a u
    have ha'_hol : a' ∈ A_hol := by
      refine ⟨c, hc, C1, fun u => ?_⟩
      change Real.exp (c * l1 u) * ‖(Real.exp (c * l1 u) : ℂ) * a u‖ ≤ C1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
        ← Real.exp_add]
      have h2c : c * l1 u + c * l1 u ≤ c1 * l1 u := by
        have hle : 2 * c ≤ c1 := by change 2 * (min c1 c2 / 2) ≤ c1; linarith [min_le_left c1 c2]
        nlinarith [l1_nonneg u]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2c) (norm_nonneg _)).trans (hC1 u)
    have ha'_l1 : Summable (fun u : ℤ × ℤ => Real.exp (c * l1 u) * ‖a u‖) := by
      have h := smooth_isL1 (hol_subset_smooth ha'_hol)
      simpa only [a', IsL1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] using h
    refine ⟨c, hc, (∑' u : ℤ × ℤ, Real.exp (c * l1 u) * ‖a u‖) * max C2 0, fun z => ?_⟩
    have hterm : ∀ u : ℤ × ℤ,
        ‖a u * b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1)‖ ≤
          Real.exp (-(c * l1 z)) * ((Real.exp (c * l1 u) * ‖a u‖) * max C2 0) := by
      intro u
      rw [norm_mul, norm_mul, norm_phase, mul_one]
      have hcb : Real.exp (c * l1 (z.1 - u.1, z.2 - u.2)) * ‖b (z.1 - u.1, z.2 - u.2)‖ ≤ max C2 0 := by
        have hcle : c ≤ c2 := by change min c1 c2 / 2 ≤ c2; linarith [min_le_right c1 c2, hc2]
        exact (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hcle (l1_nonneg _)))
          (norm_nonneg _)).trans ((hC2 _).trans (le_max_left _ _))
      have htri : Real.exp (c * l1 z) ≤
          Real.exp (c * l1 u) * Real.exp (c * l1 (z.1 - u.1, z.2 - u.2)) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (l1_le_add z u) hc.le)
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]
      calc Real.exp (c * l1 z) * (‖a u‖ * ‖b (z.1 - u.1, z.2 - u.2)‖)
          ≤ (Real.exp (c * l1 u) * Real.exp (c * l1 (z.1 - u.1, z.2 - u.2))) *
              (‖a u‖ * ‖b (z.1 - u.1, z.2 - u.2)‖) :=
            mul_le_mul_of_nonneg_right htri (by positivity)
        _ = (Real.exp (c * l1 u) * ‖a u‖) *
              (Real.exp (c * l1 (z.1 - u.1, z.2 - u.2)) * ‖b (z.1 - u.1, z.2 - u.2)‖) := by ring
        _ ≤ (Real.exp (c * l1 u) * ‖a u‖) * max C2 0 :=
            mul_le_mul_of_nonneg_left hcb (by positivity)
    have hs_dom : Summable (fun u : ℤ × ℤ =>
        Real.exp (-(c * l1 z)) * ((Real.exp (c * l1 u) * ‖a u‖) * max C2 0)) :=
      (ha'_l1.mul_right (max C2 0)).mul_left _
    have hs_term := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_dom
    have hnorm : ‖twistedMul θ a b z‖ ≤
        Real.exp (-(c * l1 z)) * ((∑' u : ℤ × ℤ, Real.exp (c * l1 u) * ‖a u‖) * max C2 0) :=
      (norm_tsum_le_tsum_norm hs_term).trans
        ((hs_term.tsum_le_tsum hterm hs_dom).trans (by rw [tsum_mul_left, tsum_mul_right]))
    calc Real.exp (c * l1 z) * ‖twistedMul θ a b z‖
        ≤ Real.exp (c * l1 z) * (Real.exp (-(c * l1 z)) *
            ((∑' u : ℤ × ℤ, Real.exp (c * l1 u) * ‖a u‖) * max C2 0)) :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ = (∑' u : ℤ × ℤ, Real.exp (c * l1 u) * ‖a u‖) * max C2 0 := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  · rintro a ⟨c, hc, C, hC⟩
    refine ⟨c, hc, C, fun z => ?_⟩
    rw [norm_twistedStar]
    simpa [l1] using hC (-z.1, -z.2)

private lemma smooth_closed (θ : ℝ) : IsClosedDenseStarSubalg θ A_smooth := by
  refine ⟨fun a ha => smooth_isL1 ha,
    hol_subset_smooth (alg_subset_hol zero_mem_alg),
    hol_subset_smooth (alg_subset_hol unitElem_mem_alg), ?_, ?_, ?_, ?_,
    fun a ha => smooth_of_bound_l1 ha (delta_norm_le a Prod.fst (fun z => Nat.le_add_right _ _)),
    fun a ha => smooth_of_bound_l1 ha (delta_norm_le a Prod.snd (fun z => Nat.le_add_left _ _)),
    dense_mono (alg_subset_hol.trans hol_subset_smooth) alg_dense⟩
  · intro a ha b hb k
    obtain ⟨C1, hC1⟩ := ha k
    obtain ⟨C2, hC2⟩ := hb k
    refine ⟨C1 + C2, fun z => ?_⟩
    have hw : 0 ≤ wt z ^ k := by have := wt_pos z; positivity
    calc wt z ^ k * ‖(a + b) z‖
        ≤ wt z ^ k * (‖a z‖ + ‖b z‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
      _ = wt z ^ k * ‖a z‖ + wt z ^ k * ‖b z‖ := mul_add _ _ _
      _ ≤ C1 + C2 := add_le_add (hC1 z) (hC2 z)
  · intro d a ha k
    obtain ⟨C, hC⟩ := ha k
    refine ⟨‖d‖ * max C 0, fun z => ?_⟩
    change wt z ^ k * ‖d * a z‖ ≤ _
    rw [norm_mul]
    calc wt z ^ k * (‖d‖ * ‖a z‖) = ‖d‖ * (wt z ^ k * ‖a z‖) := by ring
      _ ≤ ‖d‖ * max C 0 := mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left _ _)) (norm_nonneg _)
  · intro a ha b hb k
    obtain ⟨Cb, hCb⟩ := hb k
    have hsa := smooth_wt_pow_summable ha k
    refine ⟨2 ^ k * (∑' u : ℤ × ℤ, wt u ^ k * ‖a u‖) * max Cb 0, fun z => ?_⟩
    have hwz : 0 < wt z ^ k := by have := wt_pos z; positivity
    have hterm : ∀ u : ℤ × ℤ,
        ‖a u * b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1)‖ ≤
          (wt z ^ k)⁻¹ * (2 ^ k * (wt u ^ k * ‖a u‖) * max Cb 0) := by
      intro u
      rw [norm_mul, norm_mul, norm_phase, mul_one]
      have hp : wt z ^ k ≤ 2 ^ k * wt u ^ k * wt (z.1 - u.1, z.2 - u.2) ^ k := by
        calc wt z ^ k ≤ (2 * wt u * wt (z.1 - u.1, z.2 - u.2)) ^ k :=
              pow_le_pow_left₀ (wt_pos z).le (wt_le_peetre z u) k
          _ = 2 ^ k * wt u ^ k * wt (z.1 - u.1, z.2 - u.2) ^ k := by rw [mul_pow, mul_pow]
      have hcb : wt (z.1 - u.1, z.2 - u.2) ^ k * ‖b (z.1 - u.1, z.2 - u.2)‖ ≤ max Cb 0 :=
        (hCb _).trans (le_max_left _ _)
      rw [inv_mul_eq_div, le_div_iff₀' hwz]
      calc wt z ^ k * (‖a u‖ * ‖b (z.1 - u.1, z.2 - u.2)‖)
          ≤ (2 ^ k * wt u ^ k * wt (z.1 - u.1, z.2 - u.2) ^ k) *
              (‖a u‖ * ‖b (z.1 - u.1, z.2 - u.2)‖) :=
            mul_le_mul_of_nonneg_right hp (by positivity)
        _ = 2 ^ k * (wt u ^ k * ‖a u‖) *
              (wt (z.1 - u.1, z.2 - u.2) ^ k * ‖b (z.1 - u.1, z.2 - u.2)‖) := by ring
        _ ≤ 2 ^ k * (wt u ^ k * ‖a u‖) * max Cb 0 :=
            mul_le_mul_of_nonneg_left hcb (by have := wt_pos u; positivity)
    have hs_dom : Summable (fun u : ℤ × ℤ =>
        (wt z ^ k)⁻¹ * (2 ^ k * (wt u ^ k * ‖a u‖) * max Cb 0)) :=
      ((hsa.mul_left (2 ^ k)).mul_right (max Cb 0)).mul_left _
    have hs_term := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hs_dom
    have hnorm : ‖twistedMul θ a b z‖ ≤
        (wt z ^ k)⁻¹ * (2 ^ k * (∑' u : ℤ × ℤ, wt u ^ k * ‖a u‖) * max Cb 0) :=
      (norm_tsum_le_tsum_norm hs_term).trans
        ((hs_term.tsum_le_tsum hterm hs_dom).trans (by rw [tsum_mul_left, tsum_mul_right, tsum_mul_left]))
    calc wt z ^ k * ‖twistedMul θ a b z‖
        ≤ wt z ^ k * ((wt z ^ k)⁻¹ * (2 ^ k * (∑' u : ℤ × ℤ, wt u ^ k * ‖a u‖) * max Cb 0)) :=
          mul_le_mul_of_nonneg_left hnorm hwz.le
      _ = 2 ^ k * (∑' u : ℤ × ℤ, wt u ^ k * ‖a u‖) * max Cb 0 := by
          rw [← mul_assoc, mul_inv_cancel₀ hwz.ne', one_mul]
  · intro a ha k
    obtain ⟨C, hC⟩ := ha k
    refine ⟨C, fun z => ?_⟩
    rw [norm_twistedStar]
    have h1 : (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) =
        (1 + ((-z.1 : ℤ) : ℝ) ^ 2 + ((-z.2 : ℤ) : ℝ) ^ 2) := by push_cast; ring
    rw [h1]; exact hC (-z.1, -z.2)

private lemma twistedMul_summable {θ : ℝ} {a b : ℤ × ℤ → ℂ}
    (ha : a ∈ A_smooth) (hb : b ∈ A_smooth) (z : ℤ × ℤ) :
    Summable (fun u : ℤ × ℤ => a u * b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1)) := by
  obtain ⟨Cb, hCb⟩ := hb 0
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_)
    ((smooth_isL1 ha).mul_right (max Cb 0)))
  rw [norm_mul, norm_mul, norm_phase, mul_one]
  have hb' : ‖b (z.1 - u.1, z.2 - u.2)‖ ≤ max Cb 0 := by
    have h0 := hCb (z.1 - u.1, z.2 - u.2)
    rw [pow_zero, one_mul] at h0
    exact h0.trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_left hb' (norm_nonneg _)

private lemma leibniz_smooth (θ : ℝ) {a b : ℤ × ℤ → ℂ} (ha : a ∈ A_smooth) (hb : b ∈ A_smooth) :
    delta1 (twistedMul θ a b) = twistedMul θ (delta1 a) b + twistedMul θ a (delta1 b) ∧
    delta2 (twistedMul θ a b) = twistedMul θ (delta2 a) b + twistedMul θ a (delta2 b) := by
  have hcl := smooth_closed θ
  have hda1 : delta1 a ∈ A_smooth := hcl.2.2.2.2.2.2.2.1 a ha
  have hdb1 : delta1 b ∈ A_smooth := hcl.2.2.2.2.2.2.2.1 b hb
  have hda2 : delta2 a ∈ A_smooth := hcl.2.2.2.2.2.2.2.2.1 a ha
  have hdb2 : delta2 b ∈ A_smooth := hcl.2.2.2.2.2.2.2.2.1 b hb
  constructor <;> funext z
  · change (2 * Real.pi * I * (z.1 : ℂ)) * (∑' u : ℤ × ℤ,
        a u * b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1)) =
      (∑' u : ℤ × ℤ, delta1 a u * b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1)) +
      (∑' u : ℤ × ℤ, a u * delta1 b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1))
    rw [← tsum_mul_left, ← (twistedMul_summable hda1 hb z).tsum_add (twistedMul_summable ha hdb1 z)]
    exact tsum_congr fun u => by simp only [delta1, Int.cast_sub]; ring
  · change (2 * Real.pi * I * (z.2 : ℂ)) * (∑' u : ℤ × ℤ,
        a u * b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1)) =
      (∑' u : ℤ × ℤ, delta2 a u * b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1)) +
      (∑' u : ℤ × ℤ, a u * delta2 b (z.1 - u.1, z.2 - u.2) * phase θ u.2 (z.1 - u.1))
    rw [← tsum_mul_left, ← (twistedMul_summable hda2 hb z).tsum_add (twistedMul_summable ha hdb2 z)]
    exact tsum_congr fun u => by simp only [delta2, Int.cast_sub]; ring

private lemma star_deriv_smooth (θ : ℝ) (a : ℤ × ℤ → ℂ) :
    delta1 (twistedStar θ a) = twistedStar θ (delta1 a) ∧
    delta2 (twistedStar θ a) = twistedStar θ (delta2 a) := by
  constructor <;> funext z <;> simp [delta1, delta2, twistedStar] <;> ring

private lemma alg_ssubset_hol : A_alg ⊂ A_hol := by
  refine ⟨alg_subset_hol, fun h => ?_⟩
  let f : ℤ × ℤ → ℂ := fun z => (Real.exp (-l1 z) : ℂ)
  have hf_hol : f ∈ A_hol := ⟨1, one_pos, 1, fun z => by
    change Real.exp (1 * l1 z) * ‖(Real.exp (-l1 z) : ℂ)‖ ≤ 1
    rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero]⟩
  have hf_alg : Set.Finite (Function.support f) := h hf_hol
  have huniv : Function.support f = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true, f, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.exp_pos _).ne'
  rw [huniv] at hf_alg
  exact Set.infinite_univ hf_alg

private lemma hol_ssubset_smooth : A_hol ⊂ A_smooth := by
  refine ⟨hol_subset_smooth, fun h => ?_⟩
  let g : ℤ × ℤ → ℂ := fun z =>
    if z.2 = 0 ∧ 0 ≤ z.1 ∧ (Nat.sqrt z.1.natAbs) ^ 2 = z.1.natAbs
    then (Real.exp (-(Nat.sqrt z.1.natAbs : ℝ)) : ℂ) else 0
  have hg_smooth : g ∈ A_smooth := by
    intro k
    refine ⟨((4 * k).factorial : ℝ) * Real.exp 1, fun z => ?_⟩
    by_cases hz : z.2 = 0 ∧ 0 ≤ z.1 ∧ (Nat.sqrt z.1.natAbs) ^ 2 = z.1.natAbs
    · rcases hz with ⟨hz2, hz1, hsq⟩
      set n : ℕ := Nat.sqrt z.1.natAbs
      have hnorm : ‖g z‖ = Real.exp (-(n : ℝ)) := by
        have hgz : g z = (Real.exp (-(n : ℝ)) : ℂ) := by
          dsimp only [g]; rw [if_pos ⟨hz2, hz1, hsq⟩]
        rw [hgz, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [hnorm]
      have hz1_eq : (z.1 : ℝ) = (n : ℝ) ^ 2 := by
        have h1 : z.1 = (z.1.natAbs : ℤ) := (Int.natAbs_of_nonneg hz1).symm
        rw [h1, ← hsq]; push_cast; rfl
      have hw : (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ≤ (1 + (n : ℝ)) ^ 4 := by
        rw [hz1_eq, hz2]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
      have hpow : (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k ≤ (1 + (n : ℝ)) ^ (4 * k) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hw k
      have hexp := pow_le_const_mul_exp one_pos (4 * k) (n : ℝ) (Nat.cast_nonneg n)
      simp only [one_pow, div_one, one_mul] at hexp
      calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * Real.exp (-(n : ℝ))
          ≤ (1 + (n : ℝ)) ^ (4 * k) * Real.exp (-(n : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ ≤ (((4 * k).factorial : ℝ) * Real.exp 1 * Real.exp (n : ℝ)) * Real.exp (-(n : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = ((4 * k).factorial : ℝ) * Real.exp 1 := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · have h0 : g z = 0 := if_neg hz
      rw [h0, norm_zero, mul_zero]; positivity
  obtain ⟨c, hc, C, hC⟩ := h hg_smooth
  let n : ℕ := max (Nat.ceil (2 / c)) (Nat.ceil C + 1)
  have hn1 : 2 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  have hn2 : C + 1 ≤ (n : ℝ) := by
    have := Nat.le_ceil C
    have hle' : (Nat.ceil C : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_max_right (Nat.ceil (2 / c)) (Nat.ceil C + 1)
    linarith
  let z0 : ℤ × ℤ := (((n ^ 2 : ℕ) : ℤ), (0 : ℤ))
  have hsq : Nat.sqrt z0.1.natAbs = n := by
    change Nat.sqrt (((n ^ 2 : ℕ) : ℤ).natAbs) = n
    rw [Int.natAbs_natCast, sq, Nat.sqrt_eq]
  have hgn : ‖g z0‖ = Real.exp (-(n : ℝ)) := by
    have hcond : z0.2 = 0 ∧ 0 ≤ z0.1 ∧ (Nat.sqrt z0.1.natAbs) ^ 2 = z0.1.natAbs :=
      ⟨rfl, Nat.cast_nonneg _, by rw [hsq]; exact (Int.natAbs_natCast (n ^ 2)).symm⟩
    have hg0 : g z0 = (Real.exp (-(n : ℝ)) : ℂ) := by
      dsimp only [g]; rw [if_pos hcond, hsq]
    rw [hg0, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hCn := hC z0
  rw [hgn] at hCn
  have hl1 : ((z0.1.natAbs + z0.2.natAbs : ℕ) : ℝ) = (n : ℝ) ^ 2 := by simp [z0]
  rw [hl1, ← Real.exp_add] at hCn
  have hcn : 2 ≤ c * (n : ℝ) := by rwa [div_le_iff₀ hc, mul_comm] at hn1
  have hexp_arg : (n : ℝ) ≤ c * (n : ℝ) ^ 2 + -(n : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hbig : (n : ℝ) + 1 ≤ Real.exp (c * (n : ℝ) ^ 2 + -(n : ℝ)) :=
    (Real.add_one_le_exp (n : ℝ)).trans (Real.exp_le_exp.2 hexp_arg)
  linarith

end MO383216

theorem OMA.solution : type_of% @OMA.S_mo_383216.main := by
  intro θ
  refine ⟨MO383216.smooth_closed θ, MO383216.hol_closed θ, MO383216.alg_closed θ,
    fun a ha b hb => MO383216.leibniz_smooth θ ha hb,
    fun a _ => MO383216.star_deriv_smooth θ a,
    MO383216.alg_ssubset_hol, MO383216.hol_ssubset_smooth, ?_⟩
  intro B _ _ Φ hΦ S hS a ha ε hε
  obtain ⟨s, hs, hsl1, hlt⟩ := hS a ha ε hε
  exact ⟨s, hs, (hΦ a s ha hsl1).trans_lt hlt⟩
