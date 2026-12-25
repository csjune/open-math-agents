import OMAStatements.S_oeis_a347278

-- Reduction oeis-a347278.R1 of A347278: First member p(m) of the m-th twin prime pair such that d(m) > 0 and d(m-1) < 0, with d(k) = k/Integral_{x=2..p(k)} 1/log(x)^2 dx 
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a347278_R1

/-- Upper Hardy-Littlewood oscillation for the twin prime counting function:
`pi_2(n) > C * Li_2(n)` for arbitrarily large `n`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    OMA.S_oeis_a347278.hlConstant * OMA.S_oeis_a347278.li2 (n : ℝ) <
      (((Finset.range (n + 1)).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime).card : ℝ)

/-- Lower Hardy-Littlewood oscillation with margin 1 for the twin prime counting function:
`pi_2(n) + 1 < C * Li_2(n)` for arbitrarily large `n`. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ((((Finset.range (n + 1)).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime).card : ℝ) + 1) <
      OMA.S_oeis_a347278.hlConstant * OMA.S_oeis_a347278.li2 (n : ℝ)

/-- Eventual non-exactness: `C * Li_2(p_{k+1})` does not hit the exact integer `k + 1`
for sufficiently large `k`. -/
def H3 : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    ((k + 1 : ℕ) : ℝ) ≠
      OMA.S_oeis_a347278.hlConstant *
        OMA.S_oeis_a347278.li2 (OMA.S_oeis_a347278.lesserTwin k : ℝ)

section

open OMA.S_oeis_a347278

private lemma factor_bounds (p : {p : ℕ // p.Prime ∧ 2 < p}) :
    (3 : ℝ) / 4 ≤ 1 - 1 / ((p.val : ℝ) - 1) ^ 2 ∧
      1 - 1 / ((p.val : ℝ) - 1) ^ 2 < 1 := by
  have hp3 : (3 : ℝ) ≤ (p.val : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt p.property.2)
  have hsub : (2 : ℝ) ≤ (p.val : ℝ) - 1 := by linarith
  have hsq : (4 : ℝ) ≤ ((p.val : ℝ) - 1) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < 1 / ((p.val : ℝ) - 1) ^ 2 := by positivity
  have hle : 1 / ((p.val : ℝ) - 1) ^ 2 ≤ (1 : ℝ) / 4 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    exact hsq
  constructor <;> linarith

private lemma summable_log_hlFactor :
    Summable fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
  have hnat : Summable fun n : ℕ => (2 : ℝ) * (((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))).mul_left 2
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime ∧ 2 < p} => p.val - 1) := by
    intro p q hpq
    dsimp only at hpq
    ext
    have hp : 1 ≤ p.val := le_trans (by norm_num) (Nat.succ_le_of_lt p.property.2)
    have hq : 1 ≤ q.val := le_trans (by norm_num) (Nat.succ_le_of_lt q.property.2)
    omega
  have hdom : Summable fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (2 : ℝ) * ((((p.val - 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    hnat.comp_injective hinj
  refine Summable.of_norm_bounded hdom fun p => ?_
  have hb := factor_bounds p
  have hfpos : (0 : ℝ) < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by linarith
  have hlog_le : Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) ≤ 0 :=
    Real.log_nonpos hfpos.le hb.2.le
  rw [Real.norm_eq_abs, abs_of_nonpos hlog_le]
  have hneg : -Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2) =
      Real.log ((1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹) := by
    rw [Real.log_inv]
  rw [hneg]
  have hstep1 : Real.log ((1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹) ≤
      (1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hfpos)
  have hcast : ((p.val - 1 : ℕ) : ℝ) = (p.val : ℝ) - 1 := by
    have hp1 : 1 ≤ p.val := le_trans (by norm_num) (Nat.succ_le_of_lt p.property.2)
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hcast]
  have hu : (0 : ℝ) < (((p.val : ℝ) - 1) ^ 2)⁻¹ := by
    have hp3 : (3 : ℝ) ≤ (p.val : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt p.property.2)
    have : (2 : ℝ) ≤ (p.val : ℝ) - 1 := by linarith
    positivity
  have hstep2 : (1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹ - 1 ≤
      2 * (((p.val : ℝ) - 1) ^ 2)⁻¹ := by
    have h1 : (1 - 1 / ((p.val : ℝ) - 1) ^ 2)⁻¹ - 1 =
        (((p.val : ℝ) - 1) ^ 2)⁻¹ / (1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
      field_simp [hfpos.ne']
      ring
    rw [h1, div_le_iff₀ hfpos]
    nlinarith [hb.1, hu]
  linarith

private lemma hlConstant_pos : 0 < hlConstant := by
  unfold hlConstant
  have hsum := summable_log_hlFactor
  have htend : Filter.Tendsto
      (fun s : Finset {p : ℕ // p.Prime ∧ 2 < p} =>
        ∏ p ∈ s, (1 - 1 / ((p.val : ℝ) - 1) ^ 2))
      Filter.atTop
      (nhds (Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
        Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)))) := by
    have h1 : Filter.Tendsto
        (fun s : Finset {p : ℕ // p.Prime ∧ 2 < p} =>
          Real.exp (∑ p ∈ s, Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)))
        Filter.atTop
        (nhds (Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
          Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2)))) :=
      (Real.continuous_exp.continuousAt.tendsto).comp hsum.hasSum
    refine h1.congr fun s => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hfpos : (0 : ℝ) < 1 - 1 / ((p.val : ℝ) - 1) ^ 2 := by
      linarith [(factor_bounds p).1]
    exact Real.exp_log hfpos
  have hprod : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      1 - 1 / ((p.val : ℝ) - 1) ^ 2)
      (Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
        Real.log (1 - 1 / ((p.val : ℝ) - 1) ^ 2))) := htend
  rw [hprod.tprod_eq]
  exact mul_pos (by norm_num) (Real.exp_pos _)

private lemma li2_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  exact (continuousOn_const).div
    ((Real.continuousOn_log.mono fun x hx =>
      Set.mem_compl_singleton_iff.mpr (by linarith [hx.1])).pow 2)
    (fun x hx => pow_ne_zero 2 (Real.log_pos (by linarith [hx.1])).ne')

private lemma li2_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : li2 a ≤ li2 b := by
  unfold li2
  have h1 := li2_integrable (le_refl 2) ha
  have h2 := li2_integrable ha hab
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnn : 0 ≤ ∫ t in a..b, 1 / Real.log t ^ 2 :=
    intervalIntegral.integral_nonneg hab fun t _ => by positivity
  linarith

private lemma li2_lower_bound {x : ℝ} (hx : 2 ≤ x) :
    (x - 2) / Real.log x ^ 2 ≤ li2 x := by
  unfold li2
  have hx1 : (1 : ℝ) < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hmono : (∫ _ in (2 : ℝ)..x, 1 / Real.log x ^ 2) ≤
      ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 := by
    refine intervalIntegral.integral_mono_on hx intervalIntegrable_const
      (li2_integrable le_rfl hx) fun t ht => ?_
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hle : Real.log t ≤ Real.log x := Real.log_le_log ht0 ht.2
    have hsq : Real.log t ^ 2 ≤ Real.log x ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (sq_pos_of_pos hlogt) hsq
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [show (x - 2) * (1 / Real.log x ^ 2) = (x - 2) / Real.log x ^ 2 by ring]

private lemma li2_pos {x : ℝ} (hx : 2 < x) : 0 < li2 x := by
  have h := li2_lower_bound hx.le
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hpos : 0 < (x - 2) / Real.log x ^ 2 := div_pos (by linarith) (sq_pos_of_pos hlogx)
  linarith

private lemma li2_sqrt_bound {x : ℝ} (hx : 16 ≤ x) :
    Real.sqrt x / 32 ≤ li2 x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  set s := Real.sqrt (Real.sqrt x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsx_pos
  have hs2 : s ^ 2 = Real.sqrt x := Real.sq_sqrt hsx_pos.le
  have hs4 : s ^ 4 = x := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = Real.sqrt x ^ 2 := by rw [hs2]
      _ = x := Real.sq_sqrt hx0
  have hlogx : Real.log x = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]
    norm_num
  have hlogs : Real.log s ≤ s := by
    have := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogx_le : Real.log x ≤ 4 * s := by linarith
  have hlogsq : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
    calc Real.log x ^ 2 ≤ (4 * s) ^ 2 := by nlinarith
      _ = 16 * s ^ 2 := by ring
      _ = 16 * Real.sqrt x := by rw [hs2]
  have h1 : Real.sqrt x / 32 ≤ (x - 2) / Real.log x ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hlogx_pos)]
    have hmul : Real.sqrt x * Real.log x ^ 2 ≤ Real.sqrt x * (16 * Real.sqrt x) :=
      mul_le_mul_of_nonneg_left hlogsq hsx_pos.le
    have hsqx : Real.sqrt x * (16 * Real.sqrt x) = 16 * x := by
      have : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
      linarith
    linarith
  exact le_trans h1 (li2_lower_bound (by linarith))

private lemma exists_large_hl_li2 (B : ℝ) :
    ∃ N : ℕ, 2 ≤ N ∧ B < hlConstant * li2 (N : ℝ) := by
  have hc := hlConstant_pos
  set M := max (0 : ℝ) (32 * (B / hlConstant) + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (16 : ℝ) (M ^ 2))
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) hN.le
  have hNM2 : M ^ 2 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hM0 : 0 ≤ M := le_max_left _ _
  have hMlt : M < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hM0]
    exact Real.sqrt_lt_sqrt (sq_nonneg M) hNM2
  have h1 : 32 * (B / hlConstant) < Real.sqrt (N : ℝ) := by
    have : 32 * (B / hlConstant) + 1 ≤ M := le_max_right _ _
    linarith
  have h2 : B / hlConstant < Real.sqrt (N : ℝ) / 32 := by linarith
  have h3 : B / hlConstant < li2 (N : ℝ) := lt_of_lt_of_le h2 (li2_sqrt_bound hN16)
  have h4 : B < hlConstant * li2 (N : ℝ) := by
    rwa [div_lt_iff₀' hc] at h3
  refine ⟨N, ?_, h4⟩
  have : (2 : ℝ) ≤ (N : ℝ) := by linarith
  exact_mod_cast this

private lemma infinite_twins_of_H1 (h1 : H1) :
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S := hfin.toFinset
  obtain ⟨N, hN2, hNB⟩ := exists_large_hl_li2 (S.card : ℝ)
  obtain ⟨n, hNn, hn⟩ := h1 N
  have hle_li2 : li2 (N : ℝ) ≤ li2 (n : ℝ) :=
    li2_mono (by exact_mod_cast hN2) (by exact_mod_cast hNn)
  have hsub : ((Finset.range (n + 1)).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime) ⊆ S := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hfin.mem_toFinset.mpr hp.2
  have hcard : (((Finset.range (n + 1)).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime).card : ℝ) ≤
      (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hc := hlConstant_pos
  have hmul : hlConstant * li2 (N : ℝ) ≤ hlConstant * li2 (n : ℝ) :=
    mul_le_mul_of_nonneg_left hle_li2 hc.le
  linarith

private lemma three_le_lesserTwin (hinf : Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime})
    (k : ℕ) : 3 ≤ lesserTwin k := by
  have hm : (lesserTwin k).Prime ∧ (lesserTwin k + 2).Prime :=
    Nat.nth_mem_of_infinite hinf k
  by_contra hlt
  have h2 : lesserTwin k = 2 := by
    have := hm.1.two_le
    omega
  have h4 : (4 : ℕ).Prime := by
    simpa [h2] using hm.2
  exact absurd h4 (by decide)

private lemma count_lt_lesserTwin (hinf : Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime})
    (n : ℕ) :
    n < lesserTwin (((Finset.range (n + 1)).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime).card) := by
  set P : ℕ → Prop := fun p => p.Prime ∧ (p + 2).Prime
  set m := ((Finset.range (n + 1)).filter P).card
  have hm : m = Nat.count P (n + 1) := by
    rw [Nat.count_eq_card_filter_range]
  by_contra hle
  push Not at hle
  have hsucc : lesserTwin m + 1 ≤ n + 1 := Nat.succ_le_succ hle
  have hpm : P (lesserTwin m) := Nat.nth_mem_of_infinite hinf m
  have hcm : Nat.count P (lesserTwin m) = m := Nat.count_nth_of_infinite hinf m
  have h1 : m + 1 = Nat.count P (lesserTwin m + 1) := by
    rw [Nat.count_succ, if_pos hpm, hcm]
  have h2 : Nat.count P (lesserTwin m + 1) ≤ Nat.count P (n + 1) :=
    Nat.count_monotone P hsucc
  omega

private lemma lesserTwin_pred_le (hinf : Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime})
    {n : ℕ}
    (hmpos : 1 ≤ ((Finset.range (n + 1)).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime).card) :
    lesserTwin (((Finset.range (n + 1)).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime).card - 1) ≤
      n := by
  set P : ℕ → Prop := fun p => p.Prime ∧ (p + 2).Prime
  set m := ((Finset.range (n + 1)).filter P).card
  have hm : m = Nat.count P (n + 1) := by
    rw [Nat.count_eq_card_filter_range]
  by_contra hlt
  push Not at hlt
  have hle : n + 1 ≤ lesserTwin (m - 1) := hlt
  have h1 : Nat.count P (n + 1) ≤ Nat.count P (lesserTwin (m - 1)) :=
    Nat.count_monotone P hle
  have h2 : Nat.count P (lesserTwin (m - 1)) = m - 1 := Nat.count_nth_of_infinite hinf (m - 1)
  omega

private lemma exists_dev_pos (h1 : H1)
    (hinf : Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime}) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ 0 < dev k := by
  obtain ⟨N, hN2, hNB⟩ := exists_large_hl_li2 ((K + 1 : ℕ) : ℝ)
  obtain ⟨n, hNn, hn⟩ := h1 N
  set m := ((Finset.range (n + 1)).filter fun p : ℕ => p.Prime ∧ (p + 2).Prime).card
  have hle_li2 : li2 (N : ℝ) ≤ li2 (n : ℝ) :=
    li2_mono (by exact_mod_cast hN2) (by exact_mod_cast hNn)
  have hc := hlConstant_pos
  have hKlt : ((K + 1 : ℕ) : ℝ) < (m : ℝ) := by
    have : hlConstant * li2 (N : ℝ) ≤ hlConstant * li2 (n : ℝ) :=
      mul_le_mul_of_nonneg_left hle_li2 hc.le
    linarith
  have hKm : K + 1 < m := by exact_mod_cast hKlt
  have hmpos : 1 ≤ m := by omega
  refine ⟨m - 1, by omega, ?_⟩
  have hle_n : lesserTwin (m - 1) ≤ n := lesserTwin_pred_le hinf hmpos
  have h3 : 3 ≤ lesserTwin (m - 1) := three_le_lesserTwin hinf (m - 1)
  have hli_pos : 0 < li2 (lesserTwin (m - 1) : ℝ) := li2_pos (by exact_mod_cast (by omega : 2 < lesserTwin (m - 1)))
  have hli_le : li2 (lesserTwin (m - 1) : ℝ) ≤ li2 (n : ℝ) :=
    li2_mono (by exact_mod_cast (by omega : 2 ≤ lesserTwin (m - 1))) (by exact_mod_cast hle_n)
  have hmul : hlConstant * li2 (lesserTwin (m - 1) : ℝ) < (((m - 1 + 1 : ℕ) : ℝ)) := by
    have h1' : hlConstant * li2 (lesserTwin (m - 1) : ℝ) ≤ hlConstant * li2 (n : ℝ) :=
      mul_le_mul_of_nonneg_left hli_le hc.le
    have hmeq : m - 1 + 1 = m := by omega
    rw [hmeq]
    linarith
  unfold dev
  have hdiv : hlConstant < ((m - 1 + 1 : ℕ) : ℝ) / li2 (lesserTwin (m - 1) : ℝ) :=
    (lt_div_iff₀ hli_pos).mpr hmul
  linarith

private lemma exists_dev_neg (h2 : H2)
    (hinf : Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime}) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ dev k < 0 := by
  set N := max 2 (lesserTwin K)
  obtain ⟨n, hNn, hn⟩ := h2 N
  set P : ℕ → Prop := fun p => p.Prime ∧ (p + 2).Prime
  set m := ((Finset.range (n + 1)).filter P).card
  have hKm : K ≤ m := by
    have hle : lesserTwin K + 1 ≤ n + 1 := by
      have : lesserTwin K ≤ N := le_max_right _ _
      omega
    have hm : m = Nat.count P (n + 1) := by rw [Nat.count_eq_card_filter_range]
    have hpm : P (lesserTwin K) := Nat.nth_mem_of_infinite hinf K
    have hc1 : Nat.count P (lesserTwin K + 1) = K + 1 := by
      rw [Nat.count_succ, if_pos hpm]
      exact congrArg (· + 1) (Nat.count_nth_of_infinite hinf K)
    have hc2 : Nat.count P (lesserTwin K + 1) ≤ Nat.count P (n + 1) :=
      Nat.count_monotone P hle
    omega
  refine ⟨m, hKm, ?_⟩
  have hlt_m : n < lesserTwin m := count_lt_lesserTwin hinf n
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hNn
  have h3 : 3 ≤ lesserTwin m := three_le_lesserTwin hinf m
  have hli_pos : 0 < li2 (lesserTwin m : ℝ) :=
    li2_pos (by exact_mod_cast (by omega : 2 < lesserTwin m))
  have hli_le : li2 (n : ℝ) ≤ li2 (lesserTwin m : ℝ) :=
    li2_mono (by exact_mod_cast hn2) (by exact_mod_cast hlt_m.le)
  have hc := hlConstant_pos
  have hmul : ((m + 1 : ℕ) : ℝ) < hlConstant * li2 (lesserTwin m : ℝ) := by
    have h1' : hlConstant * li2 (n : ℝ) ≤ hlConstant * li2 (lesserTwin m : ℝ) :=
      mul_le_mul_of_nonneg_left hli_le hc.le
    push_cast
    linarith
  unfold dev
  have hdiv : ((m + 1 : ℕ) : ℝ) / li2 (lesserTwin m : ℝ) < hlConstant :=
    (div_lt_iff₀ hli_pos).mpr hmul
  linarith

private lemma dev_ne_zero_of_H3 (h3 : H3)
    (hinf : Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime}) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → dev k ≠ 0 := by
  obtain ⟨N, hN⟩ := h3
  refine ⟨N, fun k hk hzero => ?_⟩
  have h3k : 3 ≤ lesserTwin k := three_le_lesserTwin hinf k
  have hli_pos : 0 < li2 (lesserTwin k : ℝ) :=
    li2_pos (by exact_mod_cast (by omega : 2 < lesserTwin k))
  unfold dev at hzero
  have hdiv : ((k + 1 : ℕ) : ℝ) / li2 (lesserTwin k : ℝ) = hlConstant := by linarith
  have heq : ((k + 1 : ℕ) : ℝ) = hlConstant * li2 (lesserTwin k : ℝ) :=
    (div_eq_iff hli_pos.ne').mp hdiv
  exact hN k hk heq

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a347278.main := by
  intro h1 h2 h3
  have hinf := infinite_twins_of_H1 h1
  obtain ⟨N0, hN0⟩ := dev_ne_zero_of_H3 h3 hinf
  refine Set.infinite_of_forall_exists_gt fun M => ?_
  obtain ⟨a, ha_ge, ha_neg⟩ := exists_dev_neg h2 hinf (max (M + 1) N0)
  obtain ⟨b, hb_ge, hb_pos⟩ := exists_dev_pos h1 hinf (a + 1)
  classical
  have hex : ∃ j : ℕ, 0 < dev (a + j + 1) := by
    refine ⟨b - a - 1, ?_⟩
    have : a + (b - a - 1) + 1 = b := by omega
    rw [this]
    exact hb_pos
  set j := Nat.find hex
  have hj_pos : 0 < dev (a + j + 1) := Nat.find_spec hex
  have hk_neg : dev (a + j) < 0 := by
    cases hj : j with
    | zero => simpa using ha_neg
    | succ j' =>
      have hnot : ¬ (0 < dev (a + j' + 1)) := Nat.find_min hex (by omega)
      have hne : dev (a + j' + 1) ≠ 0 := hN0 (a + j' + 1) (by
        have : N0 ≤ a := le_trans (le_max_right _ _) ha_ge
        omega)
      have hlt : dev (a + j' + 1) < 0 := lt_of_le_of_ne (not_lt.mp hnot) hne
      simpa [Nat.add_assoc] using hlt
  refine ⟨a + j, ⟨hk_neg, hj_pos⟩, ?_⟩
  have : M + 1 ≤ a := le_trans (le_max_left _ _) ha_ge
  omega

end

end OMA.R_oeis_a347278_R1
