import OMAStatements.S_mo_225299

/-!
# Large deviations and almost-sure convergence for minimum-weight rooted subtrees

Standalone proof of `OMA.S_mo_225299.main` covering both `d = 1` (Cramer LDP for sums of
i.i.d. Exp(1) weights) and `d ≥ 2` (subadditive lower-tail rate, geometric-mean MGF bootstrap
for the linear upper-tail rate `y - c`, depth-`⌊δ n⌋` search for strict positivity below `c`,
and root-cutset lower bound above `c`).
-/

namespace Mo225299

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

open OMA.S_mo_225299

/-! ## Hoisted definitions -/

/-- Shift a sequence by 2 for Fekete subadditivity with additive overhead `C`. -/
def subaddShift (f : ℕ → ℝ) (C : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => C
  | n + 2 => f n + 2 * C

/-- Unimodal `EReal`-valued rate function built from a real function on `(0, ∞)`. -/
noncomputable def unimodalRate (g : ℝ → ℝ) (x : ℝ) : EReal :=
  if x ≤ 0 then ⊤ else (g x : EReal)

/-- Rate function on `(0, ∞)` for `d = 1`: `x - 1 - log x`. -/
noncomputable def rateRealD1 (x : ℝ) : ℝ :=
  x - 1 - Real.log x

/-- Edges of a fixed positive length `l` in the `d`-ary tree. -/
def edgesOfLen (d : ℕ) : (l : ℕ) → 0 < l → Finset (Edge d)
  | l, hl =>
    Finset.univ.image fun f : Fin l → Fin d =>
      ⟨List.ofFn f, by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_ofFn, List.length_nil] at hlen
        omega⟩

/-- All edges of length at most `n` in the `d`-ary tree. -/
def edgesUpTo (d n : ℕ) : Finset (Edge d) :=
  (Finset.Icc 1 n).attach.biUnion fun l =>
    edgesOfLen d l.1 (Finset.mem_Icc.mp l.2).1

/-- All rooted `n`-edge subtrees of the `d`-ary tree. -/
noncomputable def rootedTrees (d n : ℕ) : Finset (Finset (Edge d)) := by
  classical
  exact ((edgesUpTo d n).powersetCard n).filter Rooted

/-- Prepend a word `w` to an edge `e`. -/
def shiftEdge {d : ℕ} (w : List (Fin d)) (e : Edge d) : Edge d :=
  ⟨w ++ e.val, by simp [e.2]⟩

/-- Shifted weight family rooted at vertex `w`. -/
def shiftWeight {d : ℕ} {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (w : List (Fin d)) (e : Edge d) (ω : Ω) : ℝ :=
  weight (shiftEdge w e) ω

/-- Single root edge `[i]`. -/
def rootEdge {d : ℕ} (i : Fin d) : Edge d :=
  ⟨[i], by simp⟩

/-- Edge of length `k + 1` along the all-`i` spine. -/
def spineEdge {d : ℕ} (i : Fin d) (k : ℕ) : Edge d :=
  ⟨List.replicate (k + 1) i, by simp⟩

/-- The `n`-edge spine rooted subtree along direction `i`. -/
def spineTree {d : ℕ} (i : Fin d) (n : ℕ) : Finset (Edge d) :=
  (Finset.range n).image (spineEdge i)

/-- Path of edges from the root to vertex `w`. -/
def pathEdges {d : ℕ} (w : List (Fin d)) : Finset (Edge d) :=
  (Finset.range w.length).attach.image fun k =>
    ⟨w.take (k.1 + 1), by
      have hk : k.1 < w.length := Finset.mem_range.mp k.2
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega⟩

/-- Minimum weight of an `n`-edge rooted subtree (0 when `d = 0` or `n = 0`). -/
noncomputable def minWeight {d : ℕ} {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  if h : (rootedTrees d n).Nonempty then
    (rootedTrees d n).inf' h (fun T => ∑ e ∈ T, weight e ω)
  else 0

/-- Lower-tail probability `P(W_n ≤ n * x)`. -/
noncomputable def lowerProb {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Edge d → Ω → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (μ {ω | minWeight weight n ω ≤ (n : ℝ) * x}).toReal

/-- Upper-tail probability `P(W_n ≥ n * y)`. -/
noncomputable def upperProb {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Edge d → Ω → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (μ {ω | (n : ℝ) * y ≤ minWeight weight n ω}).toReal

/-- Lower-tail exponential rate sequence `-log P(W_n ≤ n * x)`. -/
noncomputable def negLogLowerProb {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Edge d → Ω → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  -Real.log (lowerProb μ weight n x)

/-- Mean minimum weight sequence `E[W_n]`. -/
noncomputable def meanMinWeight {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Edge d → Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, minWeight weight n ω ∂μ

/-- Exponential moment `E[exp(a * W_n)]`. -/
noncomputable def mgfMinWeight {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Edge d → Ω → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, Real.exp (a * minWeight weight n ω) ∂μ

/-- Log exponential moment `log E[exp(a * W_n)]`. -/
noncomputable def logMgfMinWeight {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (weight : Edge d → Ω → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  Real.log (mgfMinWeight μ weight a n)

/-! ## Section 1: Subadditivity, real inequalities, and unimodal LDP engine -/

private lemma subaddShift_subadditive {f : ℕ → ℝ} {C : ℝ}
    (hf0 : f 0 = 0)
    (hstep : ∀ n, f (n + 1) ≤ f n + C)
    (hjoin : ∀ m n, f (m + n + 2) ≤ f m + f n + 2 * C) :
    Subadditive (subaddShift f C) := by
  intro m n
  match m, n with
  | 0, n => simp [subaddShift]
  | m, 0 => simp [subaddShift]
  | 1, 1 =>
    simp only [subaddShift, hf0]
    linarith
  | 1, n + 2 =>
    rw [show 1 + (n + 2) = (n + 1) + 2 by omega]
    simp only [subaddShift]
    linarith [hstep n]
  | m + 2, 1 =>
    rw [show m + 2 + 1 = (m + 1) + 2 by omega]
    simp only [subaddShift]
    linarith [hstep m]
  | m + 2, n + 2 =>
    have heq : m + 2 + (n + 2) = (m + n + 2) + 2 := by omega
    rw [heq]
    change f (m + n + 2) + 2 * C ≤ (f m + 2 * C) + (f n + 2 * C)
    linarith [hjoin m n]

private lemma subaddShift_bddBelow {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C) :
    BddBelow (range fun n : ℕ => subaddShift f C n / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine div_nonneg ?_ (Nat.cast_nonneg n)
  match n with
  | 0 => simp [subaddShift]
  | 1 => simp [subaddShift, hC]
  | k + 2 =>
    simp only [subaddShift]
    linarith [hf k]

private lemma subaddShift_tendsto_div {f : ℕ → ℝ} {C : ℝ}
    (hsub : Subadditive (subaddShift f C))
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ => f n / (n : ℝ)) atTop (𝓝 hsub.lim) := by
  have hbdd := subaddShift_bddBelow hf hC
  have h1 : Tendsto (fun n : ℕ => subaddShift f C (n + 2) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 hsub.lim) :=
    (hsub.tendsto_lim hbdd).comp (tendsto_add_atTop_nat 2)
  have hratio : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 + 2 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn']
  have htail : Tendsto (fun n : ℕ => (2 * C) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb :
      Tendsto (fun n : ℕ =>
        (subaddShift f C (n + 2) / ((n + 2 : ℕ) : ℝ)) * (((n + 2 : ℕ) : ℝ) / (n : ℝ)) -
          (2 * C) / (n : ℝ))
        atTop (𝓝 (hsub.lim * 1 - 0)) :=
    (h1.mul hratio).sub htail
  rw [mul_one, sub_zero] at hcomb
  refine hcomb.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [subaddShift]
  field_simp [hn', hn2]
  ring

private lemma subaddShift_lim_nonneg {f : ℕ → ℝ} {C : ℝ}
    (hsub : Subadditive (subaddShift f C))
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C) :
    0 ≤ hsub.lim := by
  exact ge_of_tendsto (subaddShift_tendsto_div hsub hf hC)
    (Eventually.of_forall fun n => div_nonneg (hf n) (Nat.cast_nonneg n))

private lemma subaddShift_lim_le {f : ℕ → ℝ} {C : ℝ}
    (hsub : Subadditive (subaddShift f C))
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C) (m : ℕ) :
    hsub.lim ≤ (f m + 2 * C) / ((m + 2 : ℕ) : ℝ) := by
  have h := hsub.lim_le_div (subaddShift_bddBelow hf hC) (by omega : m + 2 ≠ 0)
  simpa [subaddShift] using h

private lemma exp_le_one_add_add_sq_mul_exp {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u ≤ 1 + u + u ^ 2 * Real.exp u := by
  have h0 : 1 - u ≤ Real.exp (-u) := by
    have := Real.add_one_le_exp (-u)
    linarith
  have hmul : (1 - u) * Real.exp u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h0 (Real.exp_pos u).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have h1 : Real.exp u ≤ 1 + u * Real.exp u := by linarith
  have h2 : u * Real.exp u ≤ u + u ^ 2 * Real.exp u := by
    have := mul_le_mul_of_nonneg_left h1 hu
    nlinarith
  linarith

private lemma sq_mul_exp_half_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    t ^ 2 * Real.exp (r / 2 * t) ≤ (8 / r ^ 2) * Real.exp (r * t) := by
  have h1 : (r / 2 * t) ^ 2 / 2 ≤ Real.exp (r / 2 * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ r / 2 * t) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    nlinarith
  have h2 : t ^ 2 ≤ (8 / r ^ 2) * Real.exp (r / 2 * t) := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    rw [div_mul_eq_mul_div, le_div_iff₀ hr2]
    nlinarith
  calc
    t ^ 2 * Real.exp (r / 2 * t)
        ≤ (8 / r ^ 2 * Real.exp (r / 2 * t)) * Real.exp (r / 2 * t) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (8 / r ^ 2) * (Real.exp (r / 2 * t) * Real.exp (r / 2 * t)) := by ring
    _ = (8 / r ^ 2) * Real.exp (r * t) := by
      rw [← Real.exp_add]
      congr 2
      ring

private lemma ereal_le_of_forall_coe_gt {a b : EReal}
    (h : ∀ t : ℝ, b < (t : EReal) → a ≤ (t : EReal)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  rcases EReal.exists_between_coe_real hlt with ⟨t, hbt, hta⟩
  exact not_le_of_gt hta (h t hbt)

private lemma ereal_le_of_forall_coe_lt {a b : EReal}
    (h : ∀ t : ℝ, (t : EReal) < a → (t : EReal) ≤ b) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  rcases EReal.exists_between_coe_real hlt with ⟨t, hbt, hta⟩
  exact not_le_of_gt hbt (h t hta)

private lemma scaledLog_mono {n : ℕ} {p q : ℝ≥0∞} (hpq : p ≤ q) (hq : q ≠ ∞) :
    scaledLog n p ≤ scaledLog n q := by
  unfold scaledLog
  by_cases hp : p = 0
  · simp [hp]
  · have hq0 : q ≠ 0 := fun h0 => hp (le_antisymm (h0 ▸ hpq) bot_le)
    rw [if_neg hp, if_neg hq0, EReal.coe_le_coe_iff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.log_le_log (ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq))
      (ENNReal.toReal_mono hq hpq)

private lemma scaledLog_le_zero {n : ℕ} {p : ℝ≥0∞} (hp : p ≤ 1) :
    scaledLog n p ≤ 0 := by
  unfold scaledLog
  split_ifs with hp0
  · exact bot_le
  · rw [show (0 : EReal) = ((0 : ℝ) : EReal) by rfl, EReal.coe_le_coe_iff]
    have hto : p.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
    have hlog : Real.log p.toReal ≤ 0 :=
      Real.log_nonpos (ENNReal.toReal_nonneg) hto
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog

private lemma scaledLog_le_coe_of_le_exp {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} {t : ℝ}
    (hp : p ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * t))) :
    scaledLog n p ≤ (t : EReal) := by
  unfold scaledLog
  split_ifs with hp0
  · exact bot_le
  · rw [EReal.coe_le_coe_iff]
    have hfin : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp
    have hto : p.toReal ≤ Real.exp ((n : ℝ) * t) := by
      simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
    have hlog : Real.log p.toReal ≤ (n : ℝ) * t := by
      calc Real.log p.toReal
          ≤ Real.log (Real.exp ((n : ℝ) * t)) :=
            Real.log_le_log (ENNReal.toReal_pos hp0 hfin) hto
        _ = (n : ℝ) * t := Real.log_exp _
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [inv_mul_le_iff₀ hn']
    linarith

private lemma coe_le_scaledLog_of_exp_le {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} {t : ℝ}
    (hpfin : p ≠ ∞) (hp : ENNReal.ofReal (Real.exp ((n : ℝ) * t)) ≤ p) :
    (t : EReal) ≤ scaledLog n p := by
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0] at hp
    have hle : Real.exp ((n : ℝ) * t) ≤ 0 := by
      simpa using ENNReal.ofReal_eq_zero.mp (le_antisymm hp bot_le)
    linarith [Real.exp_pos ((n : ℝ) * t)]
  unfold scaledLog
  rw [if_neg hp0, EReal.coe_le_coe_iff]
  have hto : Real.exp ((n : ℝ) * t) ≤ p.toReal := by
    simpa [ENNReal.toReal_ofReal (Real.exp_pos _).le] using ENNReal.toReal_mono hpfin hp
  have hlog : (n : ℝ) * t ≤ Real.log p.toReal := by
    calc (n : ℝ) * t = Real.log (Real.exp ((n : ℝ) * t)) := (Real.log_exp _).symm
      _ ≤ Real.log p.toReal := Real.log_le_log (Real.exp_pos _) hto
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [le_inv_mul_iff₀ hn']
  linarith

private lemma limsup_scaledLog_le_of_eventually_exp {p : ℕ → ℝ≥0∞} {r : ℝ}
    (hbound : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      p n ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (-r + ε)))) :
    limsup (fun n => scaledLog n (p n)) atTop ≤ ((-r : ℝ) : EReal) := by
  refine ereal_le_of_forall_coe_gt fun t ht => ?_
  rw [EReal.coe_lt_coe_iff] at ht
  have hε : 0 < t - (-r) := by linarith
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 0, hbound (t - (-r)) hε] with n hn hpn
  have hEq : -r + (t - (-r)) = t := by ring
  rw [hEq] at hpn
  exact scaledLog_le_coe_of_le_exp hn hpn

private lemma le_liminf_scaledLog_of_eventually_exp {p : ℕ → ℝ≥0∞} {r : ℝ}
    (hfin : ∀ n, p n ≠ ∞)
    (hbound : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp ((n : ℝ) * (-r - ε))) ≤ p n) :
    ((-r : ℝ) : EReal) ≤ liminf (fun n => scaledLog n (p n)) atTop := by
  refine ereal_le_of_forall_coe_lt fun t ht => ?_
  rw [EReal.coe_lt_coe_iff] at ht
  have hε : 0 < (-r) - t := by linarith
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 0, hbound ((-r) - t) hε] with n hn hpn
  have hEq : -r - ((-r) - t) = t := by ring
  rw [hEq] at hpn
  exact coe_le_scaledLog_of_exp_le hn (hfin n) hpn

private lemma scaledLog_le_exp_of_lt {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hpfin : p ≠ ∞) {t : ℝ}
    (h : scaledLog n p < (t : EReal)) :
    p ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * t)) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · unfold scaledLog at h
    rw [if_neg hp0, EReal.coe_lt_coe_iff] at h
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog : Real.log p.toReal < (n : ℝ) * t := by
      rwa [inv_mul_lt_iff₀ hn'] at h
    have hto : p.toReal ≤ Real.exp ((n : ℝ) * t) := by
      have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpfin
      calc p.toReal = Real.exp (Real.log p.toReal) := (Real.exp_log hpos).symm
        _ ≤ Real.exp ((n : ℝ) * t) := Real.exp_le_exp.mpr hlog.le
    rw [← ENNReal.ofReal_toReal hpfin]
    exact ENNReal.ofReal_le_ofReal hto

private lemma limsup_scaledLog_add_le {a b : ℕ → ℝ≥0∞} {A B : EReal}
    (ha : ∀ n, a n ≠ ∞) (hb : ∀ n, b n ≠ ∞)
    (hA : limsup (fun n => scaledLog n (a n)) atTop ≤ A)
    (hB : limsup (fun n => scaledLog n (b n)) atTop ≤ B) :
    limsup (fun n => scaledLog n (a n + b n)) atTop ≤ max A B := by
  refine ereal_le_of_forall_coe_gt fun t ht => ?_
  have hlt : max A B < (t : EReal) := ht
  rcases EReal.exists_between_coe_real hlt with ⟨s, hs1, hs2⟩
  rw [EReal.coe_lt_coe_iff] at hs2
  have hA' : limsup (fun n => scaledLog n (a n)) atTop < (s : EReal) :=
    lt_of_le_of_lt (hA.trans (le_max_left A B)) hs1
  have hB' : limsup (fun n => scaledLog n (b n)) atTop < (s : EReal) :=
    lt_of_le_of_lt (hB.trans (le_max_right A B)) hs1
  have eva : ∀ᶠ n in atTop, scaledLog n (a n) < (s : EReal) :=
    Filter.eventually_lt_of_limsup_lt hA' (by isBoundedDefault)
  have evb : ∀ᶠ n in atTop, scaledLog n (b n) < (s : EReal) :=
    Filter.eventually_lt_of_limsup_lt hB' (by isBoundedDefault)
  have ev2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.exp ((n : ℝ) * (t - s)) := by
    have hgt : 0 < t - s := by linarith
    have htend : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (t - s))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (Filter.Tendsto.atTop_mul_const hgt tendsto_natCast_atTop_atTop)
    exact htend.eventually (Filter.eventually_ge_atTop 2)
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 0, eva, evb, ev2] with n hn hsa hsb h2
  have hleA := scaledLog_le_exp_of_lt hn (ha n) hsa
  have hleB := scaledLog_le_exp_of_lt hn (hb n) hsb
  have hsum : a n + b n ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * t)) := by
    calc a n + b n
        ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * s)) + ENNReal.ofReal (Real.exp ((n : ℝ) * s)) :=
          add_le_add hleA hleB
      _ = ENNReal.ofReal (2 * Real.exp ((n : ℝ) * s)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]
      _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * t)) := by
          apply ENNReal.ofReal_le_ofReal
          calc 2 * Real.exp ((n : ℝ) * s)
              ≤ Real.exp ((n : ℝ) * (t - s)) * Real.exp ((n : ℝ) * s) :=
                mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
            _ = Real.exp ((n : ℝ) * t) := by
                rw [← Real.exp_add]
                congr 1
                ring
  exact scaledLog_le_coe_of_le_exp hn hsum

private lemma limsup_scaledLog_zero :
    limsup (fun n => scaledLog n 0) atTop = ⊥ := by
  have : (fun n => scaledLog n 0) = fun _ => (⊥ : EReal) := by
    funext n
    simp [scaledLog]
  rw [this, limsup_const]

private lemma summable_of_limsup_scaledLog_neg {p : ℕ → ℝ≥0∞} {r : ℝ}
    (hpfin : ∀ n, p n ≠ ∞) (hr : 0 < r)
    (hlim : limsup (fun n => scaledLog n (p n)) atTop ≤ ((-r : ℝ) : EReal)) :
    ∑' n, p n ≠ ∞ := by
  have hlt : limsup (fun n => scaledLog n (p n)) atTop < ((-(r / 2) : ℝ) : EReal) :=
    lt_of_le_of_lt hlim (by rw [EReal.coe_lt_coe_iff]; linarith)
  have hev : ∀ᶠ n in atTop, scaledLog n (p n) < ((-(r / 2) : ℝ) : EReal) :=
    Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  let M := max N 1
  let q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(r / 2)))
  have hq_lt : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hbound : ∀ n, p n ≤ (if n < M then p n else 0) + q ^ n := by
    intro n
    by_cases hn : n < M
    · simp [hn]
    · simp only [hn, ↓reduceIte, zero_add]
      have hnpos : 0 < n := by omega
      have hnN : N ≤ n := by omega
      have hle := scaledLog_le_exp_of_lt hnpos (hpfin n) (hN n hnN)
      have hpow : ENNReal.ofReal (Real.exp ((n : ℝ) * -(r / 2))) = q ^ n := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      rwa [hpow] at hle
  have hsum1 : ∑' n, (if n < M then p n else 0) ≠ ∞ := by
    rw [tsum_eq_sum (s := Finset.range M) (fun n hn => if_neg (by simpa [Finset.mem_range] using hn))]
    exact ne_of_lt (ENNReal.sum_lt_top.mpr fun n _ => by
      split_ifs
      · exact (hpfin n).lt_top
      · simp)
  have hsum2 : ∑' n, q ^ n ≠ ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hq_lt))
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) ?_)
  rw [ENNReal.tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨hsum1.lt_top, hsum2.lt_top⟩

private lemma goodRate_unimodal {g : ℝ → ℝ}
    (hnn : ∀ x > 0, 0 ≤ g x)
    (hcont : ContinuousOn g (Ioi 0))
    (hzero : Tendsto g (𝓝[>] 0) atTop)
    (hinf : Tendsto g atTop atTop) :
    GoodRate (unimodalRate g) := by
  have hlsc : LowerSemicontinuous (unimodalRate g) := by
    intro x y hy
    by_cases hx : 0 < x
    · unfold unimodalRate at hy
      rw [if_neg (not_le.mpr hx)] at hy
      have hcont_at : ContinuousAt g x := hcont.continuousAt (Ioi_mem_nhds hx)
      have h1 : ∀ᶠ z in 𝓝 x, 0 < z := Ioi_mem_nhds hx
      have h2 : ∀ᶠ z in 𝓝 x, y < (g z : EReal) := by
        cases y using EReal.rec with
        | bot => exact Eventually.of_forall fun _ => EReal.bot_lt_coe _
        | top => exact absurd hy (not_lt_of_ge le_top)
        | coe r =>
          have hy' : r < g x := EReal.coe_lt_coe_iff.mp hy
          exact (hcont_at.eventually (Ioi_mem_nhds hy')).mono fun z hz => EReal.coe_lt_coe_iff.mpr hz
      filter_upwards [h1, h2] with z hz hgz
      unfold unimodalRate
      rwa [if_neg (not_le.mpr hz)]
    · cases y using EReal.rec with
      | bot =>
        exact Eventually.of_forall fun z => by
          change ⊥ < unimodalRate g z
          unfold unimodalRate
          split_ifs
          · exact bot_lt_top
          · exact EReal.bot_lt_coe _
      | top =>
        exact absurd hy (not_lt_of_ge le_top)
      | coe r =>
        push Not at hx
        rcases lt_or_eq_of_le hx with hlt | rfl
        · filter_upwards [Iio_mem_nhds hlt] with z hz
          change (r : EReal) < unimodalRate g z
          unfold unimodalRate
          rw [if_pos hz.le]
          exact EReal.coe_lt_top r
        · have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), r < g z := hzero.eventually (eventually_gt_atTop r)
          rw [eventually_nhdsWithin_iff] at hev
          filter_upwards [hev] with z hz
          change (r : EReal) < unimodalRate g z
          unfold unimodalRate
          by_cases hz0 : z ≤ 0
          · rw [if_pos hz0]
            exact EReal.coe_lt_top r
          · rw [if_neg hz0]
            exact EReal.coe_lt_coe_iff.mpr (hz (not_le.mp hz0))
  refine ⟨?_, hlsc, ?_⟩
  · intro x
    unfold unimodalRate
    split_ifs with hx
    · exact le_top
    · exact EReal.coe_nonneg.mpr (hnn x (not_le.mp hx))
  · intro a
    have hclosed : IsClosed {x : ℝ | unimodalRate g x ≤ (a : EReal)} := hlsc.isClosed_preimage a
    have hbdd : Bornology.IsBounded {x : ℝ | unimodalRate g x ≤ (a : EReal)} := by
      have hhi : ∀ᶠ x in atTop, a < g x := hinf.eventually (eventually_gt_atTop a)
      rw [Filter.eventually_atTop] at hhi
      rcases hhi with ⟨M, hM⟩
      refine (Metric.isBounded_Icc 0 M).subset fun x hx => ?_
      simp only [mem_ofPred_eq, unimodalRate] at hx
      split_ifs at hx with hx0
      · exact absurd hx (not_le_of_gt (EReal.coe_lt_top a))
      · rw [EReal.coe_le_coe_iff] at hx
        refine ⟨(not_le.mp hx0).le, ?_⟩
        by_contra hgt
        push Not at hgt
        exact not_lt_of_ge hx (hM x hgt.le)
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma ldp_and_as_of_unimodal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {c : ℝ} {g : ℝ → ℝ}
    (hc : 0 < c)
    (hpos : ∀ n, 1 ≤ n → ∀ᵐ ω ∂μ, 0 < X n ω)
    (hnn : ∀ x > 0, 0 ≤ g x)
    (hgc : g c = 0)
    (hg_pos_lt : ∀ x ∈ Ioo 0 c, 0 < g x)
    (hg_pos_gt : ∀ x > c, 0 < g x)
    (hcont : ContinuousOn g (Ioi 0))
    (hzero : Tendsto g (𝓝[>] 0) atTop)
    (hinf : Tendsto g atTop atTop)
    (hupper_lt : ∀ x ∈ Ioo 0 c,
      limsup (fun n => scaledLog n (μ (X n ⁻¹' Iic x))) atTop ≤ (-(g x : ℝ) : EReal))
    (hupper_gt : ∀ x > c,
      limsup (fun n => scaledLog n (μ (X n ⁻¹' Ici x))) atTop ≤ (-(g x : ℝ) : EReal))
    (hlower : ∀ x > 0, ∀ ε > 0,
      (-(g x : ℝ) : EReal) ≤
        liminf (fun n => scaledLog n (μ (X n ⁻¹' Ioo (x - ε) (x + ε)))) atTop) :
    GoodRate (unimodalRate g) ∧ LargeDeviations μ X (unimodalRate g) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (nhds c)) := by
  have hgood := goodRate_unimodal hnn hcont hzero hinf
  refine ⟨hgood, ⟨?_, ?_⟩, ?_⟩
  · intro G hG
    rw [EReal.neg_le]
    refine le_sInf ?_
    rintro _ ⟨x, hxG, rfl⟩
    rw [← EReal.neg_le]
    by_cases hx : 0 < x
    · unfold unimodalRate
      rw [if_neg (not_le.mpr hx)]
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hG x hxG
      have hsub : Ioo (x - ε) (x + ε) ⊆ G := by
        intro y hy
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hy.1, hy.2]
      calc (-(g x : ℝ) : EReal)
          ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' Ioo (x - ε) (x + ε)))) atTop :=
            hlower x hx ε hε
        _ ≤ liminf (fun n => scaledLog n (μ (X n ⁻¹' G))) atTop := by
            refine Filter.liminf_le_liminf (Eventually.of_forall fun n => ?_)
              (by isBoundedDefault) (by isBoundedDefault)
            exact scaledLog_mono (measure_mono (preimage_mono hsub)) (measure_ne_top μ _)
    · unfold unimodalRate
      rw [if_pos (not_lt.mp hx)]
      simp
  · intro F hF
    by_cases hcF : c ∈ F
    · have hinf0 : sInf (unimodalRate g '' F) ≤ 0 := by
        refine sInf_le ⟨c, hcF, ?_⟩
        unfold unimodalRate
        rw [if_neg (not_le.mpr hc), hgc]
        rfl
      have hneg0 : (0 : EReal) ≤ -sInf (unimodalRate g '' F) := by
        simpa using EReal.neg_le_neg_iff.mpr hinf0
      refine le_trans ?_ hneg0
      refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
      exact scaledLog_le_zero (prob_le_one)
    · let Fm := F ∩ Iio c
      let Fp := F ∩ Ioi c
      have hFsub : F ⊆ Fm ∪ Fp := by
        intro x hx
        rcases lt_trichotomy x c with hlt | rfl | hgt
        · exact Or.inl ⟨hx, hlt⟩
        · exact absurd hx hcF
        · exact Or.inr ⟨hx, hgt⟩
      have hle_m :
          limsup (fun n => scaledLog n (μ (X n ⁻¹' Fm))) atTop ≤
            -sInf (unimodalRate g '' F) := by
        by_cases hne : Fm.Nonempty
        · have hbdd : BddAbove Fm := ⟨c, fun x hx => hx.2.le⟩
          let a := sSup Fm
          have haF : a ∈ F :=
            hF.closure_subset (closure_mono inter_subset_left (csSup_mem_closure hne hbdd))
          have hale : a ≤ c := csSup_le hne fun x hx => hx.2.le
          have halt : a < c := lt_of_le_of_ne hale (fun h => hcF (h ▸ haF))
          have hsub : Fm ⊆ Iic a := fun x hx => le_csSup hbdd hx
          by_cases ha0 : 0 < a
          · have h1 : limsup (fun n => scaledLog n (μ (X n ⁻¹' Fm))) atTop ≤
                limsup (fun n => scaledLog n (μ (X n ⁻¹' Iic a))) atTop := by
              refine Filter.limsup_le_limsup (Eventually.of_forall fun n => ?_)
                (by isBoundedDefault) (by isBoundedDefault)
              exact scaledLog_mono (measure_mono (preimage_mono hsub)) (measure_ne_top μ _)
            have h2 := hupper_lt a ⟨ha0, halt⟩
            have h3 : (-(g a : ℝ) : EReal) ≤ -sInf (unimodalRate g '' F) := by
              have : sInf (unimodalRate g '' F) ≤ (g a : EReal) := by
                refine sInf_le ⟨a, haF, ?_⟩
                unfold unimodalRate
                rw [if_neg (not_le.mpr ha0)]
              exact EReal.neg_le_neg_iff.mpr this
            exact (h1.trans h2).trans h3
          · push Not at ha0
            have hzero_ev : ∀ᶠ n : ℕ in atTop, μ (X n ⁻¹' Fm) = 0 := by
              filter_upwards [eventually_ge_atTop 1] with n hn
              have hsub0 : X n ⁻¹' Fm ⊆ {ω | ¬ 0 < X n ω} := fun ω hω =>
                not_lt.mpr ((hsub hω).trans ha0)
              exact measure_mono_null hsub0 (ae_iff.mp (hpos n hn))
            have hbot : limsup (fun n => scaledLog n (μ (X n ⁻¹' Fm))) atTop = ⊥ := by
              have hcongr : (fun n => scaledLog n (μ (X n ⁻¹' Fm))) =ᶠ[atTop] fun _ => (⊥ : EReal) :=
                hzero_ev.mono fun n hn => by simp [scaledLog, hn]
              rw [Filter.limsup_congr hcongr, limsup_const]
            rw [hbot]
            exact bot_le
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          simp only [preimage_empty, measure_empty, limsup_scaledLog_zero]
          exact bot_le
      have hle_p :
          limsup (fun n => scaledLog n (μ (X n ⁻¹' Fp))) atTop ≤
            -sInf (unimodalRate g '' F) := by
        by_cases hne : Fp.Nonempty
        · have hbdd : BddBelow Fp := ⟨c, fun x hx => hx.2.le⟩
          let b := sInf Fp
          have hbF : b ∈ F :=
            hF.closure_subset (closure_mono inter_subset_left (csInf_mem_closure hne hbdd))
          have hble : c ≤ b := le_csInf hne fun x hx => hx.2.le
          have hbgt : c < b := lt_of_le_of_ne hble (fun h => hcF (h.symm ▸ hbF))
          have hsub : Fp ⊆ Ici b := fun x hx => csInf_le hbdd hx
          have h1 : limsup (fun n => scaledLog n (μ (X n ⁻¹' Fp))) atTop ≤
              limsup (fun n => scaledLog n (μ (X n ⁻¹' Ici b))) atTop := by
            refine Filter.limsup_le_limsup (Eventually.of_forall fun n => ?_)
              (by isBoundedDefault) (by isBoundedDefault)
            exact scaledLog_mono (measure_mono (preimage_mono hsub)) (measure_ne_top μ _)
          have h2 := hupper_gt b hbgt
          have h3 : (-(g b : ℝ) : EReal) ≤ -sInf (unimodalRate g '' F) := by
            have hb0 : 0 < b := hc.trans hbgt
            have : sInf (unimodalRate g '' F) ≤ (g b : EReal) := by
              refine sInf_le ⟨b, hbF, ?_⟩
              unfold unimodalRate
              rw [if_neg (not_le.mpr hb0)]
            exact EReal.neg_le_neg_iff.mpr this
          exact (h1.trans h2).trans h3
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]
          simp only [preimage_empty, measure_empty, limsup_scaledLog_zero]
          exact bot_le
      have hmono_F :
          limsup (fun n => scaledLog n (μ (X n ⁻¹' F))) atTop ≤
            limsup (fun n => scaledLog n (μ (X n ⁻¹' Fm) + μ (X n ⁻¹' Fp))) atTop := by
        refine Filter.limsup_le_limsup (Eventually.of_forall fun n => ?_)
          (by isBoundedDefault) (by isBoundedDefault)
        refine scaledLog_mono ?_ (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        calc μ (X n ⁻¹' F)
            ≤ μ (X n ⁻¹' Fm ∪ X n ⁻¹' Fp) := measure_mono (preimage_mono hFsub)
          _ ≤ μ (X n ⁻¹' Fm) + μ (X n ⁻¹' Fp) := measure_union_le _ _
      exact hmono_F.trans <|
        (limsup_scaledLog_add_le (fun _ => measure_ne_top μ _) (fun _ => measure_ne_top μ _)
          hle_m hle_p).trans (by simp)
  · have hstep : ∀ k : ℕ,
        ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, |X n ω - c| < 1 / ((k : ℝ) + 1) := by
      intro k
      let δ : ℝ := min (c / 2) (1 / ((k : ℝ) + 1))
      have hδpos : 0 < δ := lt_min (half_pos hc) (by positivity)
      have hδle1 : δ ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
      have hδltc : c - δ ∈ Ioo 0 c := ⟨by have : δ ≤ c / 2 := min_le_left _ _; linarith, by linarith⟩
      have hδgtc : c < c + δ := by linarith
      have hsum_lo : ∑' n, μ (X n ⁻¹' Iic (c - δ)) ≠ ∞ :=
        summable_of_limsup_scaledLog_neg (fun _ => measure_ne_top μ _)
          (hg_pos_lt (c - δ) hδltc) (hupper_lt (c - δ) hδltc)
      have hsum_hi : ∑' n, μ (X n ⁻¹' Ici (c + δ)) ≠ ∞ :=
        summable_of_limsup_scaledLog_neg (fun _ => measure_ne_top μ _)
          (hg_pos_gt (c + δ) hδgtc) (hupper_gt (c + δ) hδgtc)
      have hbc_lo : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∉ X n ⁻¹' Iic (c - δ) := by
        have h0 := MeasureTheory.measure_limsup_atTop_eq_zero hsum_lo
        rw [ae_iff]
        refine measure_mono_null ?_ h0
        intro ω hω
        rw [mem_ofPred_eq, Filter.not_eventually] at hω
        simpa [Filter.limsup_eq_iInf_iSup_of_nat] using Filter.frequently_atTop.mp hω
      have hbc_hi : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ω ∉ X n ⁻¹' Ici (c + δ) := by
        have h0 := MeasureTheory.measure_limsup_atTop_eq_zero hsum_hi
        rw [ae_iff]
        refine measure_mono_null ?_ h0
        intro ω hω
        rw [mem_ofPred_eq, Filter.not_eventually] at hω
        simpa [Filter.limsup_eq_iInf_iSup_of_nat] using Filter.frequently_atTop.mp hω
      filter_upwards [hbc_lo, hbc_hi] with ω hlo hhi
      filter_upwards [hlo, hhi] with n hnlo hnhi
      simp only [mem_preimage, mem_Iic, not_le] at hnlo
      simp only [mem_preimage, mem_Ici, not_le] at hnhi
      rw [abs_lt]
      constructor <;> linarith
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    rcases (Filter.eventually_atTop.mp (hω k)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hN n hn).trans hk

/-! ## Section 2: Exponential distribution toolbox -/

private lemma expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

private lemma expMeasure_Iic_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0) := by
  rw [expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv hr x]

private lemma expMeasure_Iic_zero {r : ℝ} (hr : 0 < r) :
    expMeasure r (Iic 0) = 0 := by
  simp [expMeasure_Iic_eq hr]

private lemma expMeasure_Ioi_eq {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    expMeasure r (Ioi x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hcompl : Ioi x = (Iic x)ᶜ := by ext y; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_Iic_eq hr x, if_pos hx]
  have hle : Real.exp (-(r * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hle)]
  ring_nf

private lemma expMeasure_singleton_zero {r : ℝ} (x : ℝ) :
    expMeasure r {x} = 0 := by
  rw [expMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]

private lemma expMeasure_Ici_eq {r : ℝ} (hr : 0 < r) {x : ℝ} (hx : 0 ≤ x) :
    expMeasure r (Ici x) = ENNReal.ofReal (Real.exp (-(r * x))) := by
  have hunion : Ici x = {x} ∪ Ioi x := by ext y; simp [le_iff_eq_or_lt]
  rw [hunion, measure_union (by simp) measurableSet_Ioi,
    expMeasure_singleton_zero x, zero_add, expMeasure_Ioi_eq hr hx]

private lemma measurable_exponentialPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

private lemma ae_pos_of_map_expMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Measurable f) (hmap : Measure.map f μ = expMeasure r) :
    ∀ᵐ ω ∂μ, 0 < f ω := by
  rw [ae_iff]
  have heq : {ω | ¬ 0 < f ω} = f ⁻¹' Iic 0 := by ext ω; simp
  rw [heq, ← Measure.map_apply hf measurableSet_Iic, hmap, expMeasure_Iic_zero hr]

private lemma integrable_exp_mul_expMeasure {r t : ℝ} (hr : 0 < r) (htr : t < r) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (expMeasure r) := by
  rw [expMeasure_eq_withDensity]
  have hpdf_lt : ∀ x, exponentialPDF r x < ∞ := fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff (measurable_exponentialPDF r)
    (Eventually.of_forall hpdf_lt)]
  have hcongr : (fun x : ℝ => Real.exp (t * x) * (exponentialPDF r x).toReal) =
      fun x : ℝ => if 0 ≤ x then r * Real.exp (-((r - t) * x)) else 0 := by
    funext x
    unfold exponentialPDF exponentialPDFReal gammaPDFReal
    split_ifs with hx
    · rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      have harg : t * x + -(r * x) = -((r - t) * x) := by ring
      calc Real.exp (t * x) * (r * Real.exp (-(r * x)))
          = r * (Real.exp (t * x) * Real.exp (-(r * x))) := by ring
        _ = r * Real.exp (-((r - t) * x)) := by rw [← Real.exp_add, harg]
    · simp
  rw [hcongr]
  have hIoi : IntegrableOn (fun x : ℝ => r * Real.exp (-((r - t) * x))) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-((r - t) * x))) (Ioi 0) volume := by
      have h0 := exp_neg_integrableOn_Ioi 0 (sub_pos.mpr htr)
      exact h0.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi
    exact h1.const_mul r
  have hIci : IntegrableOn (fun x : ℝ => r * Real.exp (-((r - t) * x))) (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
  rw [← integrable_indicator_iff measurableSet_Ici] at hIci
  exact hIci.congr (Eventually.of_forall fun x => by
    by_cases hx : 0 ≤ x <;> simp [Set.indicator, hx])

private lemma integral_exp_mul_expMeasure {r t : ℝ} (hr : 0 < r) (htr : t < r) :
    ∫ x : ℝ, Real.exp (t * x) ∂(expMeasure r) = r / (r - t) := by
  rw [expMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (measurable_exponentialPDF r)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ => (exponentialPDF r x).toReal • Real.exp (t * x)) =
      Set.indicator (Ici 0) (fun x : ℝ => r * Real.exp (-((r - t) * x))) := by
    funext x
    simp only [smul_eq_mul, Set.indicator, mem_Ici]
    unfold exponentialPDF exponentialPDFReal gammaPDFReal
    split_ifs with hx
    · rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      have harg : -(r * x) + t * x = -((r - t) * x) := by ring
      calc r * Real.exp (-(r * x)) * Real.exp (t * x)
          = r * (Real.exp (-(r * x)) * Real.exp (t * x)) := by ring
        _ = r * Real.exp (-((r - t) * x)) := by rw [← Real.exp_add, harg]
    · simp
  rw [hcongr, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul]
  have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one (sub_pos.mpr htr)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at hgam
  rw [hgam]
  ring

private lemma integrable_pow_expMeasure {r : ℝ} (hr : 0 < r) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (expMeasure r) := by
  have hdom : Integrable (fun x : ℝ => Real.exp ((r / 2) * x)) (expMeasure r) :=
    integrable_exp_mul_expMeasure hr (by linarith)
  have hC : 0 < ((k.factorial : ℝ) / (r / 2) ^ k) := by positivity
  refine (hdom.const_mul ((k.factorial : ℝ) / (r / 2) ^ k)).mono'
    (measurable_id.pow_const k).aestronglyMeasurable ?_
  have hae : ∀ᵐ x ∂(expMeasure r), 0 < x := by
    have := ae_pos_of_map_expMeasure hr measurable_id (Measure.map_id)
    exact this
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.le k)]
  have hterm : ((r / 2) * x) ^ k / (k.factorial : ℝ) ≤ Real.exp ((r / 2) * x) :=
    Real.pow_div_factorial_le_exp ((r / 2) * x) (by positivity) k
  rw [mul_pow] at hterm
  have hr2k : 0 < (r / 2) ^ k := by positivity
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfac] at hterm
  calc x ^ k
      = (k.factorial : ℝ) / (r / 2) ^ k * ((r / 2) ^ k * x ^ k / (k.factorial : ℝ)) := by
        field_simp [hr2k.ne', hfac.ne']
    _ ≤ (k.factorial : ℝ) / (r / 2) ^ k * Real.exp ((r / 2) * x) := by
        gcongr
        rw [div_le_iff₀ hfac]
        exact hterm

private lemma integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, x ∂(expMeasure r) = 1 / r := by
  rw [expMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (measurable_exponentialPDF r)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ => (exponentialPDF r x).toReal • x) =
      Set.indicator (Ici 0) (fun x : ℝ => r * (x ^ ((2 : ℝ) - 1) * Real.exp (-(r * x)))) := by
    funext x
    simp only [smul_eq_mul, Set.indicator, mem_Ici]
    unfold exponentialPDF exponentialPDFReal gammaPDFReal
    split_ifs with hx
    · rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      norm_num
      ring
    · simp
  rw [hcongr, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG2]
  have hpow2 : (1 / r) ^ (2 : ℝ) = 1 / r ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, one_div_pow]
  rw [hpow2]
  field_simp [hr.ne']

private lemma integral_sq_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x : ℝ, x ^ 2 ∂(expMeasure r) = 2 / r ^ 2 := by
  rw [expMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (measurable_exponentialPDF r)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : (fun x : ℝ => (exponentialPDF r x).toReal • x ^ 2) =
      Set.indicator (Ici 0) (fun x : ℝ => r * (x ^ ((3 : ℝ) - 1) * Real.exp (-(r * x)))) := by
    funext x
    simp only [smul_eq_mul, Set.indicator, mem_Ici]
    unfold exponentialPDF exponentialPDFReal gammaPDFReal
    split_ifs with hx
    · rw [ENNReal.toReal_ofReal (by positivity)]
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      have : x ^ ((3 : ℝ) - 1) = x ^ 2 := by
        rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      rw [this]
      ring
    · simp
  rw [hcongr, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hr]
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG3]
  have hpow3 : (1 / r) ^ (3 : ℝ) = 1 / r ^ 3 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, one_div_pow]
  rw [hpow3]
  field_simp [hr.ne']

private lemma map_mul_expMeasure_one {x : ℝ} (hx : 0 < x) :
    Measure.map (fun u : ℝ => x * u) (expMeasure 1) = expMeasure (1 / x) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (Measure.map (fun u : ℝ => x * u) (expMeasure 1)) :=
    Measure.isProbabilityMeasure_map (measurable_const_mul x).aemeasurable
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [Measure.map_apply (measurable_const_mul x) measurableSet_Iic]
  have hpre : (fun u : ℝ => x * u) ⁻¹' Iic a = Iic (a / x) := by
    ext u
    simp only [mem_preimage, mem_Iic, le_div_iff₀' hx]
  rw [hpre, expMeasure_Iic_eq zero_lt_one (a / x), expMeasure_Iic_eq (one_div_pos.mpr hx) a]
  by_cases ha : 0 ≤ a
  · have hax : 0 ≤ a / x := div_nonneg ha hx.le
    rw [if_pos hax, if_pos ha]
    congr 3
    ring
  · have hax : ¬ 0 ≤ a / x := fun h => ha (by
      have := mul_nonneg hx.le h
      rwa [mul_div_cancel₀ _ hx.ne'] at this)
    rw [if_neg hax, if_neg ha]

private lemma expMeasure_one_eq_withDensity {x : ℝ} (hx : 0 < x) :
    expMeasure 1 = (expMeasure (1 / x)).withDensity
      (fun u => ENNReal.ofReal (x * Real.exp ((1 / x - 1) * u))) := by
  rw [expMeasure_eq_withDensity, expMeasure_eq_withDensity,
    ← withDensity_mul volume (measurable_exponentialPDF (1 / x)) (by fun_prop)]
  congr 1
  funext u
  simp only [Pi.mul_apply]
  unfold exponentialPDF exponentialPDFReal gammaPDFReal
  by_cases hu : 0 ≤ u
  · simp only [if_pos hu, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
      mul_one, one_mul]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have harg : -((1 / x) * u) + (1 / x - 1) * u = -u := by ring
    symm
    calc (1 / x) * Real.exp (-(1 / x * u)) * (x * Real.exp ((1 / x - 1) * u))
        = (1 / x * x) * (Real.exp (-(1 / x * u)) * Real.exp ((1 / x - 1) * u)) := by ring
      _ = 1 * Real.exp (-u) := by rw [one_div_mul_cancel hx.ne', ← Real.exp_add, harg]
      _ = Real.exp (-u) := one_mul _
  · simp [if_neg hu]

private lemma lintegral_pi_prod_fin {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    ∫⁻ u in Set.univ.pi s, (∏ i : Fin n, f (u i)) ∂(Measure.pi fun _ : Fin n => ν) =
      ∏ i : Fin n, ∫⁻ x in s i, f x ∂ν := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hset : Set.univ.pi s = e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun i : Fin n => s i.succ)) := by
      ext u
      simp only [e, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_preimage, Set.mem_prod,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
      constructor
      · intro hu
        exact ⟨hu 0, fun i => hu i.succ⟩
      · rintro ⟨h0, hrest⟩ i
        refine Fin.cases h0 hrest i
    have hfun : (fun u : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f (u i)) =
        fun u => (fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ i : Fin n, f (p.2 i)) (e u) := by
      funext u
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl
    rw [hset, hfun, hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin n → ℝ) => f p.1 * ∏ i : Fin n, f (p.2 i))]
    have hprod_res : (ν.prod (Measure.pi fun _ : Fin n => ν)).restrict
        (s 0 ×ˢ Set.univ.pi (fun i : Fin n => s i.succ)) =
        (ν.restrict (s 0)).prod ((Measure.pi fun _ : Fin n => ν).restrict
          (Set.univ.pi fun i : Fin n => s i.succ)) :=
      (Measure.prod_restrict _ _).symm
    have hg_meas : Measurable (fun v : Fin n → ℝ => ∏ i : Fin n, f (v i)) :=
      Finset.measurable_prod _ fun i _ => hf.comp (measurable_pi_apply i)
    rw [hprod_res,
      lintegral_prod_mul (f := f) (g := fun v : Fin n → ℝ => ∏ i : Fin n, f (v i))
        hf.aemeasurable hg_meas.aemeasurable,
      ih (fun i => s i.succ) (fun i => hs i.succ), Fin.prod_univ_succ]

private lemma pi_withDensity_fin {n : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hprob : IsProbabilityMeasure (ν.withDensity f)) :
    Measure.pi (fun _ : Fin n => ν.withDensity f) =
      (Measure.pi fun _ : Fin n => ν).withDensity (fun u => ∏ i : Fin n, f (u i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    lintegral_pi_prod_fin ν hf s hs]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i)]

/-! ## Section 3: Tree combinatorics, counting bound, and block independence -/

private lemma shiftEdge_injective {d : ℕ} (w : List (Fin d)) :
    Function.Injective (shiftEdge w) := by
  intro e1 e2 h
  apply Subtype.ext
  have hv : w ++ e1.val = w ++ e2.val := congrArg Subtype.val h
  exact List.append_cancel_left hv

private lemma mem_edgesOfLen_iff {d l : ℕ} (hl : 0 < l) (e : Edge d) :
    e ∈ edgesOfLen d l hl ↔ e.val.length = l := by
  unfold edgesOfLen
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf⟩
    have := congrArg (fun x : Edge d => x.val.length) hf
    simpa using this.symm
  · intro hlen
    refine ⟨fun i => e.val[i.1]'(by omega), ?_⟩
    apply Subtype.ext
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp

private lemma mem_edgesUpTo_iff {d n : ℕ} (e : Edge d) :
    e ∈ edgesUpTo d n ↔ e.val.length ≤ n := by
  unfold edgesUpTo
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
  constructor
  · rintro ⟨l, ⟨hl1, hln⟩, he⟩
    rw [mem_edgesOfLen_iff hl1] at he
    omega
  · intro hle
    have hpos : 0 < e.val.length := List.length_pos_iff.mpr e.2
    exact ⟨e.val.length, ⟨hpos, hle⟩, (mem_edgesOfLen_iff hpos e).mpr rfl⟩

private lemma take_mem_of_rooted {d : ℕ} {T : Finset (Edge d)} (hR : Rooted T)
    {e : Edge d} (he : e ∈ T) (k : ℕ) (hk1 : 1 ≤ k) (hkle : k ≤ e.val.length) :
    (⟨e.val.take k, by
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega⟩ : Edge d) ∈ T := by
  obtain ⟨m, hm⟩ : ∃ m, e.val.length - k = m := ⟨_, rfl⟩
  induction m generalizing k with
  | zero =>
    have hk : k = e.val.length := by omega
    subst hk
    simpa using he
  | succ m ih =>
    have hk1_le : k + 1 ≤ e.val.length := by omega
    have hprev := ih (k + 1) (by omega) hk1_le (by omega)
    have hdl : (e.val.take (k + 1)).dropLast = e.val.take k := by
      rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left hk1_le,
        Nat.add_sub_cancel, List.take_take, Nat.min_eq_left (by omega)]
    have hne : (e.val.take (k + 1)).dropLast ≠ [] := by
      rw [hdl]
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega
    have hmem := hR _ hprev hne
    convert hmem using 1
    exact Subtype.ext hdl.symm

private lemma length_le_card_of_rooted {d : ℕ} {T : Finset (Edge d)} (hR : Rooted T)
    {e : Edge d} (he : e ∈ T) : e.val.length ≤ T.card := by
  let f : Fin e.val.length → Edge d := fun k =>
    ⟨e.val.take (k.1 + 1), by
      intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega⟩
  have hmaps : ∀ k : Fin e.val.length, f k ∈ T := fun k =>
    take_mem_of_rooted hR he (k.1 + 1) (by omega) (by omega)
  have hinj : Function.Injective f := by
    intro k1 k2 h
    have hlen := congrArg (fun x : Edge d => x.val.length) h
    simp only [f, List.length_take] at hlen
    have h1 : min (k1.1 + 1) e.val.length = k1.1 + 1 := Nat.min_eq_left k1.2
    have h2 : min (k2.1 + 1) e.val.length = k2.1 + 1 := Nat.min_eq_left k2.2
    rw [h1, h2] at hlen
    exact Fin.ext (by omega)
  have hsub : Finset.univ.image f ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact hmaps k
  calc e.val.length
      = Fintype.card (Fin e.val.length) := (Fintype.card_fin _).symm
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ T.card := Finset.card_le_card hsub

private lemma mem_rootedTrees_iff {d n : ℕ} {T : Finset (Edge d)} :
    T ∈ rootedTrees d n ↔ T.card = n ∧ Rooted T := by
  classical
  unfold rootedTrees
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hR⟩
    exact ⟨hcard, hR⟩
  · rintro ⟨hcard, hR⟩
    refine ⟨⟨?_, hcard⟩, hR⟩
    intro e he
    rw [mem_edgesUpTo_iff]
    exact (length_le_card_of_rooted hR he).trans hcard.le

private lemma spineEdge_injective {d : ℕ} (i : Fin d) :
    Function.Injective (spineEdge i) := by
  intro k1 k2 h
  have hlen := congrArg (fun x : Edge d => x.val.length) h
  simp only [spineEdge, List.length_replicate] at hlen
  omega

private lemma spineTree_mem_rootedTrees {d : ℕ} (i : Fin d) (n : ℕ) :
    spineTree i n ∈ rootedTrees d n := by
  rw [mem_rootedTrees_iff]
  refine ⟨?_, ?_⟩
  · unfold spineTree
    rw [Finset.card_image_of_injective _ (spineEdge_injective i), Finset.card_range]
  · intro e he hne
    unfold spineTree at he ⊢
    rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
    have hk' : k < n := Finset.mem_range.mp hk
    cases k with
    | zero =>
      simp [spineEdge] at hne
    | succ k =>
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
      apply Subtype.ext
      simp [spineEdge, List.dropLast_eq_take]

private lemma rootedTrees_nonempty {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (rootedTrees d n).Nonempty :=
  ⟨spineTree ⟨0, hd⟩ n, spineTree_mem_rootedTrees ⟨0, hd⟩ n⟩

private lemma rootedTrees_zero (d : ℕ) : rootedTrees d 0 = {∅} := by
  ext T
  rw [mem_rootedTrees_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hcard, _⟩
    exact Finset.card_eq_zero.mp hcard
  · rintro rfl
    exact ⟨rfl, fun _ h => by simp at h⟩

private lemma minWeight_zero {d : ℕ} {Ω : Type*} (weight : Edge d → Ω → ℝ) (ω : Ω) :
    minWeight weight 0 ω = 0 := by
  unfold minWeight
  have hne : (rootedTrees d 0).Nonempty := by rw [rootedTrees_zero]; simp
  rw [dif_pos hne]
  simp [rootedTrees_zero]

private lemma minWeight_le {d : ℕ} {Ω : Type*} (weight : Edge d → Ω → ℝ)
    {n : ℕ} {T : Finset (Edge d)} (hT : T ∈ rootedTrees d n) (ω : Ω) :
    minWeight weight n ω ≤ ∑ e ∈ T, weight e ω := by
  unfold minWeight
  have hne : (rootedTrees d n).Nonempty := ⟨T, hT⟩
  rw [dif_pos hne]
  exact Finset.inf'_le _ hT

private lemma exists_minWeight_eq {d : ℕ} (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    ∃ T ∈ rootedTrees d n, minWeight weight n ω = ∑ e ∈ T, weight e ω := by
  have hne := rootedTrees_nonempty hd n
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image (rootedTrees d n) (fun T => ∑ e ∈ T, weight e ω) hne
  refine ⟨T, hT, ?_⟩
  unfold minWeight
  rw [dif_pos hne]
  exact le_antisymm (Finset.inf'_le _ hT) (Finset.le_inf' _ _ hmin)

private lemma minAverage_eq_minWeight_div {d : ℕ} (hd : 0 < d) {Ω : Type*}
    (weight : Edge d → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    minAverage weight n ω = minWeight weight n ω / (n : ℝ) := by
  have hne := rootedTrees_nonempty hd n
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hset : {x : ℝ | ∃ T : Finset (Edge d), T.card = n ∧ Rooted T ∧
      x = (∑ e ∈ T, weight e ω) / (n : ℝ)} =
      ((rootedTrees d n).image (fun T => (∑ e ∈ T, weight e ω) / (n : ℝ)) : Set ℝ) := by
    ext x
    simp only [mem_ofPred_eq, Finset.coe_image, mem_image, Finset.mem_coe, mem_rootedTrees_iff]
    constructor
    · rintro ⟨T, hc, hR, rfl⟩
      exact ⟨T, ⟨hc, hR⟩, rfl⟩
    · rintro ⟨T, ⟨hc, hR⟩, rfl⟩
      exact ⟨T, hc, hR, rfl⟩
  unfold minAverage
  rw [hset]
  obtain ⟨T0, hT0, hEq0⟩ := exists_minWeight_eq hd weight n ω
  have hS_ne : ((rootedTrees d n).image (fun T => (∑ e ∈ T, weight e ω) / (n : ℝ)) : Set ℝ).Nonempty :=
    ⟨(∑ e ∈ T0, weight e ω) / (n : ℝ), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hT0)⟩
  have hS_bdd : BddBelow ((rootedTrees d n).image (fun T => (∑ e ∈ T, weight e ω) / (n : ℝ)) : Set ℝ) :=
    (Finset.finite_toSet _).bddBelow
  refine le_antisymm ?_ ?_
  · rw [hEq0]
    exact csInf_le hS_bdd (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hT0))
  · refine le_csInf hS_ne ?_
    rintro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨T, hT, rfl⟩
    exact div_le_div_of_nonneg_right (minWeight_le weight hT ω) hn'.le

private lemma measurable_finset_inf' {α β : Type*} [MeasurableSpace α] [DecidableEq β]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Measurable (f b)) :
    Measurable (fun a => s.inf' hs (fun b => f b a)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert b t hbt ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun a => (insert b t).inf' hs (fun c => f c a)) =
          fun a => min (f b a) (t.inf' ht (fun c => f c a)) := by
        funext a
        exact Finset.inf'_insert ht _
      rw [heq]
      exact (hf b (Finset.mem_insert_self b t)).min
        (ih ht fun c hc => hf c (Finset.mem_insert_of_mem hc))
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht0
      simpa using hf b (Finset.mem_singleton_self b)

private lemma measurable_minWeight {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {weight : Edge d → Ω → ℝ} (hw : ∀ e, Measurable (weight e)) (n : ℕ) :
    Measurable (minWeight weight n) := by
  unfold minWeight
  split_ifs with hne
  · exact measurable_finset_inf' _ hne _ fun T _ =>
      Finset.measurable_sum T fun e _ => hw e
  · exact measurable_const

private lemma measurable_minAverage {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {weight : Edge d → Ω → ℝ} (hw : ∀ e, Measurable (weight e)) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (minAverage weight n) := by
  have heq : minAverage weight n = fun ω => minWeight weight n ω / (n : ℝ) :=
    funext fun ω => minAverage_eq_minWeight_div hd weight hn ω
  rw [heq]
  exact (measurable_minWeight hw n).div_const _

private lemma ae_pos_all_edges {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    ∀ᵐ ω ∂μ, ∀ e : Edge d, 0 < weight e ω := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  exact ae_all_iff.mpr fun e => ae_pos_of_map_expMeasure hr (hdist e).1 (hdist e).2

private lemma ae_pos_minWeight {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂μ, 0 < minWeight weight n ω := by
  filter_upwards [ae_pos_all_edges hd hdist] with ω hω
  obtain ⟨T, hT, hEq⟩ := exists_minWeight_eq hd weight n ω
  rw [hEq]
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [(mem_rootedTrees_iff.mp hT).1]; omega)
  exact Finset.sum_pos (fun e _ => hω e) hTne

private lemma ae_nonneg_minWeight {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ minWeight weight n ω := by
  cases n with
  | zero => exact Eventually.of_forall fun ω => by rw [minWeight_zero]
  | succ n =>
    filter_upwards [ae_pos_minWeight hd hdist (Nat.succ_le_succ (Nat.zero_le n))] with ω hω
    exact hω.le

private lemma ae_pos_minAverage {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂μ, 0 < minAverage weight n ω := by
  filter_upwards [ae_pos_minWeight hd hdist hn] with ω hω
  rw [minAverage_eq_minWeight_div hd weight hn ω]
  exact div_pos hω (Nat.cast_pos.mpr (by omega))

private lemma rootedTrees_card_le (d n : ℕ) :
    (rootedTrees d n).card ≤ 2 ^ (d * (n + 1)) := by
  classical
  let r : ℝ := ((2 : ℝ) ^ d)⁻¹
  have hr_pos : 0 < r := by positivity
  let S : ℕ → ℝ := fun N => ∑ k ∈ Finset.range (N + 1), ((rootedTrees d k).card : ℝ) * r ^ k
  have hS_bound : ∀ N : ℕ, S N ≤ (2 : ℝ) ^ d := by
    intro N
    induction N with
    | zero =>
      dsimp only [S]
      rw [zero_add, Finset.range_one, Finset.sum_singleton, rootedTrees_zero,
        Finset.card_singleton, Nat.cast_one, pow_zero, mul_one]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    | succ N ih =>
      -- Decompose each rooted tree of size ≤ N + 1 into d branches in B_N
      let BN : Finset (Option (Finset (Edge d))) :=
        insert none ((Finset.range (N + 1)).biUnion fun k => (rootedTrees d k).image some)
      let wt : Option (Finset (Edge d)) → ℝ
        | none => 1
        | some U => r ^ (U.card + 1)
      let allTrees : Finset (Finset (Edge d)) :=
        (Finset.range (N + 2)).biUnion (rootedTrees d)
      let decomp : Finset (Edge d) → Fin d → Option (Finset (Edge d)) := fun T i =>
        if rootEdge i ∈ T then
          some ((edgesUpTo d (N + 1)).filter fun e => shiftEdge [i] e ∈ T)
        else none
      have hdecomp_mem : ∀ T ∈ allTrees, decomp T ∈ Fintype.piFinset (fun _ : Fin d => BN) := by
        intro T hT
        rcases Finset.mem_biUnion.mp hT with ⟨k, hk, hTk⟩
        have hk_le : k ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        obtain ⟨hcard, hR⟩ := mem_rootedTrees_iff.mp hTk
        rw [Fintype.mem_piFinset]
        intro i
        dsimp only [decomp]
        split_ifs with hri
        · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
          let U := (edgesUpTo d (N + 1)).filter fun e => shiftEdge [i] e ∈ T
          have hUR : Rooted U := by
            intro e he hdl
            simp only [U, Finset.mem_filter, mem_edgesUpTo_iff] at he ⊢
            refine ⟨?_, ?_⟩
            · have : e.val.dropLast.length ≤ e.val.length := by simp
              omega
            · have hdl_shift : (shiftEdge [i] e).val.dropLast = (shiftEdge [i] ⟨e.val.dropLast, hdl⟩).val := by
                simp only [shiftEdge, List.cons_append, List.nil_append]
                rw [List.dropLast_cons_of_ne_nil e.2]
              have hne_s : (shiftEdge [i] e).val.dropLast ≠ [] := by
                rw [hdl_shift]; simp [shiftEdge]
              have hmem := hR _ he.2 hne_s
              convert hmem using 1
              exact Subtype.ext hdl_shift.symm
          have hUcard : U.card + 1 ≤ k := by
            have hsub : insert (rootEdge i) (U.image (shiftEdge [i])) ⊆ T := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hri
              · rcases Finset.mem_image.mp hx' with ⟨e, he, rfl⟩
                exact (Finset.mem_filter.mp he).2
            have hnotmem : rootEdge i ∉ U.image (shiftEdge [i]) := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨e, _, heq⟩
              have hlen := congrArg (fun x : Edge d => x.val.length) heq
              simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
              have := List.length_pos_iff.mpr e.2
              omega
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hnotmem,
              Finset.card_image_of_injective _ (shiftEdge_injective [i]), hcard] at hc
            exact hc
          refine ⟨U.card, Finset.mem_range.mpr (by omega), Finset.mem_image.mpr ⟨U, ?_, rfl⟩⟩
          exact mem_rootedTrees_iff.mpr ⟨rfl, hUR⟩
        · exact Finset.mem_insert_self _ _
      have hdecomp_reconstruct : ∀ T ∈ allTrees,
          T = Finset.univ.biUnion fun i : Fin d =>
            match decomp T i with
            | none => ∅
            | some U => insert (rootEdge i) (U.image (shiftEdge [i])) := by
        intro T hT
        rcases Finset.mem_biUnion.mp hT with ⟨k, hk, hTk⟩
        have hk_le : k ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        obtain ⟨hcard, hR⟩ := mem_rootedTrees_iff.mp hTk
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro he
          rcases List.exists_cons_of_ne_nil e.2 with ⟨i, rest, hval⟩
          refine ⟨i, ?_⟩
          have hri : rootEdge i ∈ T := by
            have htake := take_mem_of_rooted hR he 1 (by omega)
              (by rw [hval]; simp)
            convert htake using 1
            apply Subtype.ext
            simp [rootEdge, hval]
          dsimp only [decomp]
          rw [if_pos hri]
          cases rest with
          | nil =>
            refine Finset.mem_insert.mpr (Or.inl ?_)
            exact Subtype.ext hval
          | cons j tl =>
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨j :: tl, by simp⟩, ?_, ?_⟩)
            · rw [Finset.mem_filter, mem_edgesUpTo_iff]
              have hlen : e.val.length ≤ k := (length_le_card_of_rooted hR he).trans hcard.le
              refine ⟨by rw [hval] at hlen; simp at hlen ⊢; omega, ?_⟩
              convert he using 1
              exact Subtype.ext (by simp [shiftEdge, hval])
            · exact Subtype.ext (by simp [shiftEdge, hval])
        · rintro ⟨i, hi⟩
          dsimp only [decomp] at hi
          split_ifs at hi with hri
          · rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact hri
            · rcases Finset.mem_image.mp hi' with ⟨u, hu, rfl⟩
              exact (Finset.mem_filter.mp hu).2
          · simp at hi
      have hdecomp_inj : Set.InjOn decomp allTrees := by
        intro T1 hT1 T2 hT2 hEq
        rw [hdecomp_reconstruct T1 hT1, hdecomp_reconstruct T2 hT2, hEq]
      have hdecomp_wt : ∀ T ∈ allTrees, r ^ T.card = ∏ i : Fin d, wt (decomp T i) := by
        intro T hT
        have hdisj : PairwiseDisjoint (Finset.univ : Finset (Fin d))
            (fun i => match decomp T i with
              | none => ∅
              | some U => insert (rootEdge i) (U.image (shiftEdge [i]))) := by
          intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro e hei hej
          have hhead : ∀ (idx : Fin d),
              e ∈ (match decomp T idx with
                | none => ∅
                | some U => insert (rootEdge idx) (U.image (shiftEdge [idx]))) →
              e.val.head e.2 = idx := by
            intro idx hm
            dsimp only [decomp] at hm
            split_ifs at hm
            · rcases Finset.mem_insert.mp hm with rfl | hm'
              · rfl
              · rcases Finset.mem_image.mp hm' with ⟨u, _, rfl⟩
                rfl
            · simp at hm
          exact hij ((hhead i hei).symm.trans (hhead j hej))
        have hcard_eq : T.card = ∑ i : Fin d,
            (match decomp T i with | none => 0 | some U => U.card + 1) := by
          conv_lhs => rw [hdecomp_reconstruct T hT]
          rw [Finset.card_biUnion hdisj]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [decomp]
          split_ifs with hri
          · have hnotmem : rootEdge i ∉
                ((edgesUpTo d (N + 1)).filter fun e => shiftEdge [i] e ∈ T).image (shiftEdge [i]) := by
              intro hmem
              rcases Finset.mem_image.mp hmem with ⟨e, _, heq⟩
              have hlen := congrArg (fun x : Edge d => x.val.length) heq
              simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
              have := List.length_pos_iff.mpr e.2
              omega
            rw [Finset.card_insert_of_notMem hnotmem,
              Finset.card_image_of_injective _ (shiftEdge_injective [i])]
          · simp
        rw [hcard_eq, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases decomp T i <;> simp [wt]
      have hdisj_k : PairwiseDisjoint (Finset.range (N + 2) : Set ℕ) (rootedTrees d) := by
        intro k1 _ k2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro T h1 h2
        exact hne ((mem_rootedTrees_iff.mp h1).1.symm.trans (mem_rootedTrees_iff.mp h2).1)
      have hLHS : S (N + 1) = ∑ T ∈ allTrees, r ^ T.card := by
        simp only [S, allTrees]
        rw [Finset.sum_biUnion (fun k1 hk1 k2 hk2 hne => hdisj_k hk1 hk2 hne)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcongr : ∑ T ∈ rootedTrees d k, r ^ T.card = ∑ _T ∈ rootedTrees d k, r ^ k :=
          Finset.sum_congr rfl fun T hT => by rw [(mem_rootedTrees_iff.mp hT).1]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hBN_sum : ∑ o ∈ BN, wt o = 1 + r * S N := by
        have hnone : none ∉ (Finset.range (N + 1)).biUnion fun k => (rootedTrees d k).image some := by
          simp
        rw [Finset.sum_insert hnone]
        simp only [wt]
        congr 1
        have hdisj_some : PairwiseDisjoint (Finset.range (N + 1) : Set ℕ)
            (fun k => (rootedTrees d k).image some) := by
          intro k1 _ k2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro o h1 h2
          rcases Finset.mem_image.mp h1 with ⟨T1, hT1, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨T2, hT2, hEq⟩
          have hT : T1 = T2 := Option.some.inj hEq.symm
          subst hT
          exact hne ((mem_rootedTrees_iff.mp hT1).1.symm.trans (mem_rootedTrees_iff.mp hT2).1)
        rw [Finset.sum_biUnion (fun k1 hk1 k2 hk2 hne => hdisj_some hk1 hk2 hne),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        have hcongr : ∑ T ∈ rootedTrees d k, r ^ (T.card + 1) =
            ∑ _T ∈ rootedTrees d k, r * r ^ k :=
          Finset.sum_congr rfl fun T hT => by rw [(mem_rootedTrees_iff.mp hT).1, pow_succ']
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        ring
      have hstep_le : S (N + 1) ≤ (1 + r * S N) ^ d := by
        rw [hLHS, ← hBN_sum]
        calc ∑ T ∈ allTrees, r ^ T.card
            = ∑ T ∈ allTrees, ∏ i : Fin d, wt (decomp T i) :=
              Finset.sum_congr rfl hdecomp_wt
          _ = ∑ g ∈ allTrees.image decomp, ∏ i : Fin d, wt (g i) :=
              (Finset.sum_image (f := fun g : Fin d → Option (Finset (Edge d)) =>
                ∏ i : Fin d, wt (g i)) hdecomp_inj).symm
          _ ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin d => BN), ∏ i : Fin d, wt (g i) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ =>
                Finset.prod_nonneg fun i _ => by cases g i <;> simp [wt]; positivity)
              intro g hg
              rcases Finset.mem_image.mp hg with ⟨T, hT, rfl⟩
              exact hdecomp_mem T hT
          _ = ∏ _i : Fin d, ∑ o ∈ BN, wt o :=
              (Finset.prod_univ_sum (fun _ : Fin d => BN) (fun _ o => wt o)).symm
          _ = (∑ o ∈ BN, wt o) ^ d := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hS_nn : 0 ≤ S N :=
        Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le _)
      have hbase_nn : 0 ≤ 1 + r * S N := by linarith [mul_nonneg hr_pos.le hS_nn]
      have hbase_le : 1 + r * S N ≤ 1 + r * (2 : ℝ) ^ d := by
        linarith [mul_le_mul_of_nonneg_left ih hr_pos.le]
      calc S (N + 1) ≤ (1 + r * S N) ^ d := hstep_le
        _ ≤ (1 + r * (2 : ℝ) ^ d) ^ d := pow_le_pow_left₀ hbase_nn hbase_le d
        _ = (2 : ℝ) ^ d := by
            have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
            have hr2 : r * (2 : ℝ) ^ d = 1 := inv_mul_cancel₀ h2d
            rw [hr2]
            norm_num
  have hterm : ((rootedTrees d n).card : ℝ) * r ^ n ≤ S n :=
    Finset.single_le_sum (f := fun k => ((rootedTrees d k).card : ℝ) * r ^ k)
      (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le _))
      (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hreal : ((rootedTrees d n).card : ℝ) ≤ ((2 ^ (d * (n + 1)) : ℕ) : ℝ) := by
    have hle : ((rootedTrees d n).card : ℝ) * r ^ n ≤ (2 : ℝ) ^ d := hterm.trans (hS_bound n)
    have hrn : 0 < r ^ n := by positivity
    have hpow : (r ^ n)⁻¹ = ((2 : ℝ) ^ d) ^ n := by
      simp [r, inv_pow, inv_inv]
    calc ((rootedTrees d n).card : ℝ)
        = (((rootedTrees d n).card : ℝ) * r ^ n) * (r ^ n)⁻¹ := by
          field_simp [hrn.ne']
      _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ n := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ((2 ^ (d * (n + 1)) : ℕ) : ℝ) := by
          push_cast
          rw [← pow_succ', ← pow_mul, mul_comm d (n + 1)]
  exact_mod_cast hreal

/-! ### Distribution invariance and finite block independence -/

private lemma map_restrict_eq_pi {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {ι : Type*} [Fintype ι] (φ : ι → Edge d) (hφ : Function.Injective φ) :
    Measure.map (fun ω (i : ι) => weight (φ i) ω) μ =
      Measure.pi (fun _ : ι => expMeasure (1 / (d : ℝ))) := by
  have hind' : iIndepFun (fun i : ι => weight (φ i)) μ := hind.precomp hφ
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hdist (φ i)).1.aemeasurable)).mp hind']
  congr 1
  funext i
  exact (hdist (φ i)).2

private lemma map_minWeight_shiftWeight {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (w : List (Fin d)) (n : ℕ) :
    Measure.map (minWeight (shiftWeight weight w) n) μ =
      Measure.map (minWeight weight n) μ := by
  have hne := rootedTrees_nonempty hd n
  let F : (edgesUpTo d n → ℝ) → ℝ := fun u =>
    (rootedTrees d n).attach.inf' (Finset.Nonempty.attach hne) fun T =>
      ∑ e ∈ T.1.attach, u ⟨e.1, (mem_edgesUpTo_iff e.1).mpr
        ((length_le_card_of_rooted (mem_rootedTrees_iff.mp T.2).2 e.2).trans
          (mem_rootedTrees_iff.mp T.2).1.le)⟩
  have hF_meas : Measurable F := by
    refine measurable_finset_inf' _ _ _ fun T _ => ?_
    exact Finset.measurable_sum _ fun e _ => measurable_pi_apply _
  have hF_eval : ∀ (v : List (Fin d)) (ω : Ω),
      minWeight (shiftWeight weight v) n ω =
        F (fun e : edgesUpTo d n => weight (shiftEdge v e.1) ω) := by
    intro v ω
    unfold minWeight
    rw [dif_pos hne]
    simp only [F, shiftWeight]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun T _ => ?_
      refine (Finset.inf'_le _ T.2).trans_eq ?_
      exact (Finset.sum_attach T.1 fun e => weight (shiftEdge v e) ω).symm
    · refine Finset.le_inf' _ _ fun T hT => ?_
      refine (Finset.inf'_le (f := fun T : {x // x ∈ rootedTrees d n} =>
        ∑ e ∈ T.1.attach, weight (shiftEdge v e.1) ω)
        (Finset.mem_attach _ ⟨T, hT⟩)).trans_eq ?_
      exact Finset.sum_attach T fun e => weight (shiftEdge v e) ω
  have h1 : minWeight (shiftWeight weight w) n =
      F ∘ (fun ω (e : edgesUpTo d n) => weight (shiftEdge w e.1) ω) :=
    funext fun ω => hF_eval w ω
  have h2 : minWeight weight n =
      F ∘ (fun ω (e : edgesUpTo d n) => weight e.1 ω) := by
    funext ω
    have hnil := hF_eval [] ω
    have hsw : shiftWeight weight [] = weight := by
      funext e ω'; simp [shiftWeight, shiftEdge]
    rw [hsw] at hnil
    simpa [shiftEdge] using hnil
  rw [h1, h2,
    ← Measure.map_map hF_meas (measurable_pi_lambda _ fun e => (hdist _).1),
    ← Measure.map_map hF_meas (measurable_pi_lambda _ fun e => (hdist _).1)]
  congr 1
  have hmap1 := map_restrict_eq_pi hind hdist
    (fun e : edgesUpTo d n => shiftEdge w e.1)
    (fun e1 e2 h => Subtype.ext (shiftEdge_injective w h))
  have hmap2 := map_restrict_eq_pi hind hdist
    (fun e : edgesUpTo d n => e.1) Subtype.val_injective
  rw [hmap1, hmap2]

private lemma block_indepFun {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ) (hw : ∀ e, Measurable (weight e))
    {S T : Finset (Edge d)} (hST : Disjoint S T)
    {F : (S → ℝ) → ℝ} (hF : Measurable F)
    {G : (T → ℝ) → ℝ} (hG : Measurable G) :
    IndepFun (fun ω => F (fun e : S => weight e.1 ω))
      (fun ω => G (fun e : T => weight e.1 ω)) μ :=
  (hind.indepFun_finset S T hST hw).comp hF hG

private lemma block_measure_biInter {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ) (hw : ∀ e, Measurable (weight e))
    {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (S : ι → Finset (Edge d)) (hdisj : PairwiseDisjoint (A : Set ι) S)
    (F : ∀ i, (S i → ℝ) → ℝ) (hF : ∀ i ∈ A, Measurable (F i))
    (B : ι → Set ℝ) (hB : ∀ i ∈ A, MeasurableSet (B i)) :
    μ (⋂ i ∈ A, {ω | F i (fun e : S i => weight e.1 ω) ∈ B i}) =
      ∏ i ∈ A, μ {ω | F i (fun e : S i => weight e.1 ω) ∈ B i} := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hdisj_t : PairwiseDisjoint (t : Set ι) S := hdisj.subset (by simp)
    have hdisj_at : Disjoint (S a) (t.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (fun h => hat (h ▸ hi))
    classical
    let G : (t.biUnion S → ℝ) → ℝ := fun u =>
      if ∀ i (hi : i ∈ t),
          F i (fun e : S i => u ⟨e.1, Finset.mem_biUnion.mpr ⟨i, hi, e.2⟩⟩) ∈ B i
      then 1 else 0
    have hG_meas : Measurable G := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have hset : {u : t.biUnion S → ℝ | ∀ i (hi : i ∈ t),
          F i (fun e : S i => u ⟨e.1, Finset.mem_biUnion.mpr ⟨i, hi, e.2⟩⟩) ∈ B i} =
          ⋂ i ∈ t.attach, (fun u : t.biUnion S → ℝ =>
            F i.1 (fun e : S i.1 => u ⟨e.1, Finset.mem_biUnion.mpr ⟨i.1, i.2, e.2⟩⟩)) ⁻¹' B i.1 := by
        ext u
        simp only [mem_ofPred_eq, mem_iInter, mem_preimage, Subtype.forall, Finset.mem_attach,
          forall_true_left]
      rw [hset]
      refine Finset.measurableSet_biInter t.attach fun i _ => ?_
      exact (hF i.1 (Finset.mem_insert_of_mem i.2)).comp
        (measurable_pi_lambda _ fun e => measurable_pi_apply _) (hB i.1 (Finset.mem_insert_of_mem i.2))
    have hind_at := block_indepFun hind hw hdisj_at
      (hF a (Finset.mem_insert_self a t)) hG_meas
    have hpre_t : (fun ω => G (fun e : t.biUnion S => weight e.1 ω)) ⁻¹' ({1} : Set ℝ) =
        ⋂ i ∈ t, {ω | F i (fun e : S i => weight e.1 ω) ∈ B i} := by
      ext ω
      simp [G]
    rw [Finset.set_biInter_insert, Finset.prod_insert hat, ← hpre_t]
    have hmul := hind_at.measure_inter_preimage_eq_mul (B a) {1}
      (hB a (Finset.mem_insert_self a t)) (measurableSet_singleton 1)
    change μ ((fun ω => F a (fun e : S a => weight e.1 ω)) ⁻¹' B a ∩
      (fun ω => G (fun e : t.biUnion S => weight e.1 ω)) ⁻¹' {1}) = _
    rw [hmul, hpre_t, ih hdisj_t (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      (fun i hi => hB i (Finset.mem_insert_of_mem hi))]
    rfl

private lemma block_integrable_and_integral_prod {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ) (hw : ∀ e, Measurable (weight e))
    {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (S : ι → Finset (Edge d)) (hdisj : PairwiseDisjoint (A : Set ι) S)
    (G : ∀ i, (S i → ℝ) → ℝ) (hG : ∀ i ∈ A, Measurable (G i))
    (hint : ∀ i ∈ A, Integrable (fun ω => G i (fun e : S i => weight e.1 ω)) μ) :
    Integrable (fun ω => ∏ i ∈ A, G i (fun e : S i => weight e.1 ω)) μ ∧
      ∫ ω, (∏ i ∈ A, G i (fun e : S i => weight e.1 ω)) ∂μ =
        ∏ i ∈ A, ∫ ω, G i (fun e : S i => weight e.1 ω) ∂μ := by
  induction A using Finset.induction_on with
  | empty =>
    simp
  | @insert a t hat ih =>
    have hdisj_t : PairwiseDisjoint (t : Set ι) S := hdisj.subset (by simp)
    obtain ⟨hint_t, hval_t⟩ := ih hdisj_t
      (fun i hi => hG i (Finset.mem_insert_of_mem hi))
      (fun i hi => hint i (Finset.mem_insert_of_mem hi))
    have hdisj_at : Disjoint (S a) (t.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi)
        (fun h => hat (h ▸ hi))
    let H : (t.biUnion S → ℝ) → ℝ := fun u =>
      ∏ i ∈ t.attach, G i.1 (fun e : S i.1 => u ⟨e.1, Finset.mem_biUnion.mpr ⟨i.1, i.2, e.2⟩⟩)
    have hH_meas : Measurable H := by
      refine Finset.measurable_prod _ fun i _ => ?_
      exact (hG i.1 (Finset.mem_insert_of_mem i.2)).comp
        (measurable_pi_lambda _ fun e => measurable_pi_apply _)
    have hH_eval : (fun ω => H (fun e : t.biUnion S => weight e.1 ω)) =
        fun ω => ∏ i ∈ t, G i (fun e : S i => weight e.1 ω) := by
      funext ω
      simp only [H]
      exact Finset.prod_attach t fun i => G i (fun e : S i => weight e.1 ω)
    have hind_at := block_indepFun hind hw hdisj_at
      (hG a (Finset.mem_insert_self a t)) hH_meas
    rw [hH_eval] at hind_at
    have hprod_eq : (fun ω => ∏ i ∈ insert a t, G i (fun e : S i => weight e.1 ω)) =
        fun ω => G a (fun e : S a => weight e.1 ω) * ∏ i ∈ t, G i (fun e : S i => weight e.1 ω) := by
      funext ω
      exact Finset.prod_insert hat
    rw [hprod_eq]
    have ha_int := hint a (Finset.mem_insert_self a t)
    refine ⟨hind_at.integrable_mul ha_int hint_t, ?_⟩
    rw [hind_at.integral_fun_mul_eq_mul_integral ha_int.aestronglyMeasurable hint_t.aestronglyMeasurable,
      hval_t, Finset.prod_insert hat]

/-! ## Section 4: The case d = 1 -/

private lemma rootedTrees_one (n : ℕ) : rootedTrees 1 n = {spineTree (0 : Fin 1) n} := by
  ext T
  rw [Finset.mem_singleton]
  constructor
  · intro hT
    obtain ⟨hcard, hR⟩ := mem_rootedTrees_iff.mp hT
    have hsub : T ⊆ spineTree (0 : Fin 1) n := by
      intro e he
      have hlen : e.val.length ≤ n := (length_le_card_of_rooted hR he).trans hcard.le
      have hpos : 0 < e.val.length := List.length_pos_iff.mpr e.2
      unfold spineTree
      refine Finset.mem_image.mpr ⟨e.val.length - 1, Finset.mem_range.mpr (by omega), ?_⟩
      apply Subtype.ext
      apply List.ext_getElem
      · simp [spineEdge]; omega
      · intro i h1 h2
        exact Subsingleton.elim _ _
    have hcard_spine : (spineTree (0 : Fin 1) n).card = n :=
      (mem_rootedTrees_iff.mp (spineTree_mem_rootedTrees (0 : Fin 1) n)).1
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · rintro rfl
    exact spineTree_mem_rootedTrees (0 : Fin 1) n

private lemma minWeight_d1 {Ω : Type*} (weight : Edge 1 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    minWeight weight n ω = ∑ k : Fin n, weight (spineEdge (0 : Fin 1) k.1) ω := by
  unfold minWeight
  have hne : (rootedTrees 1 n).Nonempty := by rw [rootedTrees_one]; simp
  rw [dif_pos hne]
  simp only [rootedTrees_one, Finset.inf'_singleton, spineTree]
  rw [Finset.sum_image (fun _ _ _ _ h => spineEdge_injective (0 : Fin 1) h),
    ← Fin.sum_univ_eq_sum_range]

private lemma rateRealD1_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ rateRealD1 x := by
  unfold rateRealD1
  have := Real.log_le_sub_one_of_pos hx
  linarith

private lemma rateRealD1_one : rateRealD1 1 = 0 := by
  simp [rateRealD1]

private lemma rateRealD1_pos {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : 0 < rateRealD1 x := by
  unfold rateRealD1
  have hlog_ne : Real.log x ≠ 0 := fun h => hne (by rw [← Real.exp_log hx, h, Real.exp_zero])
  have h1 := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hx] at h1
  linarith

private lemma rateRealD1_continuousOn : ContinuousOn rateRealD1 (Ioi 0) := by
  unfold rateRealD1
  exact ((continuousOn_id.sub continuousOn_const).sub
    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx))

private lemma rateRealD1_tendsto_zero : Tendsto rateRealD1 (𝓝[>] 0) atTop := by
  unfold rateRealD1
  have h1 : Tendsto (fun x : ℝ => x - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    have h0 : Tendsto (fun x : ℝ => x - 1) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) - 1)) :=
      tendsto_id.sub tendsto_const_nhds
    simpa using h0.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hsum := h2.atTop_add h1
  refine hsum.congr fun x => by ring

private lemma rateRealD1_tendsto_atTop : Tendsto rateRealD1 atTop atTop := by
  unfold rateRealD1
  have hlog : ∀ x : ℝ, 0 < x → Real.log x ≤ x / 2 + Real.log 2 := by
    intro x hx
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x / 2 by positivity)
    rw [Real.log_div hx.ne' (by norm_num)] at h1
    linarith
  refine Filter.tendsto_atTop_mono' atTop
    (f₁ := fun x : ℝ => x / 2 - 1 - Real.log 2) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    linarith [hlog x hx]
  · exact ((tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).atTop_add
      tendsto_const_nhds).atTop_add tendsto_const_nhds

private lemma d1_mgf_spine {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {weight : Edge 1 → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / ((1 : ℕ) : ℝ)))
    {t : ℝ} (ht : t < 1) (n : ℕ) :
    Integrable (fun ω => Real.exp (t * minWeight weight n ω)) μ ∧
      ∫ ω, Real.exp (t * minWeight weight n ω) ∂μ = (1 / (1 - t)) ^ n := by
  have hdist1 : ∀ e, Measure.map (weight e) μ = expMeasure 1 := fun e => by
    simpa using (hdist e).2
  have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun k : Fin n => ({spineEdge (0 : Fin 1) k.1} : Finset (Edge 1))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_singleton]
    intro h
    exact hij (Fin.ext (spineEdge_injective (0 : Fin 1) h))
  let G : ∀ k : Fin n, (({spineEdge (0 : Fin 1) k.1} : Finset (Edge 1)) → ℝ) → ℝ :=
    fun k u => Real.exp (t * u ⟨spineEdge (0 : Fin 1) k.1, Finset.mem_singleton_self _⟩)
  have hG_meas : ∀ k ∈ (Finset.univ : Finset (Fin n)), Measurable (G k) := fun k _ => by
    unfold G
    exact (measurable_const.mul (measurable_pi_apply _)).exp
  have hG_int : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω => G k (fun e => weight e.1 ω)) μ := by
    intro k _
    have hmap := hdist1 (spineEdge (0 : Fin 1) k.1)
    have hint := integrable_exp_mul_expMeasure zero_lt_one ht
    rw [← hmap] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable (hdist _).1.aemeasurable).mp hint
  have hprod := block_integrable_and_integral_prod hind (fun e => (hdist e).1)
    (Finset.univ : Finset (Fin n))
    (fun k : Fin n => ({spineEdge (0 : Fin 1) k.1} : Finset (Edge 1)))
    hdisj G hG_meas hG_int
  have heq_fn : (fun ω => Real.exp (t * minWeight weight n ω)) =
      fun ω => ∏ k : Fin n, G k (fun e => weight e.1 ω) := by
    funext ω
    rw [minWeight_d1, Finset.mul_sum, Real.exp_sum]
  rw [heq_fn]
  refine ⟨hprod.1, ?_⟩
  rw [hprod.2]
  have heach : ∀ k : Fin n, ∫ ω, G k (fun e => weight e.1 ω) ∂μ = 1 / (1 - t) := by
    intro k
    change ∫ ω, Real.exp (t * weight (spineEdge (0 : Fin 1) k.1) ω) ∂μ = 1 / (1 - t)
    rw [← integral_map (hdist _).1.aemeasurable (by fun_prop : Measurable (fun x : ℝ => Real.exp (t * x))).aestronglyMeasurable,
      hdist1, integral_exp_mul_expMeasure zero_lt_one ht]
  simp [heach]

private lemma d1_chernoff_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {weight : Edge 1 → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / ((1 : ℕ) : ℝ)))
    {x : ℝ} (hx : 1 < x) (n : ℕ) (hn : 1 ≤ n) :
    μ (minAverage weight n ⁻¹' Ici x) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x))) := by
  let t : ℝ := 1 - 1 / x
  have ht_pos : 0 < t := by
    have : 1 / x < 1 := (div_lt_one (by linarith)).mpr hx
    linarith
  have ht_lt1 : t < 1 := by
    have : 0 < 1 / x := one_div_pos.mpr (by linarith)
    linarith
  obtain ⟨hint, hmgf⟩ := d1_mgf_spine hind hdist ht_lt1 n
  have hsub : minAverage weight n ⁻¹' Ici x ⊆
      {ω | Real.exp (t * ((n : ℝ) * x)) ≤ Real.exp (t * minWeight weight n ω)} := by
    intro ω hω
    simp only [mem_preimage, mem_Ici, minAverage_eq_minWeight_div zero_lt_one weight hn ω] at hω
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw : (n : ℝ) * x ≤ minWeight weight n ω := by
      rwa [le_div_iff₀ hn', mul_comm] at hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw ht_pos.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos (t * minWeight weight n ω)).le) hint
    (Real.exp (t * ((n : ℝ) * x)))
  have hle_real : (μ (minAverage weight n ⁻¹' Ici x)).toReal ≤
      Real.exp ((n : ℝ) * (-rateRealD1 x)) := by
    have h1 : (μ (minAverage weight n ⁻¹' Ici x)).toReal ≤
        (μ {ω | Real.exp (t * ((n : ℝ) * x)) ≤ Real.exp (t * minWeight weight n ω)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    have h2 : (μ {ω | Real.exp (t * ((n : ℝ) * x)) ≤ Real.exp (t * minWeight weight n ω)}).toReal ≤
        (∫ ω, Real.exp (t * minWeight weight n ω) ∂μ) / Real.exp (t * ((n : ℝ) * x)) := by
      rw [le_div_iff₀' (Real.exp_pos _)]
      simpa [Measure.real] using hmarkov
    refine (h1.trans h2).trans_eq ?_
    rw [hmgf]
    have h1mt : 1 - t = 1 / x := by ring
    rw [h1mt, one_div_one_div]
    have hpow : x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hpow, ← Real.exp_sub]
    congr 1
    unfold rateRealD1
    have htx : t * ((n : ℝ) * x) = (n : ℝ) * (x - 1) := by
      simp only [t]
      field_simp [(by linarith : x ≠ 0)]
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hle_real

private lemma d1_chernoff_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {weight : Edge 1 → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / ((1 : ℕ) : ℝ)))
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℕ) (hn : 1 ≤ n) :
    μ (minAverage weight n ⁻¹' Iic x) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x))) := by
  let t : ℝ := 1 - 1 / x
  have ht_neg : t < 0 := by
    have : 1 < 1 / x := (one_lt_div hx0).mpr hx1
    linarith
  have ht_lt1 : t < 1 := by linarith
  obtain ⟨hint, hmgf⟩ := d1_mgf_spine hind hdist ht_lt1 n
  have hsub : minAverage weight n ⁻¹' Iic x ⊆
      {ω | Real.exp (t * ((n : ℝ) * x)) ≤ Real.exp (t * minWeight weight n ω)} := by
    intro ω hω
    simp only [mem_preimage, mem_Iic, minAverage_eq_minWeight_div zero_lt_one weight hn ω] at hω
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw : minWeight weight n ω ≤ (n : ℝ) * x := by
      rwa [div_le_iff₀ hn', mul_comm] at hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hw ht_neg.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos (t * minWeight weight n ω)).le) hint
    (Real.exp (t * ((n : ℝ) * x)))
  have hle_real : (μ (minAverage weight n ⁻¹' Iic x)).toReal ≤
      Real.exp ((n : ℝ) * (-rateRealD1 x)) := by
    have h1 : (μ (minAverage weight n ⁻¹' Iic x)).toReal ≤
        (μ {ω | Real.exp (t * ((n : ℝ) * x)) ≤ Real.exp (t * minWeight weight n ω)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    have h2 : (μ {ω | Real.exp (t * ((n : ℝ) * x)) ≤ Real.exp (t * minWeight weight n ω)}).toReal ≤
        (∫ ω, Real.exp (t * minWeight weight n ω) ∂μ) / Real.exp (t * ((n : ℝ) * x)) := by
      rw [le_div_iff₀' (Real.exp_pos _)]
      simpa [Measure.real] using hmarkov
    refine (h1.trans h2).trans_eq ?_
    rw [hmgf]
    have h1mt : 1 - t = 1 / x := by ring
    rw [h1mt, one_div_one_div]
    have hpow : x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
      rw [Real.exp_nat_mul, Real.exp_log hx0]
    rw [hpow, ← Real.exp_sub]
    congr 1
    unfold rateRealD1
    have htx : t * ((n : ℝ) * x) = (n : ℝ) * (x - 1) := by
      simp only [t]
      field_simp [hx0.ne']
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hle_real

private lemma map_pi_scale_expMeasure {n : ℕ} {x : ℝ} (hx : 0 < x) :
    Measure.map (fun u : Fin n → ℝ => fun i => x * u i)
      (Measure.pi fun _ : Fin n => expMeasure 1) =
      Measure.pi fun _ : Fin n => expMeasure (1 / x) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 / x)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hx)
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hmeas : Measurable (fun u : Fin n → ℝ => fun i => x * u i) :=
    measurable_pi_lambda _ fun i => measurable_const.mul (measurable_pi_apply i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun u : Fin n → ℝ => fun i => x * u i) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (fun t : ℝ => x * t) ⁻¹' s i) := by
    ext u; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← map_mul_expMeasure_one hx, Measure.map_apply (measurable_const_mul x) (hs i)]

private lemma chebyshev_sum_expMeasure_one {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => expMeasure 1)
      {u : Fin n → ℝ | (n : ℝ) * δ ≤ |(∑ i : Fin n, u i) - (n : ℝ)|} ≤
      ENNReal.ofReal (1 / ((n : ℝ) * δ ^ 2)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let ν : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => expMeasure 1
  have : IsProbabilityMeasure ν := inferInstance
  have hind : iIndepFun (fun i : Fin n => fun u : Fin n → ℝ => u i) ν :=
    iIndepFun_pi fun _ => aemeasurable_id
  have hmap_i : ∀ i : Fin n, Measure.map (fun u : Fin n → ℝ => u i) ν = expMeasure 1 := fun i =>
    (measurePreserving_eval (fun _ : Fin n => expMeasure 1) i).map_eq
  have hint_u1 : ∀ i : Fin n, Integrable (fun u : Fin n → ℝ => u i) ν := by
    intro i
    have h1 := integrable_pow_expMeasure zero_lt_one 1
    rw [← hmap_i i] at h1
    have := (integrable_map_measure h1.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp h1
    simpa [Function.comp_def] using this
  have hint_u2 : ∀ i : Fin n, Integrable (fun u : Fin n → ℝ => (u i) ^ 2) ν := by
    intro i
    have h2 := integrable_pow_expMeasure zero_lt_one 2
    rw [← hmap_i i] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable (measurable_pi_apply i).aemeasurable).mp h2
  have hint_c : ∀ i : Fin n, Integrable (fun u : Fin n → ℝ => u i - 1) ν := fun i =>
    (hint_u1 i).sub (integrable_const 1)
  have hint_c2 : ∀ i : Fin n, Integrable (fun u : Fin n → ℝ => (u i - 1) ^ 2) ν := by
    intro i
    have heq : (fun u : Fin n → ℝ => (u i - 1) ^ 2) =
        fun u => (u i) ^ 2 - 2 * u i + 1 := by funext u; ring
    rw [heq]
    exact ((hint_u2 i).sub ((hint_u1 i).const_mul 2)).add (integrable_const 1)
  have hmean_u1 : ∀ i : Fin n, ∫ u, u i ∂ν = 1 := by
    intro i
    change ∫ u, id (u i) ∂ν = 1
    rw [← integral_map (measurable_pi_apply i).aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable,
      hmap_i i, show (∫ x : ℝ, id x ∂expMeasure 1) = ∫ x : ℝ, x ∂expMeasure 1 from rfl,
      integral_id_expMeasure zero_lt_one]
    norm_num
  have hmean_c : ∀ i : Fin n, ∫ u, (u i - 1) ∂ν = 0 := by
    intro i
    rw [integral_sub (hint_u1 i) (integrable_const 1), integral_const, probReal_univ, one_smul,
      hmean_u1 i]
    norm_num
  have hvar_c : ∀ i : Fin n, ∫ u, (u i - 1) ^ 2 ∂ν = 1 := by
    intro i
    have heq : (fun u : Fin n → ℝ => (u i - 1) ^ 2) =
        fun u => ((u i) ^ 2 - 2 * u i) + 1 := by funext u; ring
    have hint_sub : Integrable (fun u : Fin n → ℝ => (u i) ^ 2 - 2 * u i) ν :=
      (hint_u2 i).sub ((hint_u1 i).const_mul 2)
    rw [heq, integral_add hint_sub (integrable_const 1),
      integral_sub (hint_u2 i) ((hint_u1 i).const_mul 2), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    have hv2 : ∫ u, (u i) ^ 2 ∂ν = 2 := by
      have hmap2 := integral_map (μ := ν) (φ := fun u : Fin n → ℝ => u i) (f := fun x : ℝ => x ^ 2)
        (measurable_pi_apply i).aemeasurable
        (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable
      rw [← hmap2, hmap_i i, integral_sq_expMeasure zero_lt_one]
      norm_num
    linarith [hmean_u1 i]
  have hcross : ∀ i j : Fin n, i ≠ j →
      Integrable (fun u : Fin n → ℝ => (u i - 1) * (u j - 1)) ν ∧
      ∫ u, (u i - 1) * (u j - 1) ∂ν = 0 := by
    intro i j hij
    have hind_ij : IndepFun (fun u : Fin n → ℝ => u i - 1) (fun u : Fin n → ℝ => u j - 1) ν :=
      (hind.indepFun hij).comp (measurable_id.sub_const 1) (measurable_id.sub_const 1)
    refine ⟨hind_ij.integrable_mul (hint_c i) (hint_c j), ?_⟩
    rw [hind_ij.integral_fun_mul_eq_mul_integral
      (hint_c i).aestronglyMeasurable (hint_c j).aestronglyMeasurable, hmean_c i, zero_mul]
  have hint_prod : ∀ i j : Fin n, Integrable (fun u : Fin n → ℝ => (u i - 1) * (u j - 1)) ν := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa [sq] using hint_c2 i
    · exact (hcross i j hij).1
  have hsq_eq : (fun u : Fin n → ℝ => ((∑ i : Fin n, u i) - (n : ℝ)) ^ 2) =
      fun u => ∑ i : Fin n, ∑ j : Fin n, (u i - 1) * (u j - 1) := by
    funext u
    have hsum_sub : (∑ i : Fin n, u i) - (n : ℝ) = ∑ i : Fin n, (u i - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [hsum_sub, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  have hint_sq : Integrable (fun u : Fin n → ℝ => ((∑ i : Fin n, u i) - (n : ℝ)) ^ 2) ν := by
    rw [hsq_eq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_prod i j
  have hE_sq : ∫ u, ((∑ i : Fin n, u i) - (n : ℝ)) ^ 2 ∂ν = (n : ℝ) := by
    rw [hsq_eq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_prod i j]
    have hinner : ∀ i : Fin n, ∫ u, (∑ j : Fin n, (u i - 1) * (u j - 1)) ∂ν = 1 := by
      intro i
      rw [integral_finsetSum _ fun j _ => hint_prod i j]
      rw [Finset.sum_eq_single i]
      · simpa [sq] using hvar_c i
      · intro j _ hji
        exact (hcross i j hji.symm).2
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp [hinner]
  have hsub : {u : Fin n → ℝ | (n : ℝ) * δ ≤ |(∑ i : Fin n, u i) - (n : ℝ)|} ⊆
      {u : Fin n → ℝ | ((n : ℝ) * δ) ^ 2 ≤ ((∑ i : Fin n, u i) - (n : ℝ)) ^ 2} := by
    intro u hu
    simp only [mem_ofPred_eq] at hu ⊢
    have h1 := pow_le_pow_left₀ (by positivity) hu 2
    rwa [sq_abs] at h1
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun u => sq_nonneg _) hint_sq (((n : ℝ) * δ) ^ 2)
  have hle_real : (ν {u : Fin n → ℝ | (n : ℝ) * δ ≤ |(∑ i : Fin n, u i) - (n : ℝ)|}).toReal ≤
      1 / ((n : ℝ) * δ ^ 2) := by
    have h1 := ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)
    have hpos : 0 < ((n : ℝ) * δ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have h2 : (ν {u : Fin n → ℝ | ((n : ℝ) * δ) ^ 2 ≤ ((∑ i : Fin n, u i) - (n : ℝ)) ^ 2}).toReal ≤
        (n : ℝ) / ((n : ℝ) * δ) ^ 2 := by
      rw [le_div_iff₀' hpos]
      calc ((n : ℝ) * δ) ^ 2 *
            (ν {u : Fin n → ℝ | ((n : ℝ) * δ) ^ 2 ≤ ((∑ i : Fin n, u i) - (n : ℝ)) ^ 2}).toReal
          ≤ ∫ u, ((∑ i : Fin n, u i) - (n : ℝ)) ^ 2 ∂ν := by simpa [Measure.real] using hmarkov
        _ = (n : ℝ) := hE_sq
    refine (h1.trans h2).trans_eq ?_
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn', hδ.ne']
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal hle_real

private lemma d1_local_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {weight : Edge 1 → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / ((1 : ℕ) : ℝ)))
    {x : ℝ} (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    ((-(rateRealD1 x) : ℝ) : EReal) ≤
      liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε)))) atTop := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expMeasure (1 / x)) :=
    isProbabilityMeasure_expMeasure (one_div_pos.mpr hx)
  refine le_liminf_scaledLog_of_eventually_exp (fun _ => measure_ne_top μ _) fun η hη => ?_
  let δ : ℝ := min ε (η / (2 * (|1 / x - 1| + 1)))
  have hδpos : 0 < δ := lt_min hε (div_pos hη (by positivity))
  have hδleε : δ ≤ ε := min_le_left _ _
  have hδmul : |1 / x - 1| * δ ≤ η / 2 := by
    have h1 : δ ≤ η / (2 * (|1 / x - 1| + 1)) := min_le_right _ _
    have hden : 0 < |1 / x - 1| + 1 := by positivity
    calc |1 / x - 1| * δ
        ≤ |1 / x - 1| * (η / (2 * (|1 / x - 1| + 1))) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (|1 / x - 1| / (|1 / x - 1| + 1)) * (η / 2) := by
          field_simp [hden.ne']
      _ ≤ 1 * (η / 2) := by
          gcongr
          rw [div_le_one hden]
          linarith
      _ = η / 2 := one_mul _
  have hN_half : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) * (δ / x) ^ 2) ≤ 1 / 2 := by
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * (δ / x) ^ 2)) atTop (𝓝 0) := by
      have : (fun n : ℕ => 1 / ((n : ℝ) * (δ / x) ^ 2)) =
          fun n : ℕ => (1 / (δ / x) ^ 2) / (n : ℝ) := by funext n; ring
      rw [this]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hN_exp : ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (-(η / 2))) ≤ 1 / 2 := by
    have hlim : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (-(η / 2)))) atTop (𝓝 0) := by
      have hbot : Tendsto (fun n : ℕ => (n : ℝ) * (-(η / 2))) atTop atBot :=
        Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp hbot
    exact hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop 1, hN_half, hN_exp] with n hn hhalf hexp
  have hmap_n : Measure.map (fun ω (k : Fin n) => weight (spineEdge (0 : Fin 1) k.1) ω) μ =
      Measure.pi fun _ : Fin n => expMeasure 1 := by
    have h := map_restrict_eq_pi hind hdist (fun k : Fin n => spineEdge (0 : Fin 1) k.1)
      (fun i j hij => Fin.ext (spineEdge_injective (0 : Fin 1) hij))
    simpa using h
  let A : Set (Fin n → ℝ) := {u | (n : ℝ) * (x - δ) < ∑ i : Fin n, u i ∧
    ∑ i : Fin n, u i < (n : ℝ) * (x + δ)}
  have hA_meas : MeasurableSet A := by
    have hsum_meas : Measurable (fun u : Fin n → ℝ => ∑ i : Fin n, u i) :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    exact (measurableSet_lt measurable_const hsum_meas).inter
      (measurableSet_lt hsum_meas measurable_const)
  have hpre_sub : (fun ω (k : Fin n) => weight (spineEdge (0 : Fin 1) k.1) ω) ⁻¹' A ⊆
      minAverage weight n ⁻¹' Ioo (x - ε) (x + ε) := by
    intro ω hω
    simp only [A, mem_preimage, mem_ofPred_eq] at hω
    simp only [mem_preimage, mem_Ioo, minAverage_eq_minWeight_div zero_lt_one weight hn ω,
      minWeight_d1]
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · rw [lt_div_iff₀ hn']
      nlinarith [hω.1, hδleε]
    · rw [div_lt_iff₀ hn']
      nlinarith [hω.2, hδleε]
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (x * Real.exp ((1 / x - 1) * u))
  have hf_meas : Measurable f := by unfold f; fun_prop
  have hdens : Measure.pi (fun _ : Fin n => expMeasure 1) =
      (Measure.pi fun _ : Fin n => expMeasure (1 / x)).withDensity
        (fun u => ∏ i : Fin n, f (u i)) := by
    have hprob : IsProbabilityMeasure ((expMeasure (1 / x)).withDensity f) := by
      rw [← expMeasure_one_eq_withDensity hx]
      infer_instance
    rw [← pi_withDensity_fin (expMeasure (1 / x)) hf_meas hprob]
    congr 1
    funext _
    exact expMeasure_one_eq_withDensity hx
  have hlower_A : ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x - η / 2))) *
      (Measure.pi fun _ : Fin n => expMeasure (1 / x)) A ≤
      (Measure.pi fun _ : Fin n => expMeasure 1) A := by
    rw [hdens, withDensity_apply _ hA_meas]
    calc ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x - η / 2))) *
          (Measure.pi fun _ : Fin n => expMeasure (1 / x)) A
        = ∫⁻ _u in A, ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x - η / 2)))
            ∂(Measure.pi fun _ : Fin n => expMeasure (1 / x)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ u in A, (∏ i : Fin n, f (u i))
            ∂(Measure.pi fun _ : Fin n => expMeasure (1 / x)) := by
          refine setLIntegral_mono' hA_meas fun u hu => ?_
          have hprod : ∏ i : Fin n, f (u i) =
              ENNReal.ofReal (x ^ n * Real.exp ((1 / x - 1) * ∑ i : Fin n, u i)) := by
            simp only [f]
            rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
            congr 1
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_sum, ← Finset.mul_sum]
          rw [hprod]
          apply ENNReal.ofReal_le_ofReal
          have hxpow : x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
            rw [Real.exp_nat_mul, Real.exp_log hx]
          rw [hxpow, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have habs : |(∑ i : Fin n, u i) - (n : ℝ) * x| ≤ (n : ℝ) * δ := by
            rw [abs_le]
            constructor <;> linarith [hu.1, hu.2]
          have hdiff : |(1 / x - 1) * ((∑ i : Fin n, u i) - (n : ℝ) * x)| ≤
              (n : ℝ) * (η / 2) := by
            rw [abs_mul]
            calc |1 / x - 1| * |(∑ i : Fin n, u i) - (n : ℝ) * x|
                ≤ |1 / x - 1| * ((n : ℝ) * δ) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
              _ = (n : ℝ) * (|1 / x - 1| * δ) := by ring
              _ ≤ (n : ℝ) * (η / 2) := mul_le_mul_of_nonneg_left hδmul (Nat.cast_nonneg n)
          have hlow := neg_le_of_abs_le hdiff
          have hbase : (1 / x - 1) * ((n : ℝ) * x) = (n : ℝ) * (1 - x) := by
            field_simp [hx.ne']
          unfold rateRealD1
          linarith
  have hnu_x_A : ENNReal.ofReal (1 / 2) ≤ (Measure.pi fun _ : Fin n => expMeasure (1 / x)) A := by
    rw [← map_pi_scale_expMeasure hx]
    have hmeas_sc : Measurable (fun u : Fin n → ℝ => fun i => x * u i) :=
      measurable_pi_lambda _ fun i => measurable_const.mul (measurable_pi_apply i)
    rw [Measure.map_apply hmeas_sc hA_meas]
    let B : Set (Fin n → ℝ) := {u | (n : ℝ) * (δ / x) ≤ |(∑ i : Fin n, u i) - (n : ℝ)|}
    have hcompl : Bᶜ ⊆ (fun u : Fin n → ℝ => fun i => x * u i) ⁻¹' A := by
      intro u hu
      simp only [B, mem_compl_iff, mem_ofPred_eq, not_le, abs_lt] at hu
      simp only [A, mem_preimage, mem_ofPred_eq, ← Finset.mul_sum]
      have hmul1 : (n : ℝ) * (δ / x) * x = (n : ℝ) * δ := by field_simp [hx.ne']
      constructor
      · have := mul_lt_mul_of_pos_left hu.1 hx
        nlinarith [hmul1]
      · have := mul_lt_mul_of_pos_left hu.2 hx
        nlinarith [hmul1]
    have hB_meas : MeasurableSet B := by
      have hsum_meas : Measurable (fun u : Fin n → ℝ => ∑ i : Fin n, u i) :=
        Finset.measurable_sum _ fun i _ => measurable_pi_apply i
      exact measurableSet_le measurable_const (hsum_meas.sub measurable_const).abs
    have hcheb := (chebyshev_sum_expMeasure_one hn (div_pos hδpos hx)).trans
      (ENNReal.ofReal_le_ofReal hhalf)
    have hprob_Bc : ENNReal.ofReal (1 / 2) ≤ (Measure.pi fun _ : Fin n => expMeasure 1) Bᶜ := by
      rw [prob_compl_eq_one_sub hB_meas]
      calc ENNReal.ofReal (1 / 2)
          = 1 - ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
            norm_num
        _ ≤ 1 - (Measure.pi fun _ : Fin n => expMeasure 1) B := tsub_le_tsub_left hcheb 1
    exact hprob_Bc.trans (measure_mono hcompl)
  calc ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x - η)))
      = ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x - η / 2))) *
          ENNReal.ofReal (Real.exp ((n : ℝ) * (-(η / 2)))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x - η / 2))) * ENNReal.ofReal (1 / 2) :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp) zero_le
    _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (-rateRealD1 x - η / 2))) *
          (Measure.pi fun _ : Fin n => expMeasure (1 / x)) A :=
        mul_le_mul_of_nonneg_left hnu_x_A zero_le
    _ ≤ (Measure.pi fun _ : Fin n => expMeasure 1) A := hlower_A
    _ = μ ((fun ω (k : Fin n) => weight (spineEdge (0 : Fin 1) k.1) ω) ⁻¹' A) := by
        rw [← hmap_n, Measure.map_apply (measurable_pi_lambda _ fun k => (hdist _).1) hA_meas]
    _ ≤ μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε)) := measure_mono hpre_sub

private lemma main_d1 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (weight : Edge 1 → Ω → ℝ)
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / ((1 : ℕ) : ℝ))) :
    ∃ (I : ℝ → EReal) (c : ℝ), GoodRate I ∧ LargeDeviations μ (minAverage weight) I ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => minAverage weight n ω) atTop (nhds c)) := by
  refine ⟨unimodalRate rateRealD1, 1, ?_⟩
  refine ldp_and_as_of_unimodal zero_lt_one (fun n hn => ae_pos_minAverage zero_lt_one hdist hn)
    (fun _ hx => rateRealD1_nonneg hx) rateRealD1_one
    (fun _ hx => rateRealD1_pos hx.1 hx.2.ne) (fun _ hx => rateRealD1_pos (zero_lt_one.trans hx) hx.ne')
    rateRealD1_continuousOn rateRealD1_tendsto_zero rateRealD1_tendsto_atTop
    ?_ ?_ (fun _ hx _ hε => d1_local_lower hind hdist hx hε)
  · intro x hx
    refine limsup_scaledLog_le_of_eventually_exp fun ε hε => ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (d1_chernoff_lower hind hdist hx.1 hx.2 n hn).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · intro x hx
    refine limsup_scaledLog_le_of_eventually_exp fun ε hε => ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine (d1_chernoff_upper hind hdist hx n hn).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ## Section 5: The case d ≥ 2 -/

/-! ### 5A: Deterministic tree inequalities -/

private lemma minWeight_le_spine {d : ℕ} {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (i : Fin d) (n : ℕ) (ω : Ω) :
    minWeight weight n ω ≤ ∑ k : Fin n, weight (spineEdge i k.1) ω := by
  have hle := minWeight_le weight (spineTree_mem_rootedTrees i n) ω
  unfold spineTree at hle
  rw [Finset.sum_image (fun _ _ _ _ h => spineEdge_injective i h),
    ← Fin.sum_univ_eq_sum_range] at hle
  exact hle

private lemma insert_shift_mem_rootedTrees {d n : ℕ} (i : Fin d) {T : Finset (Edge d)}
    (hT : T ∈ rootedTrees d n) :
    insert (rootEdge i) (T.image (shiftEdge [i])) ∈ rootedTrees d (n + 1) := by
  obtain ⟨hcard, hR⟩ := mem_rootedTrees_iff.mp hT
  rw [mem_rootedTrees_iff]
  have hnotmem : rootEdge i ∉ T.image (shiftEdge [i]) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, _, hEq⟩
    have hlen := congrArg (fun x : Edge d => x.val.length) hEq
    simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
    have := List.length_pos_iff.mpr e.2
    omega
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ (shiftEdge_injective [i]), hcard]
  · intro e he hne
    rcases Finset.mem_insert.mp he with rfl | he'
    · simp [rootEdge] at hne
    · rcases Finset.mem_image.mp he' with ⟨u, hu, rfl⟩
      have hdl_eq : (shiftEdge [i] u).val.dropLast = i :: u.val.dropLast := by
        simp only [shiftEdge, List.cons_append, List.nil_append]
        exact List.dropLast_cons_of_ne_nil u.2
      by_cases hudl : u.val.dropLast = []
      · refine Finset.mem_insert.mpr (Or.inl ?_)
        apply Subtype.ext
        dsimp only
        rw [hdl_eq, hudl]
        rfl
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨u.val.dropLast, hudl⟩,
          hR u hu hudl, ?_⟩))
        apply Subtype.ext
        dsimp only
        rw [hdl_eq]
        rfl

private lemma minWeight_succ_le {d : ℕ} (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (i : Fin d) (n : ℕ) (ω : Ω) :
    minWeight weight (n + 1) ω ≤ weight (rootEdge i) ω + minWeight (shiftWeight weight [i]) n ω := by
  obtain ⟨T, hT, hEq⟩ := exists_minWeight_eq hd (shiftWeight weight [i]) n ω
  rw [hEq]
  have hnotmem : rootEdge i ∉ T.image (shiftEdge [i]) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, _, hEq'⟩
    have hlen := congrArg (fun x : Edge d => x.val.length) hEq'
    simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
    have := List.length_pos_iff.mpr e.2
    omega
  calc minWeight weight (n + 1) ω
      ≤ ∑ e ∈ insert (rootEdge i) (T.image (shiftEdge [i])), weight e ω :=
        minWeight_le weight (insert_shift_mem_rootedTrees i hT) ω
    _ = weight (rootEdge i) ω + ∑ e ∈ T.image (shiftEdge [i]), weight e ω :=
        Finset.sum_insert hnotmem
    _ = weight (rootEdge i) ω + ∑ e ∈ T, shiftWeight weight [i] e ω := by
        rw [Finset.sum_image (fun _ _ _ _ h => shiftEdge_injective [i] h)]
        rfl

private lemma minWeight_add_two_le {d : ℕ} (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    {i j : Fin d} (hij : i ≠ j) (m n : ℕ) (ω : Ω) :
    minWeight weight (m + n + 2) ω ≤
      weight (rootEdge i) ω + weight (rootEdge j) ω +
        minWeight (shiftWeight weight [i]) m ω + minWeight (shiftWeight weight [j]) n ω := by
  obtain ⟨T1, hT1, hEq1⟩ := exists_minWeight_eq hd (shiftWeight weight [i]) m ω
  obtain ⟨T2, hT2, hEq2⟩ := exists_minWeight_eq hd (shiftWeight weight [j]) n ω
  rw [hEq1, hEq2]
  let S1 := insert (rootEdge i) (T1.image (shiftEdge [i]))
  let S2 := insert (rootEdge j) (T2.image (shiftEdge [j]))
  have hS1 : S1 ∈ rootedTrees d (m + 1) := insert_shift_mem_rootedTrees i hT1
  have hS2 : S2 ∈ rootedTrees d (n + 1) := insert_shift_mem_rootedTrees j hT2
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hh1 : e.val.head e.2 = i := by
      rcases Finset.mem_insert.mp he1 with rfl | hm
      · rfl
      · rcases Finset.mem_image.mp hm with ⟨u, _, rfl⟩; rfl
    have hh2 : e.val.head e.2 = j := by
      rcases Finset.mem_insert.mp he2 with rfl | hm
      · rfl
      · rcases Finset.mem_image.mp hm with ⟨u, _, rfl⟩; rfl
    exact hij (hh1.symm.trans hh2)
  have hunion : S1 ∪ S2 ∈ rootedTrees d (m + n + 2) := by
    rw [mem_rootedTrees_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, (mem_rootedTrees_iff.mp hS1).1,
        (mem_rootedTrees_iff.mp hS2).1]
      omega
    · intro e he hne
      rcases Finset.mem_union.mp he with h1 | h2
      · exact Finset.mem_union_left _ ((mem_rootedTrees_iff.mp hS1).2 e h1 hne)
      · exact Finset.mem_union_right _ ((mem_rootedTrees_iff.mp hS2).2 e h2 hne)
  have hnm1 : rootEdge i ∉ T1.image (shiftEdge [i]) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, _, hEq'⟩
    have hlen := congrArg (fun x : Edge d => x.val.length) hEq'
    simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
    have := List.length_pos_iff.mpr e.2; omega
  have hnm2 : rootEdge j ∉ T2.image (shiftEdge [j]) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, _, hEq'⟩
    have hlen := congrArg (fun x : Edge d => x.val.length) hEq'
    simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
    have := List.length_pos_iff.mpr e.2; omega
  have hsum1 : ∑ e ∈ S1, weight e ω = weight (rootEdge i) ω + ∑ e ∈ T1, shiftWeight weight [i] e ω := by
    simp only [S1, Finset.sum_insert hnm1,
      Finset.sum_image (fun _ _ _ _ h => shiftEdge_injective [i] h)]
    rfl
  have hsum2 : ∑ e ∈ S2, weight e ω = weight (rootEdge j) ω + ∑ e ∈ T2, shiftWeight weight [j] e ω := by
    simp only [S2, Finset.sum_insert hnm2,
      Finset.sum_image (fun _ _ _ _ h => shiftEdge_injective [j] h)]
    rfl
  calc minWeight weight (m + n + 2) ω
      ≤ ∑ e ∈ S1 ∪ S2, weight e ω := minWeight_le weight hunion ω
    _ = (∑ e ∈ S1, weight e ω) + (∑ e ∈ S2, weight e ω) := Finset.sum_union hdisj
    _ = weight (rootEdge i) ω + weight (rootEdge j) ω +
          (∑ e ∈ T1, shiftWeight weight [i] e ω) + (∑ e ∈ T2, shiftWeight weight [j] e ω) := by
        rw [hsum1, hsum2]; ring

private lemma pathEdges_card {d : ℕ} (w : List (Fin d)) :
    (pathEdges w).card = w.length := by
  unfold pathEdges
  rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro k1 k2 h
  have hlen := congrArg (fun x : Edge d => x.val.length) h
  have hk1 : k1.1 < w.length := Finset.mem_range.mp k1.2
  have hk2 : k2.1 < w.length := Finset.mem_range.mp k2.2
  simp only [List.length_take] at hlen
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)] at hlen
  exact Subtype.ext (by omega)

private lemma pathEdges_rooted {d : ℕ} (w : List (Fin d)) : Rooted (pathEdges w) := by
  intro e he hne
  unfold pathEdges at he ⊢
  rcases Finset.mem_image.mp he with ⟨⟨kval, hk_mem⟩, _, rfl⟩
  have hk : kval < w.length := Finset.mem_range.mp hk_mem
  cases kval with
  | zero =>
    exfalso
    apply hne
    dsimp only
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega)]
    simp
  | succ m =>
    refine Finset.mem_image.mpr ⟨⟨m, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    dsimp only
    rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega),
      Nat.add_sub_cancel, List.take_take, Nat.min_eq_left (by omega)]

private lemma pathEdges_subset_edgesUpTo {d : ℕ} (w : List (Fin d)) :
    pathEdges w ⊆ edgesUpTo d w.length := by
  intro e he
  rw [mem_edgesUpTo_iff]
  unfold pathEdges at he
  rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
  simp [List.length_take]

private lemma minWeight_le_depth {d : ℕ} (hd : 0 < d) {Ω : Type*} (weight : Edge d → Ω → ℝ)
    (w : List (Fin d)) {n : ℕ} (hwn : w.length ≤ n) (ω : Ω) :
    minWeight weight n ω ≤
      (∑ e ∈ pathEdges w, weight e ω) + minWeight (shiftWeight weight w) (n - w.length) ω := by
  obtain ⟨T, hT, hEq⟩ := exists_minWeight_eq hd (shiftWeight weight w) (n - w.length) ω
  rw [hEq]
  have hdisj : Disjoint (pathEdges w) (T.image (shiftEdge w)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hle : e.val.length ≤ w.length := (mem_edgesUpTo_iff e).mp (pathEdges_subset_edgesUpTo w he1)
    rcases Finset.mem_image.mp he2 with ⟨u, _, rfl⟩
    have hpos : 0 < u.val.length := List.length_pos_iff.mpr u.2
    simp only [shiftEdge, List.length_append] at hle
    omega
  have hunion : pathEdges w ∪ T.image (shiftEdge w) ∈ rootedTrees d n := by
    rw [mem_rootedTrees_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, pathEdges_card,
        Finset.card_image_of_injective _ (shiftEdge_injective w), (mem_rootedTrees_iff.mp hT).1]
      omega
    · intro e he hne
      rcases Finset.mem_union.mp he with h1 | h2
      · exact Finset.mem_union_left _ (pathEdges_rooted w e h1 hne)
      · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
        have hdl_eq : (shiftEdge w u).val.dropLast = w ++ u.val.dropLast := by
          simp only [shiftEdge]
          exact List.dropLast_append_of_ne_nil u.2
        by_cases hudl : u.val.dropLast = []
        · refine Finset.mem_union_left _ ?_
          have hwl : 0 < w.length := by
            by_contra hw0
            push Not at hw0
            have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
            apply hne
            rw [hdl_eq, hwnil, hudl]
            rfl
          unfold pathEdges
          refine Finset.mem_image.mpr
            ⟨⟨w.length - 1, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
          apply Subtype.ext
          dsimp only
          rw [hdl_eq, hudl, List.append_nil, show w.length - 1 + 1 = w.length by omega,
            List.take_length]
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨u.val.dropLast, hudl⟩,
            (mem_rootedTrees_iff.mp hT).2 u hu hudl, ?_⟩)
          apply Subtype.ext
          dsimp only
          rw [hdl_eq]
          rfl
  calc minWeight weight n ω
      ≤ ∑ e ∈ pathEdges w ∪ T.image (shiftEdge w), weight e ω := minWeight_le weight hunion ω
    _ = (∑ e ∈ pathEdges w, weight e ω) + ∑ e ∈ T.image (shiftEdge w), weight e ω :=
        Finset.sum_union hdisj
    _ = (∑ e ∈ pathEdges w, weight e ω) + ∑ e ∈ T, shiftWeight weight w e ω := by
        rw [Finset.sum_image (fun _ _ _ _ h => shiftEdge_injective w h)]
        rfl

private lemma minWeight_ge_of_root_cut {d : ℕ} (hd : 0 < d) {Ω : Type*}
    (weight : Edge d → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω)
    {M a b : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hroot : ∀ i : Fin d, M ≤ weight (rootEdge i) ω)
    (hsub : ∀ (i : Fin d) (k : ℕ), k < n →
      a * (k : ℝ) - b ≤ minWeight (shiftWeight weight [i]) k ω) :
    M + a * ((n : ℝ) - (d : ℝ)) - (d : ℝ) * b ≤ minWeight weight n ω := by
  classical
  obtain ⟨T, hT, hEq⟩ := exists_minWeight_eq hd weight n ω
  rw [hEq]
  obtain ⟨hcard, hR⟩ := mem_rootedTrees_iff.mp hT
  let I : Finset (Fin d) := Finset.univ.filter fun i => rootEdge i ∈ T
  let U : Fin d → Finset (Edge d) := fun i =>
    (edgesUpTo d n).filter fun e => shiftEdge [i] e ∈ T
  let B : Fin d → Finset (Edge d) := fun i =>
    insert (rootEdge i) ((U i).image (shiftEdge [i]))
  have hT_eq : T = I.biUnion B := by
    ext e
    simp only [Finset.mem_biUnion, I, Finset.mem_filter, Finset.mem_univ, true_and, B, U]
    constructor
    · intro he
      rcases List.exists_cons_of_ne_nil e.2 with ⟨i, rest, hval⟩
      have hri : rootEdge i ∈ T := by
        have ht := take_mem_of_rooted hR he 1 (by omega) (by rw [hval]; simp)
        convert ht using 1
        apply Subtype.ext
        simp [rootEdge, hval]
      refine ⟨i, hri, ?_⟩
      cases rest with
      | nil =>
        exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hval))
      | cons j tl =>
        refine Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨j :: tl, by simp⟩, ?_, ?_⟩))
        · rw [Finset.mem_filter, mem_edgesUpTo_iff]
          have hlen : e.val.length ≤ n := (length_le_card_of_rooted hR he).trans hcard.le
          refine ⟨by rw [hval] at hlen; simp at hlen ⊢; omega, ?_⟩
          convert he using 1
          exact Subtype.ext (by simp [shiftEdge, hval])
        · exact Subtype.ext (by simp [shiftEdge, hval])
    · rintro ⟨i, hri, hi⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hri
      · rcases Finset.mem_image.mp hi' with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
  have hdisj : PairwiseDisjoint (I : Set (Fin d)) B := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    have hh : ∀ idx, e ∈ B idx → e.val.head e.2 = idx := by
      intro idx hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · rfl
      · rcases Finset.mem_image.mp hm' with ⟨u, _, rfl⟩; rfl
    exact hij ((hh i hei).symm.trans (hh j hej))
  have hU_rooted : ∀ i ∈ I, U i ∈ rootedTrees d (U i).card := by
    intro i _
    rw [mem_rootedTrees_iff]
    refine ⟨rfl, ?_⟩
    intro e he hdl
    simp only [U, Finset.mem_filter, mem_edgesUpTo_iff] at he ⊢
    refine ⟨?_, ?_⟩
    · have : e.val.dropLast.length ≤ e.val.length := by simp
      omega
    have hdl_s : (shiftEdge [i] e).val.dropLast = (shiftEdge [i] ⟨e.val.dropLast, hdl⟩).val := by
      simp only [shiftEdge, List.cons_append, List.nil_append]
      exact List.dropLast_cons_of_ne_nil e.2
    have hne_s : (shiftEdge [i] e).val.dropLast ≠ [] := by rw [hdl_s]; simp [shiftEdge]
    have hmem := hR _ he.2 hne_s
    convert hmem using 1
    exact Subtype.ext hdl_s.symm
  have hnotmem : ∀ i, rootEdge i ∉ (U i).image (shiftEdge [i]) := by
    intro i hm
    rcases Finset.mem_image.mp hm with ⟨e, _, hEq'⟩
    have hlen := congrArg (fun x : Edge d => x.val.length) hEq'
    simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
    have := List.length_pos_iff.mpr e.2; omega
  have hcard_sum : ∑ i ∈ I, ((U i).card + 1) = n := by
    rw [← hcard, hT_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, Finset.card_insert_of_notMem (hnotmem i),
      Finset.card_image_of_injective _ (shiftEdge_injective [i])]
  have hI_pos : 1 ≤ I.card := by
    by_contra h0
    push Not at h0
    have hI0 : I = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hI0, Finset.sum_empty] at hcard_sum
    omega
  have hI_le : I.card ≤ d := by
    calc I.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = d := Fintype.card_fin d
  have hU_lt : ∀ i ∈ I, (U i).card < n := by
    intro i hi
    have hle : (U i).card + 1 ≤ ∑ j ∈ I, ((U j).card + 1) :=
      Finset.single_le_sum (f := fun j => (U j).card + 1) (fun j _ => Nat.zero_le _) hi
    omega
  have hsum_ge : ∑ i ∈ I, (M + (a * ((U i).card : ℝ) - b)) ≤ ∑ e ∈ T, weight e ω := by
    rw [hT_eq, Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [B, Finset.sum_insert (hnotmem i),
      Finset.sum_image (fun _ _ _ _ h => shiftEdge_injective [i] h)]
    have h1 := hroot i
    have h2 : a * ((U i).card : ℝ) - b ≤ ∑ e ∈ U i, shiftWeight weight [i] e ω :=
      (hsub i (U i).card (hU_lt i hi)).trans (minWeight_le _ (hU_rooted i hi) ω)
    exact add_le_add h1 h2
  have hsum_eval : ∑ i ∈ I, (M + (a * ((U i).card : ℝ) - b)) =
      (I.card : ℝ) * M + a * ((n : ℝ) - (I.card : ℝ)) - (I.card : ℝ) * b := by
    have hcard_real : (∑ i ∈ I, ((U i).card : ℝ)) = (n : ℝ) - (I.card : ℝ) := by
      have h1 : (∑ i ∈ I, (((U i).card + 1 : ℕ) : ℝ)) = (n : ℝ) := by exact_mod_cast hcard_sum
      simp only [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one] at h1
      linarith
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, hcard_real]
    ring
  rw [hsum_eval] at hsum_ge
  have hI1 : (1 : ℝ) ≤ (I.card : ℝ) := Nat.one_le_cast.mpr hI_pos
  have hId : (I.card : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hI_le
  nlinarith

/-! ### 5B: Exponential counting and Chernoff lower-tail bound -/

private lemma mgf_finset_sum {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {t : ℝ} (ht : t < 1 / (d : ℝ)) (T : Finset (Edge d)) :
    Integrable (fun ω => Real.exp (t * ∑ e ∈ T, weight e ω)) μ ∧
      ∫ ω, Real.exp (t * ∑ e ∈ T, weight e ω) ∂μ =
        ((1 / (d : ℝ)) / (1 / (d : ℝ) - t)) ^ T.card := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have hdisj : PairwiseDisjoint (T : Set (Edge d)) (fun e : Edge d => ({e} : Finset (Edge d))) := by
    intro e1 _ e2 _ hne
    rw [Function.onFun, Finset.disjoint_singleton]
    exact hne
  let G : ∀ e : Edge d, (({e} : Finset (Edge d)) → ℝ) → ℝ :=
    fun e u => Real.exp (t * u ⟨e, Finset.mem_singleton_self e⟩)
  have hG_meas : ∀ e ∈ T, Measurable (G e) := fun e _ =>
    (measurable_const.mul (measurable_pi_apply _)).exp
  have hG_int : ∀ e ∈ T, Integrable (fun ω => G e (fun x => weight x.1 ω)) μ := by
    intro e _
    have hint := integrable_exp_mul_expMeasure hr ht
    rw [← (hdist e).2] at hint
    exact (integrable_map_measure hint.aestronglyMeasurable (hdist e).1.aemeasurable).mp hint
  have hprod := block_integrable_and_integral_prod hind (fun e => (hdist e).1) T
    (fun e => ({e} : Finset (Edge d))) hdisj G hG_meas hG_int
  have heq : (fun ω => Real.exp (t * ∑ e ∈ T, weight e ω)) =
      fun ω => ∏ e ∈ T, G e (fun x => weight x.1 ω) := by
    funext ω
    rw [Finset.mul_sum, Real.exp_sum]
  rw [heq]
  refine ⟨hprod.1, ?_⟩
  rw [hprod.2]
  have heach : ∀ e ∈ T, ∫ ω, G e (fun x => weight x.1 ω) ∂μ = (1 / (d : ℝ)) / (1 / (d : ℝ) - t) := by
    intro e _
    change ∫ ω, Real.exp (t * weight e ω) ∂μ = (1 / (d : ℝ)) / (1 / (d : ℝ) - t)
    rw [← integral_map (hdist e).1.aemeasurable
      (by fun_prop : Measurable (fun x : ℝ => Real.exp (t * x))).aestronglyMeasurable,
      (hdist e).2, integral_exp_mul_expMeasure hr ht]
  rw [Finset.prod_congr rfl heach, Finset.prod_const]

private lemma lowerProb_le_union_chernoff {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx0 : 0 < x) (hxd : x < (d : ℝ)) (n : ℕ) :
    μ {ω | minWeight weight n ω ≤ (n : ℝ) * x} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d * (n + 1)) * (Real.exp 1 * x / (d : ℝ)) ^ n) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let t : ℝ := 1 / (d : ℝ) - 1 / x
  have ht_neg : t < 0 := by
    have : 1 / (d : ℝ) < 1 / x := one_div_lt_one_div_of_lt hx0 hxd
    linarith
  have ht_lt : t < 1 / (d : ℝ) := by linarith [one_div_pos.mpr hd_pos]
  have hsingle : ∀ T ∈ rootedTrees d n,
      μ {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x} ≤
        ENNReal.ofReal ((Real.exp 1 * x / (d : ℝ)) ^ n) := by
    intro T hT
    obtain ⟨hint, hmgf⟩ := mgf_finset_sum hd hind hdist ht_lt T
    rw [(mem_rootedTrees_iff.mp hT).1] at hmgf
    have hsub : {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x} ⊆
        {ω | Real.exp (t * ((n : ℝ) * x)) ≤ Real.exp (t * ∑ e ∈ T, weight e ω)} := fun ω hω =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω ht_neg.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω => (Real.exp_pos _).le) hint (Real.exp (t * ((n : ℝ) * x)))
    have hle_real : (μ {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x}).toReal ≤
        (Real.exp 1 * x / (d : ℝ)) ^ n := by
      have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
      have h2 : (μ {ω | Real.exp (t * ((n : ℝ) * x)) ≤ Real.exp (t * ∑ e ∈ T, weight e ω)}).toReal ≤
          (∫ ω, Real.exp (t * ∑ e ∈ T, weight e ω) ∂μ) / Real.exp (t * ((n : ℝ) * x)) := by
        rw [le_div_iff₀' (Real.exp_pos _)]
        simpa [Measure.real] using hmarkov
      refine (h1.trans h2).trans ?_
      rw [hmgf]
      have hratio : (1 / (d : ℝ)) / (1 / (d : ℝ) - t) = x / (d : ℝ) := by
        simp only [t]
        field_simp [hd_pos.ne', hx0.ne']
        ring
      rw [hratio]
      have hexp_inv : (Real.exp (t * ((n : ℝ) * x)))⁻¹ = (Real.exp (1 - x / (d : ℝ))) ^ n := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]
        congr 1
        simp only [t]
        field_simp [hd_pos.ne', hx0.ne']
        ring
      rw [div_eq_mul_inv, hexp_inv, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      have hle_e : Real.exp (1 - x / (d : ℝ)) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (by linarith [div_pos hx0 hd_pos])
      calc (x / (d : ℝ)) * Real.exp (1 - x / (d : ℝ))
          ≤ (x / (d : ℝ)) * Real.exp 1 := mul_le_mul_of_nonneg_left hle_e (by positivity)
        _ = Real.exp 1 * x / (d : ℝ) := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hcover : {ω | minWeight weight n ω ≤ (n : ℝ) * x} ⊆
      ⋃ T ∈ rootedTrees d n, {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    obtain ⟨T, hT, hEq⟩ := exists_minWeight_eq hd weight n ω
    rw [hEq] at hω
    exact Set.mem_biUnion hT hω
  calc μ {ω | minWeight weight n ω ≤ (n : ℝ) * x}
      ≤ μ (⋃ T ∈ rootedTrees d n, {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x}) := measure_mono hcover
    _ ≤ ∑ T ∈ rootedTrees d n, μ {ω | ∑ e ∈ T, weight e ω ≤ (n : ℝ) * x} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ rootedTrees d n, ENNReal.ofReal ((Real.exp 1 * x / (d : ℝ)) ^ n) :=
        Finset.sum_le_sum hsingle
    _ = ((rootedTrees d n).card : ℝ≥0∞) * ENNReal.ofReal ((Real.exp 1 * x / (d : ℝ)) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((rootedTrees d n).card : ℝ) * (Real.exp 1 * x / (d : ℝ)) ^ n) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d * (n + 1)) * (Real.exp 1 * x / (d : ℝ)) ^ n) := by
        apply ENNReal.ofReal_le_ofReal
        have hcard : ((rootedTrees d n).card : ℝ) ≤ (2 : ℝ) ^ (d * (n + 1)) := by
          exact_mod_cast rootedTrees_card_le d n
        exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-! ### 5C: Lower-tail rate function `L(x)` for `d ≥ 2` -/

private lemma lowerProb_pos {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < lowerProb μ weight n x := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  let i0 : Fin d := ⟨0, hd⟩
  have hsub : (⋂ k ∈ (Finset.univ : Finset (Fin n)), {ω | weight (spineEdge i0 k.1) ω ≤ x}) ⊆
      {ω | minWeight weight n ω ≤ (n : ℝ) * x} := by
    intro ω hω
    simp only [mem_iInter, Finset.mem_univ, forall_true_left, mem_ofPred_eq] at hω
    calc minWeight weight n ω
        ≤ ∑ k : Fin n, weight (spineEdge i0 k.1) ω := minWeight_le_spine weight i0 n ω
      _ ≤ ∑ _k : Fin n, x := Finset.sum_le_sum fun k _ => hω k
      _ = (n : ℝ) * x := by simp
  have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun k : Fin n => ({spineEdge i0 k.1} : Finset (Edge d))) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_singleton]
    intro h
    exact hab (Fin.ext (spineEdge_injective i0 h))
  have hmeas_inter := block_measure_biInter hind (fun e => (hdist e).1)
    (Finset.univ : Finset (Fin n)) (fun k : Fin n => ({spineEdge i0 k.1} : Finset (Edge d)))
    hdisj (fun k u => u ⟨spineEdge i0 k.1, Finset.mem_singleton_self _⟩)
    (fun _ _ => measurable_pi_apply _) (fun _ => Iic x) (fun _ _ => measurableSet_Iic)
  have heach : ∀ k : Fin n,
      μ {ω | weight (spineEdge i0 k.1) ω ∈ Iic x} =
        ENNReal.ofReal (1 - Real.exp (-(1 / (d : ℝ) * x))) := by
    intro k
    have hpre : {ω | weight (spineEdge i0 k.1) ω ∈ Iic x} =
        (weight (spineEdge i0 k.1)) ⁻¹' Iic x := rfl
    rw [hpre, ← Measure.map_apply (hdist _).1 measurableSet_Iic, (hdist _).2,
      expMeasure_Iic_eq hr x, if_pos hx.le]
  have hprod_eq : μ (⋂ k ∈ (Finset.univ : Finset (Fin n)), {ω | weight (spineEdge i0 k.1) ω ≤ x}) =
      ENNReal.ofReal ((1 - Real.exp (-(1 / (d : ℝ) * x))) ^ n) := by
    change μ (⋂ k ∈ (Finset.univ : Finset (Fin n)),
      {ω | (fun u : ({spineEdge i0 k.1} : Finset (Edge d)) → ℝ =>
        u ⟨spineEdge i0 k.1, Finset.mem_singleton_self _⟩) (fun e => weight e.1 ω) ∈ Iic x}) = _
    rw [hmeas_inter]
    have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        μ {ω | (fun u : ({spineEdge i0 k.1} : Finset (Edge d)) → ℝ =>
          u ⟨spineEdge i0 k.1, Finset.mem_singleton_self _⟩) (fun e => weight e.1 ω) ∈ Iic x} =
          ENNReal.ofReal (1 - Real.exp (-(1 / (d : ℝ) * x))) := fun k _ => heach k
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  have h1m_pos : 0 < 1 - Real.exp (-(1 / (d : ℝ) * x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hle : ENNReal.ofReal ((1 - Real.exp (-(1 / (d : ℝ) * x))) ^ n) ≤
      μ {ω | minWeight weight n ω ≤ (n : ℝ) * x} := by
    rw [← hprod_eq]
    exact measure_mono hsub
  have hto := ENNReal.toReal_mono (measure_ne_top μ _) hle
  rw [ENNReal.toReal_ofReal (pow_nonneg h1m_pos.le n)] at hto
  exact lt_of_lt_of_le (pow_pos h1m_pos n) hto

private lemma lowerProb_le_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (n : ℕ) (x : ℝ) :
    lowerProb μ weight n x ≤ 1 := by
  unfold lowerProb
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))

private lemma lowerProb_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ} (x : ℝ) :
    lowerProb μ weight 0 x = 1 := by
  unfold lowerProb
  simp [minWeight_zero]

private lemma minWeight_as_block_fn {d : ℕ} (hd : 0 < d) (w : List (Fin d)) (n : ℕ) :
    ∃ F : ((edgesUpTo d n).image (shiftEdge w) → ℝ) → ℝ, Measurable F ∧
      ∀ {Ω : Type*} (weight : Edge d → Ω → ℝ) (ω : Ω),
        minWeight (shiftWeight weight w) n ω =
          F (fun e => weight e.1 ω) := by
  have hne := rootedTrees_nonempty hd n
  let F : ((edgesUpTo d n).image (shiftEdge w) → ℝ) → ℝ := fun u =>
    (rootedTrees d n).attach.inf' (Finset.Nonempty.attach hne) fun T =>
      ∑ e ∈ T.1.attach, u ⟨shiftEdge w e.1, Finset.mem_image_of_mem _ ((mem_edgesUpTo_iff e.1).mpr
        ((length_le_card_of_rooted (mem_rootedTrees_iff.mp T.2).2 e.2).trans
          (mem_rootedTrees_iff.mp T.2).1.le))⟩
  refine ⟨F, ?_, ?_⟩
  · refine measurable_finset_inf' _ _ _ fun T _ => ?_
    exact Finset.measurable_sum _ fun e _ => measurable_pi_apply _
  · intro Ω weight ω
    unfold minWeight
    rw [dif_pos hne]
    simp only [F, shiftWeight]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun T _ => ?_
      refine (Finset.inf'_le _ T.2).trans_eq ?_
      exact (Finset.sum_attach T.1 fun e => weight (shiftEdge w e) ω).symm
    · refine Finset.le_inf' _ _ fun T hT => ?_
      refine (Finset.inf'_le (f := fun T : {x // x ∈ rootedTrees d n} =>
        ∑ e ∈ T.1.attach, weight (shiftEdge w e.1) ω)
        (Finset.mem_attach _ ⟨T, hT⟩)).trans_eq ?_
      exact Finset.sum_attach T fun e => weight (shiftEdge w e) ω

private lemma lowerProb_succ_ge {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (1 - Real.exp (-(1 / (d : ℝ) * x))) * lowerProb μ weight n x ≤
      lowerProb μ weight (n + 1) x := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨F, hF_meas, hF_eval⟩ := minWeight_as_block_fn hd [i0] n
  have hdisj : Disjoint ({rootEdge i0} : Finset (Edge d))
      ((edgesUpTo d n).image (shiftEdge [i0])) := by
    rw [Finset.disjoint_singleton_left]
    intro hm
    rcases Finset.mem_image.mp hm with ⟨e, _, hEq⟩
    have hlen := congrArg (fun x : Edge d => x.val.length) hEq
    simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
    have := List.length_pos_iff.mpr e.2; omega
  have hind2 := block_indepFun hind (fun e => (hdist e).1) hdisj
    (measurable_pi_apply (⟨rootEdge i0, Finset.mem_singleton_self _⟩ : ({rootEdge i0} : Finset (Edge d))))
    hF_meas
  have hsub : {ω | weight (rootEdge i0) ω ≤ x} ∩
      {ω | minWeight (shiftWeight weight [i0]) n ω ≤ (n : ℝ) * x} ⊆
      {ω | minWeight weight (n + 1) ω ≤ ((n + 1 : ℕ) : ℝ) * x} := by
    rintro ω ⟨h1, h2⟩
    simp only [mem_ofPred_eq] at h1 h2 ⊢
    have hle := minWeight_succ_le hd weight i0 n ω
    push_cast
    linarith
  have hF_fun : (fun ω => F (fun e => weight e.1 ω)) = minWeight (shiftWeight weight [i0]) n :=
    funext fun ω => (hF_eval weight ω).symm
  rw [hF_fun] at hind2
  have hmul : μ ({ω | weight (rootEdge i0) ω ≤ x} ∩
      {ω | minWeight (shiftWeight weight [i0]) n ω ≤ (n : ℝ) * x}) =
      μ {ω | weight (rootEdge i0) ω ≤ x} *
        μ {ω | minWeight (shiftWeight weight [i0]) n ω ≤ (n : ℝ) * x} :=
    hind2.measure_inter_preimage_eq_mul (Iic x) (Iic ((n : ℝ) * x))
      measurableSet_Iic measurableSet_Iic
  have hm1 : μ {ω | weight (rootEdge i0) ω ≤ x} =
      ENNReal.ofReal (1 - Real.exp (-(1 / (d : ℝ) * x))) := by
    change μ ((weight (rootEdge i0)) ⁻¹' Iic x) = _
    rw [← Measure.map_apply (hdist _).1 measurableSet_Iic, (hdist _).2,
      expMeasure_Iic_eq hr x, if_pos hx.le]
  have hm2 : μ {ω | minWeight (shiftWeight weight [i0]) n ω ≤ (n : ℝ) * x} =
      μ {ω | minWeight weight n ω ≤ (n : ℝ) * x} := by
    have hsw_meas : Measurable (minWeight (shiftWeight weight [i0]) n) :=
      measurable_minWeight (fun e => (hdist (shiftEdge [i0] e)).1) n
    have hw_meas : Measurable (minWeight weight n) :=
      measurable_minWeight (fun e => (hdist e).1) n
    change μ (minWeight (shiftWeight weight [i0]) n ⁻¹' Iic ((n : ℝ) * x)) =
      μ (minWeight weight n ⁻¹' Iic ((n : ℝ) * x))
    rw [← Measure.map_apply hsw_meas measurableSet_Iic,
      map_minWeight_shiftWeight hd hind hdist [i0] n,
      Measure.map_apply hw_meas measurableSet_Iic]
  have hle_enn : ENNReal.ofReal (1 - Real.exp (-(1 / (d : ℝ) * x))) *
      μ {ω | minWeight weight n ω ≤ (n : ℝ) * x} ≤
      μ {ω | minWeight weight (n + 1) ω ≤ ((n + 1 : ℕ) : ℝ) * x} := by
    rw [← hm1, ← hm2, ← hmul]
    exact measure_mono hsub
  have hto := ENNReal.toReal_mono (measure_ne_top μ _) hle_enn
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))] at hto
  exact hto

private lemma lowerProb_add_two_ge {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (m n : ℕ) :
    (1 - Real.exp (-(1 / (d : ℝ) * x))) * (1 - Real.exp (-(1 / (d : ℝ) * y))) *
      lowerProb μ weight m x * lowerProb μ weight n y ≤
      lowerProb μ weight (m + n + 2)
        (((m + 1 : ℕ) * x + (n + 1 : ℕ) * y) / ((m + n + 2 : ℕ) : ℝ)) := by
  have hd : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  let i0 : Fin d := ⟨0, hd⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  obtain ⟨F0, hF0_meas, hF0_eval⟩ := minWeight_as_block_fn hd [i0] m
  obtain ⟨F1, hF1_meas, hF1_eval⟩ := minWeight_as_block_fn hd [i1] n
  let S : Fin 4 → Finset (Edge d)
    | 0 => {rootEdge i0}
    | 1 => {rootEdge i1}
    | 2 => (edgesUpTo d m).image (shiftEdge [i0])
    | 3 => (edgesUpTo d n).image (shiftEdge [i1])
  have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) S := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro e hea heb
    have hh : ∀ k : Fin 4, e ∈ S k →
        (k = 0 ∧ e = rootEdge i0) ∨ (k = 1 ∧ e = rootEdge i1) ∨
        (k = 2 ∧ e.val.head e.2 = i0 ∧ 2 ≤ e.val.length) ∨
        (k = 3 ∧ e.val.head e.2 = i1 ∧ 2 ≤ e.val.length) := by
      intro k hk
      fin_cases k
      · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hk⟩
      · exact Or.inr (Or.inl ⟨rfl, Finset.mem_singleton.mp hk⟩)
      · rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩
        have := List.length_pos_iff.mpr u.2
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [shiftEdge]; omega⟩))
      · rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩
        have := List.length_pos_iff.mpr u.2
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by simp [shiftEdge]; omega⟩))
    rcases hh a hea with ⟨rfl, ha0⟩ | ⟨rfl, ha1⟩ | ⟨rfl, hha, hla⟩ | ⟨rfl, hha, hla⟩ <;>
    rcases hh b heb with ⟨rfl, hb0⟩ | ⟨rfl, hb1⟩ | ⟨rfl, hhb, hlb⟩ | ⟨rfl, hhb, hlb⟩
    · exact hab rfl
    · exact h01 (by have := congrArg (fun x : Edge d => x.val.head x.2) (ha0.symm.trans hb1); exact this)
    · rw [ha0] at hlb; simp [rootEdge] at hlb
    · rw [ha0] at hlb; simp [rootEdge] at hlb
    · exact h01 (by have := congrArg (fun x : Edge d => x.val.head x.2) (hb0.symm.trans ha1); exact this)
    · exact hab rfl
    · rw [ha1] at hlb; simp [rootEdge] at hlb
    · rw [ha1] at hlb; simp [rootEdge] at hlb
    · rw [hb0] at hla; simp [rootEdge] at hla
    · rw [hb1] at hla; simp [rootEdge] at hla
    · exact hab rfl
    · exact h01 (hha.symm.trans hhb)
    · rw [hb0] at hla; simp [rootEdge] at hla
    · rw [hb1] at hla; simp [rootEdge] at hla
    · exact h01 (hhb.symm.trans hha)
    · exact hab rfl
  let F : ∀ k : Fin 4, (S k → ℝ) → ℝ
    | 0 => fun u => u ⟨rootEdge i0, Finset.mem_singleton_self _⟩
    | 1 => fun u => u ⟨rootEdge i1, Finset.mem_singleton_self _⟩
    | 2 => F0
    | 3 => F1
  have hF_meas : ∀ k ∈ (Finset.univ : Finset (Fin 4)), Measurable (F k) := by
    intro k _
    fin_cases k
    · exact measurable_pi_apply _
    · exact measurable_pi_apply _
    · exact hF0_meas
    · exact hF1_meas
  let B : Fin 4 → Set ℝ
    | 0 => Iic x
    | 1 => Iic y
    | 2 => Iic ((m : ℝ) * x)
    | 3 => Iic ((n : ℝ) * y)
  have hB_meas : ∀ k ∈ (Finset.univ : Finset (Fin 4)), MeasurableSet (B k) := by
    intro k _; fin_cases k <;> exact measurableSet_Iic
  have hbi := block_measure_biInter hind (fun e => (hdist e).1)
    (Finset.univ : Finset (Fin 4)) S hdisj F hF_meas B hB_meas
  let z : ℝ := ((m + 1 : ℕ) * x + (n + 1 : ℕ) * y) / ((m + n + 2 : ℕ) : ℝ)
  have hsub : (⋂ k ∈ (Finset.univ : Finset (Fin 4)), {ω | F k (fun e => weight e.1 ω) ∈ B k}) ⊆
      {ω | minWeight weight (m + n + 2) ω ≤ ((m + n + 2 : ℕ) : ℝ) * z} := by
    intro ω hω
    simp only [mem_iInter, Finset.mem_univ, forall_true_left, mem_ofPred_eq] at hω
    have h0 : weight (rootEdge i0) ω ≤ x := hω 0
    have h1 : weight (rootEdge i1) ω ≤ y := hω 1
    have h2 : minWeight (shiftWeight weight [i0]) m ω ≤ (m : ℝ) * x := by
      rw [hF0_eval]; exact hω 2
    have h3 : minWeight (shiftWeight weight [i1]) n ω ≤ (n : ℝ) * y := by
      rw [hF1_eval]; exact hω 3
    have hle := minWeight_add_two_le hd weight h01 m n ω
    have hden : ((m + n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul_z : ((m + n + 2 : ℕ) : ℝ) * z = (m + 1 : ℕ) * x + (n + 1 : ℕ) * y := by
      simp only [z]
      exact mul_div_cancel₀ _ hden
    rw [hmul_z]
    simp only [mem_ofPred_eq]
    push_cast
    linarith
  have hm0 : μ {ω | F 0 (fun e => weight e.1 ω) ∈ B 0} =
      ENNReal.ofReal (1 - Real.exp (-(1 / (d : ℝ) * x))) := by
    change μ ((weight (rootEdge i0)) ⁻¹' Iic x) = _
    rw [← Measure.map_apply (hdist _).1 measurableSet_Iic, (hdist _).2,
      expMeasure_Iic_eq hr x, if_pos hx.le]
  have hm1 : μ {ω | F 1 (fun e => weight e.1 ω) ∈ B 1} =
      ENNReal.ofReal (1 - Real.exp (-(1 / (d : ℝ) * y))) := by
    change μ ((weight (rootEdge i1)) ⁻¹' Iic y) = _
    rw [← Measure.map_apply (hdist _).1 measurableSet_Iic, (hdist _).2,
      expMeasure_Iic_eq hr y, if_pos hy.le]
  have hm2 : μ {ω | F 2 (fun e => weight e.1 ω) ∈ B 2} =
      μ {ω | minWeight weight m ω ≤ (m : ℝ) * x} := by
    have heq : {ω | F 2 (fun e => weight e.1 ω) ∈ B 2} =
        minWeight (shiftWeight weight [i0]) m ⁻¹' Iic ((m : ℝ) * x) := by
      ext ω
      simp only [F, B, mem_ofPred_eq, mem_preimage, mem_Iic, hF0_eval weight ω]
      rfl
    have hsw_meas : Measurable (minWeight (shiftWeight weight [i0]) m) :=
      measurable_minWeight (fun e => (hdist (shiftEdge [i0] e)).1) m
    have hw_meas : Measurable (minWeight weight m) :=
      measurable_minWeight (fun e => (hdist e).1) m
    rw [heq, ← Measure.map_apply hsw_meas measurableSet_Iic,
      map_minWeight_shiftWeight hd hind hdist [i0] m,
      Measure.map_apply hw_meas measurableSet_Iic]
    rfl
  have hm3 : μ {ω | F 3 (fun e => weight e.1 ω) ∈ B 3} =
      μ {ω | minWeight weight n ω ≤ (n : ℝ) * y} := by
    have heq : {ω | F 3 (fun e => weight e.1 ω) ∈ B 3} =
        minWeight (shiftWeight weight [i1]) n ⁻¹' Iic ((n : ℝ) * y) := by
      ext ω
      simp only [F, B, mem_ofPred_eq, mem_preimage, mem_Iic, hF1_eval weight ω]
      rfl
    have hsw_meas : Measurable (minWeight (shiftWeight weight [i1]) n) :=
      measurable_minWeight (fun e => (hdist (shiftEdge [i1] e)).1) n
    have hw_meas : Measurable (minWeight weight n) :=
      measurable_minWeight (fun e => (hdist e).1) n
    rw [heq, ← Measure.map_apply hsw_meas measurableSet_Iic,
      map_minWeight_shiftWeight hd hind hdist [i1] n,
      Measure.map_apply hw_meas measurableSet_Iic]
    rfl
  have hprod4 : ∏ k : Fin 4, μ {ω | F k (fun e => weight e.1 ω) ∈ B k} =
      ENNReal.ofReal (1 - Real.exp (-(1 / (d : ℝ) * x))) *
      ENNReal.ofReal (1 - Real.exp (-(1 / (d : ℝ) * y))) *
      μ {ω | minWeight weight m ω ≤ (m : ℝ) * x} *
      μ {ω | minWeight weight n ω ≤ (n : ℝ) * y} := by
    rw [Fin.prod_univ_four, hm0, hm1, hm2, hm3]
  have hle_enn := (hprod4.symm.trans hbi.symm).le.trans (measure_mono hsub)
  have hto := ENNReal.toReal_mono (measure_ne_top μ _) hle_enn
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith : -(1 / (d : ℝ) * x) ≤ 0))),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith : -(1 / (d : ℝ) * y) ≤ 0)))] at hto
  exact hto

private lemma negLogLowerProb_subadditive {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) :
    Subadditive (subaddShift (negLogLowerProb μ weight x)
      (-Real.log (1 - Real.exp (-(1 / (d : ℝ) * x))))) := by
  have hd : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have h1m_pos : 0 < 1 - Real.exp (-(1 / (d : ℝ) * x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  refine subaddShift_subadditive ?_ ?_ ?_
  · simp [negLogLowerProb, lowerProb_zero]
  · intro n
    unfold negLogLowerProb
    have hstep := lowerProb_succ_ge hd hind hdist hx n
    have hpn := lowerProb_pos hd hind hdist hx n
    have hlog := Real.log_le_log (mul_pos h1m_pos hpn) hstep
    rw [Real.log_mul h1m_pos.ne' hpn.ne'] at hlog
    linarith
  · intro m n
    unfold negLogLowerProb
    have hjoin := lowerProb_add_two_ge hd2 hind hdist hx hx m n
    have havg : ((m + 1 : ℕ) * x + (n + 1 : ℕ) * x) / ((m + n + 2 : ℕ) : ℝ) = x := by
      have hden : ((m + n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hden]
      push_cast
      ring
    rw [havg] at hjoin
    have hpm := lowerProb_pos hd hind hdist hx m
    have hpn := lowerProb_pos hd hind hdist hx n
    have h1m2_pos : 0 < (1 - Real.exp (-(1 / (d : ℝ) * x))) * (1 - Real.exp (-(1 / (d : ℝ) * x))) :=
      mul_pos h1m_pos h1m_pos
    have h1m2p_pos : 0 < (1 - Real.exp (-(1 / (d : ℝ) * x))) * (1 - Real.exp (-(1 / (d : ℝ) * x))) *
        lowerProb μ weight m x := mul_pos h1m2_pos hpm
    have hpos_lhs : 0 < (1 - Real.exp (-(1 / (d : ℝ) * x))) * (1 - Real.exp (-(1 / (d : ℝ) * x))) *
        lowerProb μ weight m x * lowerProb μ weight n x := mul_pos h1m2p_pos hpn
    have hlog := Real.log_le_log hpos_lhs hjoin
    rw [Real.log_mul h1m2p_pos.ne' hpn.ne', Real.log_mul h1m2_pos.ne' hpm.ne',
      Real.log_mul h1m_pos.ne' h1m_pos.ne'] at hlog
    linarith

private lemma negLogLowerProb_nonneg {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ negLogLowerProb μ weight x n := by
  unfold negLogLowerProb
  have hpos := lowerProb_pos hd hind hdist hx n
  have hle := lowerProb_le_one (μ := μ) (weight := weight) n x
  linarith [Real.log_nonpos hpos.le hle]

private lemma lowerRate_properties {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {L : ℝ → ℝ}
    (hL : ∀ x > 0, Tendsto (fun n : ℕ => negLogLowerProb μ weight x n / (n : ℝ)) atTop (𝓝 (L x))) :
    (∀ x > 0, 0 ≤ L x) ∧
    (∀ x y, 0 < x → x ≤ y → L y ≤ L x) ∧
    ConvexOn ℝ (Ioi 0) L ∧
    ContinuousOn L (Ioi 0) ∧
    Tendsto L (𝓝[>] 0) atTop := by
  have hd : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have hnn : ∀ x > 0, 0 ≤ L x := fun x hx =>
    ge_of_tendsto (hL x hx)
      (Eventually.of_forall fun n => div_nonneg (negLogLowerProb_nonneg hd hind hdist hx n) (Nat.cast_nonneg n))
  have hanti : ∀ x y, 0 < x → x ≤ y → L y ≤ L x := by
    intro x y hx hxy
    refine le_of_tendsto_of_tendsto (hL y (hx.trans_le hxy)) (hL x hx) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hsub : {ω | minWeight weight n ω ≤ (n : ℝ) * x} ⊆
        {ω | minWeight weight n ω ≤ (n : ℝ) * y} := fun ω hω =>
      le_trans hω (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n))
    have hle_p : lowerProb μ weight n x ≤ lowerProb μ weight n y :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    have hlog := Real.log_le_log (lowerProb_pos hd hind hdist hx n) hle_p
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    exact div_le_div_of_nonneg_right (by unfold negLogLowerProb; linarith) hn'.le
  have hrat_conv : ∀ (x y : ℝ), 0 < x → 0 < y → ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      L (((p : ℝ) * x + (q : ℝ) * y) / ((p : ℝ) + (q : ℝ))) ≤
        ((p : ℝ) / ((p : ℝ) + (q : ℝ))) * L x + ((q : ℝ) / ((p : ℝ) + (q : ℝ))) * L y := by
    intro x y hx hy p q hp hq
    let z : ℝ := ((p : ℝ) * x + (q : ℝ) * y) / ((p : ℝ) + (q : ℝ))
    have hz : 0 < z := div_pos (by positivity) (by positivity)
    have h1mx : 0 < 1 - Real.exp (-(1 / (d : ℝ) * x)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have h1my : 0 < 1 - Real.exp (-(1 / (d : ℝ) * y)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hpq_pos : 0 < p + q := by omega
    have hseq_L : Tendsto (fun N : ℕ => negLogLowerProb μ weight z ((p + q) * N) / (((p + q) * N : ℕ) : ℝ))
        atTop (𝓝 (L z)) :=
      (hL z hz).comp (Filter.tendsto_atTop_atTop_of_monotone
        (fun a b hab => Nat.mul_le_mul_left _ hab)
        (fun b => ⟨b, Nat.le_mul_of_pos_left b hpq_pos⟩))
    have hsub_t : ∀ (k : ℕ) (w : ℝ), 1 ≤ k → 0 < w →
        Tendsto (fun N : ℕ => negLogLowerProb μ weight w (k * N - 1) / (((p + q) * N : ℕ) : ℝ))
          atTop (𝓝 (((k : ℝ) / ((p : ℝ) + (q : ℝ))) * L w)) := by
      intro k w hk hw
      have h1 : Tendsto (fun N : ℕ => negLogLowerProb μ weight w (k * N - 1) / ((k * N - 1 : ℕ) : ℝ))
          atTop (𝓝 (L w)) :=
        (hL w hw).comp (Filter.tendsto_atTop_atTop_of_monotone
          (fun a b hab => Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hab) 1)
          (fun b => ⟨b + 1, by
            have : k * (b + 1) ≥ 1 * (b + 1) := Nat.mul_le_mul_right _ hk
            omega⟩))
      have h2 : Tendsto (fun N : ℕ => ((k * N - 1 : ℕ) : ℝ) / (((p + q) * N : ℕ) : ℝ))
          atTop (𝓝 ((k : ℝ) / ((p : ℝ) + (q : ℝ)))) := by
        have ht : Tendsto (fun N : ℕ => ((k : ℝ) - 1 / (N : ℝ)) / ((p : ℝ) + (q : ℝ)))
            atTop (𝓝 (((k : ℝ) - 0) / ((p : ℝ) + (q : ℝ)))) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).div_const _
        rw [sub_zero] at ht
        refine ht.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
        have hkN : 1 ≤ k * N := Nat.mul_le_mul hk hN
        have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpq' : (p : ℝ) + (q : ℝ) ≠ 0 := by positivity
        dsimp only
        rw [Nat.cast_sub hkN, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp [hN', hpq']
      have hmul := h2.mul h1
      refine hmul.congr' ((eventually_ge_atTop 2).mono fun N hN => ?_)
      have hkN : 2 ≤ k * N := Nat.mul_le_mul hk hN
      have hsub_ne : ((k * N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hsub_ne]
    have hconst_zero : Tendsto (fun N : ℕ =>
        (-Real.log (1 - Real.exp (-(1 / (d : ℝ) * x))) -
         Real.log (1 - Real.exp (-(1 / (d : ℝ) * y)))) / (((p + q) * N : ℕ) : ℝ))
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun N : ℕ => (((p + q) * N : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_natCast_atTop_atTop.comp ?_
        exact Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.mul_le_mul_left _ hab)
          (fun b => ⟨b, Nat.le_mul_of_pos_left b hpq_pos⟩)
      exact tendsto_const_nhds.div_atTop hmul
    have hRHS := ((hsub_t p x hp hx).add (hsub_t q y hq hy)).add hconst_zero
    rw [add_zero] at hRHS
    refine le_of_tendsto_of_tendsto hseq_L hRHS ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hpN : 1 ≤ p * N := Nat.mul_le_mul hp hN
    have hqN : 1 ≤ q * N := Nat.mul_le_mul hq hN
    have hjoin := lowerProb_add_two_ge hd2 hind hdist hx hy (p * N - 1) (q * N - 1)
    have hidx : (p * N - 1) + (q * N - 1) + 2 = (p + q) * N := by
      have : (p + q) * N = p * N + q * N := Nat.add_mul p q N
      omega
    have hz_eq : (((p * N - 1) + 1 : ℕ) * x + ((q * N - 1) + 1 : ℕ) * y) /
        (((p * N - 1) + (q * N - 1) + 2 : ℕ) : ℝ) = z := by
      rw [hidx, Nat.sub_add_cancel hpN, Nat.sub_add_cancel hqN]
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpq' : (p : ℝ) + (q : ℝ) ≠ 0 := by positivity
      simp only [z]
      push_cast
      field_simp [hN', hpq']
    rw [hz_eq, hidx] at hjoin
    have hpm := lowerProb_pos hd hind hdist hx (p * N - 1)
    have hqn := lowerProb_pos hd hind hdist hy (q * N - 1)
    have h12 := mul_pos h1mx h1my
    have h123 := mul_pos h12 hpm
    have h1234 := mul_pos h123 hqn
    have hlog := Real.log_le_log h1234 hjoin
    rw [Real.log_mul h123.ne' hqn.ne', Real.log_mul h12.ne' hpm.ne',
      Real.log_mul h1mx.ne' h1my.ne'] at hlog
    have hden_pos : (0 : ℝ) < (((p + q) * N : ℕ) : ℝ) := by positivity
    unfold negLogLowerProb
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hconv : ConvexOn ℝ (Ioi 0) L := by
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; simp
    by_cases hb0 : b = 0
    · subst hb0
      have ha1 : a = 1 := by linarith
      subst ha1; simp
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hstep : ∀ (u v : ℝ) (s t : ℝ), 0 < u → u < v → 0 < s → 0 < t → s + t = 1 →
        L (s * u + t * v) ≤ s * L u + t * L v := by
      intro u v s t hu huv hs ht hst
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hM : 0 < min t (ε / (L u + 1)) := lt_min ht (div_pos hε (by linarith [hnn u hu]))
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hM
      let N' : ℕ := N + 1
      have hN'_pos : (0 : ℝ) < (N' : ℝ) := by positivity
      have hinv_lt : 1 / (N' : ℝ) < min t (ε / (L u + 1)) := by
        simpa [N'] using hN
      let p : ℕ := Nat.floor (s * (N' : ℝ)) + 1
      have hp1 : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le _)
      have hsN_lt : s * (N' : ℝ) < (p : ℝ) := by
        simpa [p, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (s * (N' : ℝ))
      have hp_le : (p : ℝ) ≤ s * (N' : ℝ) + 1 := by
        have := Nat.floor_le (mul_nonneg hs.le hN'_pos.le)
        simp only [p, Nat.cast_add, Nat.cast_one]
        linarith
      have hp_lt_N : p < N' := by
        have h1 : 1 / (N' : ℝ) < t := lt_of_lt_of_le hinv_lt (min_le_left _ _)
        have h2 : (p : ℝ) < (N' : ℝ) := by
          have : 1 < t * (N' : ℝ) := by rwa [div_lt_iff₀ hN'_pos] at h1
          nlinarith
        exact_mod_cast h2
      let q : ℕ := N' - p
      have hq1 : 1 ≤ q := by omega
      have hpq_eq : (p : ℝ) + (q : ℝ) = (N' : ℝ) := by
        have : p + q = N' := by omega
        exact_mod_cast this
      have hfrac_ge : s < (p : ℝ) / (N' : ℝ) := by rwa [lt_div_iff₀ hN'_pos]
      have hfrac_le : (p : ℝ) / (N' : ℝ) ≤ s + 1 / (N' : ℝ) := by
        rw [div_le_iff₀ hN'_pos]
        have : (s + 1 / (N' : ℝ)) * (N' : ℝ) = s * (N' : ℝ) + 1 := by field_simp [hN'_pos.ne']
        linarith
      have hqfrac : (q : ℝ) / (N' : ℝ) = 1 - (p : ℝ) / (N' : ℝ) := by
        field_simp [hN'_pos.ne']
        linarith
      have hpt_le : ((p : ℝ) * u + (q : ℝ) * v) / ((p : ℝ) + (q : ℝ)) ≤ s * u + t * v := by
        rw [hpq_eq, add_div, mul_div_right_comm, mul_div_right_comm, hqfrac]
        nlinarith
      have hpt_pos : 0 < ((p : ℝ) * u + (q : ℝ) * v) / ((p : ℝ) + (q : ℝ)) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        have hv_pos : 0 < v := hu.trans huv
        exact div_pos (add_pos (mul_pos hp_pos hu) (mul_pos hq_pos hv_pos)) (add_pos hp_pos hq_pos)
      have h1 := hanti _ _ hpt_pos hpt_le
      have h2 := hrat_conv u v hu (hu.trans huv) p q hp1 hq1
      rw [hpq_eq] at h1 h2
      have h3 : (p : ℝ) / (N' : ℝ) * L u + (q : ℝ) / (N' : ℝ) * L v ≤
          s * L u + t * L v + ε := by
        rw [hqfrac]
        have hq_le_t : 1 - (p : ℝ) / (N' : ℝ) ≤ t := by linarith
        have hLu_nn : 0 ≤ L u := hnn u hu
        have hLv_nn : 0 ≤ L v := hnn v (hu.trans huv)
        have hε_bound : (1 / (N' : ℝ)) * L u ≤ ε := by
          have hlt := lt_of_lt_of_le hinv_lt (min_le_right _ _)
          have hden : 0 < L u + 1 := by linarith
          have hlt' : (1 / (N' : ℝ)) * (L u + 1) < ε := (lt_div_iff₀ hden).mp hlt
          nlinarith
        nlinarith
      exact (h1.trans h2).trans h3
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hstep x y a b hx hxy hap hbp hab
    · have h1 : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
      have h2 : a * L x + b * L x = L x := by rw [← add_mul, hab, one_mul]
      rw [h1, h2]
    · rw [add_comm (a * x), add_comm (a * L x)]
      exact hstep y x b a hy hyx hbp hap (by linarith)
  have hcont : ContinuousOn L (Ioi 0) := by
    simpa [interior_Ioi] using hconv.continuousOn_interior
  have hzero : Tendsto L (𝓝[>] 0) atTop := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hlower_bound : ∀ x ∈ Ioo 0 (d : ℝ),
        -Real.log ((2 : ℝ) ^ d * (Real.exp 1 * x / (d : ℝ))) ≤ L x := by
      intro x hx
      have hterm_pos : 0 < Real.exp 1 * x / (d : ℝ) :=
        div_pos (mul_pos (Real.exp_pos 1) hx.1) hd_pos
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
      have hconst_lim : Tendsto (fun n : ℕ =>
          -Real.log ((2 : ℝ) ^ d * (Real.exp 1 * x / (d : ℝ))) -
            ((d : ℝ) * Real.log 2) / (n : ℝ))
          atTop (𝓝 (-Real.log ((2 : ℝ) ^ d * (Real.exp 1 * x / (d : ℝ))) - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at hconst_lim
      refine le_of_tendsto_of_tendsto hconst_lim (hL x hx.1) ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hch := lowerProb_le_union_chernoff hd hind hdist hx.1 hx.2 n
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hch
      rw [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hterm_pos.le _))] at hto
      change lowerProb μ weight n x ≤ _ at hto
      have hlog := Real.log_le_log (lowerProb_pos hd hind hdist hx.1 n) hto
      have hpow_eq : (2 : ℝ) ^ (d * (n + 1)) * (Real.exp 1 * x / (d : ℝ)) ^ n =
          (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (Real.exp 1 * x / (d : ℝ))) ^ n := by
        rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
        congr 2
        ring
      rw [hpow_eq, Real.log_mul h2d_pos.ne' (pow_pos (mul_pos h2d_pos hterm_pos) n).ne',
        Real.log_pow, Real.log_pow] at hlog
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      unfold negLogLowerProb
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
      linarith only [hlog]
    have hlim_rhs : Tendsto (fun x : ℝ => -Real.log ((2 : ℝ) ^ d * (Real.exp 1 * x / (d : ℝ))))
        (𝓝[>] 0) atTop := by
      have hmul : Tendsto (fun x : ℝ => (2 : ℝ) ^ d * (Real.exp 1 * x / (d : ℝ)))
          (𝓝[>] 0) (𝓝[>] 0) := by
        have hc : 0 < (2 : ℝ) ^ d * Real.exp 1 / (d : ℝ) := by positivity
        have hrew : (fun x : ℝ => (2 : ℝ) ^ d * (Real.exp 1 * x / (d : ℝ))) =
            fun x => ((2 : ℝ) ^ d * Real.exp 1 / (d : ℝ)) * x := by funext x; ring
        rw [hrew]
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun x : ℝ => ((2 : ℝ) ^ d * Real.exp 1 / (d : ℝ)) * x)
              (𝓝 0) (𝓝 (((2 : ℝ) ^ d * Real.exp 1 / (d : ℝ)) * 0)) :=
            tendsto_const_nhds.mul tendsto_id
          simpa using h0.mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun x hx => mul_pos hc hx
      exact (Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hmul
    refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ hlim_rhs
    have hIoo : Ioo 0 (d : ℝ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hd_pos
    exact Filter.eventually_of_mem hIoo hlower_bound
  exact ⟨hnn, hanti, hconv, hcont, hzero⟩

/-! ### 5D: Mean limit `c` and geometric-mean MGF upper-tail bound (`d ≥ 2`) -/

private lemma integrable_exp_mul_minWeight {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {a : ℝ} (ha0 : 0 ≤ a) (had : a < 1 / (d : ℝ)) (n : ℕ) :
    Integrable (fun ω => Real.exp (a * minWeight weight n ω)) μ := by
  let i0 : Fin d := ⟨0, hd⟩
  have hdom := (mgf_finset_sum hd hind hdist had (spineTree i0 n)).1
  refine hdom.mono' ((measurable_minWeight (fun e => (hdist e).1) n).const_mul a).exp.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (minWeight_le weight (spineTree_mem_rootedTrees i0 n) ω) ha0)

private lemma integrable_minWeight {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) :
    Integrable (minWeight weight n) μ := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  let i0 : Fin d := ⟨0, hd⟩
  have hdom : Integrable (fun ω => ∑ k : Fin n, weight (spineEdge i0 k.1) ω) μ := by
    refine integrable_finsetSum _ fun k _ => ?_
    have h1 := integrable_pow_expMeasure hr 1
    rw [← (hdist (spineEdge i0 k.1)).2] at h1
    have := (integrable_map_measure h1.aestronglyMeasurable (hdist _).1.aemeasurable).mp h1
    simpa [Function.comp_def] using this
  refine hdom.mono' (measurable_minWeight (fun e => (hdist e).1) n).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_minWeight hd hdist n] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg hω]
  exact minWeight_le_spine weight i0 n ω

private lemma integrable_sq_minWeight {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) :
    Integrable (fun ω => (minWeight weight n ω) ^ 2) μ := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  let i0 : Fin d := ⟨0, hd⟩
  have hdom : Integrable (fun ω => (n : ℝ) * ∑ k : Fin n, (weight (spineEdge i0 k.1) ω) ^ 2) μ := by
    refine (integrable_finsetSum _ fun k _ => ?_).const_mul (n : ℝ)
    have h2 := integrable_pow_expMeasure hr 2
    rw [← (hdist (spineEdge i0 k.1)).2] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable (hdist _).1.aemeasurable).mp h2
  refine hdom.mono' ((measurable_minWeight (fun e => (hdist e).1) n).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_minWeight hd hdist n] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := pow_le_pow_left₀ hω (minWeight_le_spine weight i0 n ω) 2
  have hcs : (∑ k : Fin n, weight (spineEdge i0 k.1) ω) ^ 2 ≤
      (n : ℝ) * ∑ k : Fin n, (weight (spineEdge i0 k.1) ω) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => weight (spineEdge i0 k.1) ω)
    simpa using this
  exact h1.trans hcs

private lemma integral_minWeight_shiftWeight {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (w : List (Fin d)) (n : ℕ) :
    ∫ ω, minWeight (shiftWeight weight w) n ω ∂μ = meanMinWeight μ weight n := by
  have hsw_meas : Measurable (minWeight (shiftWeight weight w) n) :=
    measurable_minWeight (fun e => (hdist (shiftEdge w e)).1) n
  have hw_meas : Measurable (minWeight weight n) :=
    measurable_minWeight (fun e => (hdist e).1) n
  have h1 := integral_map (μ := μ) hsw_meas.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
  have h2 := integral_map (μ := μ) hw_meas.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
  rw [map_minWeight_shiftWeight hd hind hdist w n] at h1
  exact h1.symm.trans h2

private lemma integral_exp_minWeight_shiftWeight {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (w : List (Fin d)) (a : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (a * minWeight (shiftWeight weight w) n ω) ∂μ = mgfMinWeight μ weight a n := by
  have hsw_meas : Measurable (minWeight (shiftWeight weight w) n) :=
    measurable_minWeight (fun e => (hdist (shiftEdge w e)).1) n
  have hw_meas : Measurable (minWeight weight n) :=
    measurable_minWeight (fun e => (hdist e).1) n
  have hf_meas : Measurable (fun x : ℝ => Real.exp (a * x)) := by fun_prop
  have h1 := integral_map (μ := μ) hsw_meas.aemeasurable hf_meas.aestronglyMeasurable
  have h2 := integral_map (μ := μ) hw_meas.aemeasurable hf_meas.aestronglyMeasurable
  rw [map_minWeight_shiftWeight hd hind hdist w n] at h1
  exact h1.symm.trans h2

private lemma integral_weight_edge {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (e : Edge d) :
    ∫ ω, weight e ω ∂μ = (d : ℝ) := by
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  have h := integral_map (μ := μ) (hdist e).1.aemeasurable (measurable_id (α := ℝ)).aestronglyMeasurable
  rw [(hdist e).2] at h
  calc ∫ ω, weight e ω ∂μ = ∫ x : ℝ, x ∂expMeasure (1 / (d : ℝ)) := h.symm
    _ = 1 / (1 / (d : ℝ)) := integral_id_expMeasure hr
    _ = (d : ℝ) := one_div_one_div _

private lemma meanMinWeight_subadditive {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    Subadditive (subaddShift (meanMinWeight μ weight) (d : ℝ)) := by
  have hd : 0 < d := by omega
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  let i0 : Fin d := ⟨0, hd⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hint_e : ∀ e : Edge d, Integrable (weight e) μ := by
    intro e
    have h1 := integrable_pow_expMeasure hr 1
    rw [← (hdist e).2] at h1
    have := (integrable_map_measure h1.aestronglyMeasurable (hdist e).1.aemeasurable).mp h1
    simpa [Function.comp_def] using this
  have hdist_sh : ∀ w e, Measurable (shiftWeight weight w e) ∧
      Measure.map (shiftWeight weight w e) μ = expMeasure (1 / (d : ℝ)) := fun w e =>
    hdist (shiftEdge w e)
  refine subaddShift_subadditive ?_ ?_ ?_
  · unfold meanMinWeight
    simp [minWeight_zero]
  · intro n
    unfold meanMinWeight
    have hint_rhs : Integrable (fun ω => weight (rootEdge i0) ω + minWeight (shiftWeight weight [i0]) n ω) μ :=
      (hint_e (rootEdge i0)).add (integrable_minWeight hd (hdist_sh [i0]) n)
    have hle := integral_mono (integrable_minWeight hd hdist (n + 1)) hint_rhs
      (minWeight_succ_le hd weight i0 n)
    rw [integral_add (hint_e (rootEdge i0)) (integrable_minWeight hd (hdist_sh [i0]) n),
      integral_weight_edge hd hdist (rootEdge i0),
      integral_minWeight_shiftWeight hd hind hdist [i0] n] at hle
    unfold meanMinWeight at hle
    linarith only [hle]
  · intro m n
    unfold meanMinWeight
    have h12 : Integrable (fun ω => weight (rootEdge i0) ω + weight (rootEdge i1) ω) μ :=
      (hint_e (rootEdge i0)).add (hint_e (rootEdge i1))
    have h123 : Integrable (fun ω => (weight (rootEdge i0) ω + weight (rootEdge i1) ω) +
        minWeight (shiftWeight weight [i0]) m ω) μ :=
      h12.add (integrable_minWeight hd (hdist_sh [i0]) m)
    have hint_rhs : Integrable (fun ω => ((weight (rootEdge i0) ω + weight (rootEdge i1) ω) +
        minWeight (shiftWeight weight [i0]) m ω) + minWeight (shiftWeight weight [i1]) n ω) μ :=
      h123.add (integrable_minWeight hd (hdist_sh [i1]) n)
    have hle := integral_mono (integrable_minWeight hd hdist (m + n + 2)) hint_rhs
      (minWeight_add_two_le hd weight h01 m n)
    rw [integral_add h123 (integrable_minWeight hd (hdist_sh [i1]) n),
      integral_add h12 (integrable_minWeight hd (hdist_sh [i0]) m),
      integral_add (hint_e (rootEdge i0)) (hint_e (rootEdge i1)),
      integral_weight_edge hd hdist (rootEdge i0),
      integral_weight_edge hd hdist (rootEdge i1),
      integral_minWeight_shiftWeight hd hind hdist [i0] m,
      integral_minWeight_shiftWeight hd hind hdist [i1] n] at hle
    unfold meanMinWeight at hle
    linarith only [hle]

private lemma meanMinWeight_nonneg {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (n : ℕ) :
    0 ≤ meanMinWeight μ weight n :=
  integral_nonneg_of_ae (ae_nonneg_minWeight hd hdist n)

private lemma limitConst_pos {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {c : ℝ} (hc : Tendsto (fun n : ℕ => meanMinWeight μ weight n / (n : ℝ)) atTop (𝓝 c)) :
    0 < c := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let x0 : ℝ := (d : ℝ) / ((2 : ℝ) ^ (d + 1) * Real.exp 1)
  have hx0_pos : 0 < x0 := by positivity
  have hx0_lt_d : x0 < (d : ℝ) := by
    simp only [x0]
    have hgt1 : 1 < (2 : ℝ) ^ (d + 1) * Real.exp 1 := by
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      nlinarith
    exact div_lt_self hd_pos hgt1
  have hge_half : ∀ᶠ n : ℕ in atTop, x0 / 2 ≤ meanMinWeight μ weight n / (n : ℝ) := by
    have hprob_zero : Tendsto (fun n : ℕ => (2 : ℝ) ^ d * ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ d)
    filter_upwards [eventually_ge_atTop 1,
      hprob_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hhalf
    have hch := lowerProb_le_union_chernoff hd hind hdist hx0_pos hx0_lt_d n
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hch
    rw [ENNReal.toReal_ofReal (by positivity)] at hto
    have hsimp : (2 : ℝ) ^ (d * (n + 1)) * (Real.exp 1 * x0 / (d : ℝ)) ^ n =
        (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ n := by
      have hratio : Real.exp 1 * x0 / (d : ℝ) = ((2 : ℝ) ^ (d + 1))⁻¹ := by
        simp only [x0]
        field_simp [hd_pos.ne', (Real.exp_pos 1).ne']
      rw [hratio, inv_pow, show d * (n + 1) = d + d * n by ring, pow_add, pow_mul,
        pow_succ, mul_pow, mul_inv, one_div, inv_pow]
      have h2dn : ((2 : ℝ) ^ d) ^ n ≠ 0 := by positivity
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2dn, h2n]
    rw [hsimp] at hto
    have hcompl_ge : (1 / 2 : ℝ) ≤ (μ {ω | (n : ℝ) * x0 < minWeight weight n ω}).toReal := by
      have hmeas : MeasurableSet {ω | minWeight weight n ω ≤ (n : ℝ) * x0} :=
        measurableSet_le (measurable_minWeight (fun e => (hdist e).1) n) measurable_const
      have hce : {ω | (n : ℝ) * x0 < minWeight weight n ω} =
          {ω | minWeight weight n ω ≤ (n : ℝ) * x0}ᶜ := by
        ext ω; simp [not_le]
      rw [hce, prob_compl_eq_one_sub hmeas, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
      linarith
    have hmarkov : ((n : ℝ) * x0) * (μ {ω | (n : ℝ) * x0 ≤ minWeight weight n ω}).toReal ≤
        meanMinWeight μ weight n := by
      simpa [Measure.real, meanMinWeight] using
        mul_meas_ge_le_integral_of_nonneg (ae_nonneg_minWeight hd hdist n)
          (integrable_minWeight hd hdist n) ((n : ℝ) * x0)
    have hmono : (μ {ω | (n : ℝ) * x0 < minWeight weight n ω}).toReal ≤
        (μ {ω | (n : ℝ) * x0 ≤ minWeight weight n ω}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => le_of_lt (mem_ofPred_eq.mp hω))
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnx_pos : 0 < (n : ℝ) * x0 := mul_pos hn' hx0_pos
    have hstep := mul_le_mul_of_nonneg_left (hcompl_ge.trans hmono) hnx_pos.le
    rw [le_div_iff₀ hn']
    linarith only [hstep, hmarkov]
  have hle_c := ge_of_tendsto hc hge_half
  linarith [half_pos hx0_pos]

private lemma mgfMinWeight_ge_one {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {a : ℝ} (ha : 0 ≤ a) {n : ℕ}
    (hint : Integrable (fun ω => Real.exp (a * minWeight weight n ω)) μ) :
    1 ≤ mgfMinWeight μ weight a n := by
  unfold mgfMinWeight
  have hle := integral_mono_ae (integrable_const (1 : ℝ)) hint
    ((ae_nonneg_minWeight hd hdist n).mono fun ω hω =>
      Real.one_le_exp (mul_nonneg ha hω))
  simpa using hle

private lemma logMgfMinWeight_subadditive {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {a : ℝ} (ha0 : 0 < a) (had : a < 1 / (d : ℝ)) :
    Subadditive (subaddShift (logMgfMinWeight μ weight a) (-Real.log (1 - (d : ℝ) * a))) := by
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have h1mda : 0 < 1 - (d : ℝ) * a := by
    have : (d : ℝ) * a < 1 := by rwa [lt_div_iff₀' hd_pos] at had
    linarith
  let i0 : Fin d := ⟨0, hd⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hdist_sh : ∀ w e, Measurable (shiftWeight weight w e) ∧
      Measure.map (shiftWeight weight w e) μ = expMeasure (1 / (d : ℝ)) := fun w e =>
    hdist (shiftEdge w e)
  have hind_sh : ∀ w, iIndepFun (shiftWeight weight w) μ := fun w => by
    change iIndepFun (fun e => weight (shiftEdge w e)) μ
    exact hind.precomp (shiftEdge_injective w)
  have hmgf_edge : ∀ e : Edge d, Integrable (fun ω => Real.exp (a * weight e ω)) μ ∧
      ∫ ω, Real.exp (a * weight e ω) ∂μ = 1 / (1 - (d : ℝ) * a) := by
    intro e
    have hint0 := integrable_exp_mul_expMeasure hr had
    rw [← (hdist e).2] at hint0
    have hint := (integrable_map_measure hint0.aestronglyMeasurable (hdist e).1.aemeasurable).mp hint0
    refine ⟨hint, ?_⟩
    have hm := integral_map (μ := μ) (hdist e).1.aemeasurable
      (by fun_prop : Measurable (fun x : ℝ => Real.exp (a * x))).aestronglyMeasurable
    rw [(hdist e).2, integral_exp_mul_expMeasure hr had] at hm
    rw [← hm]
    field_simp [hd_pos.ne', h1mda.ne']
  refine subaddShift_subadditive ?_ ?_ ?_
  · unfold logMgfMinWeight mgfMinWeight
    simp [minWeight_zero]
  · intro n
    obtain ⟨F, hF_meas, hF_eval⟩ := minWeight_as_block_fn hd [i0] n
    have hdisj : Disjoint ({rootEdge i0} : Finset (Edge d))
        ((edgesUpTo d n).image (shiftEdge [i0])) := by
      rw [Finset.disjoint_singleton_left]
      intro hm
      rcases Finset.mem_image.mp hm with ⟨e, _, hEq⟩
      have hlen := congrArg (fun x : Edge d => x.val.length) hEq
      simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
      have := List.length_pos_iff.mpr e.2; omega
    have hind2 := block_indepFun hind (fun e => (hdist e).1) hdisj
      (F := fun u : ({rootEdge i0} : Finset (Edge d)) → ℝ =>
        Real.exp (a * u ⟨rootEdge i0, Finset.mem_singleton_self _⟩))
      (G := fun u : (edgesUpTo d n).image (shiftEdge [i0]) → ℝ =>
        Real.exp (a * F u))
      ((measurable_const.mul (measurable_pi_apply _)).exp)
      ((measurable_const.mul hF_meas).exp)
    have hF_fun : (fun ω => Real.exp (a * F (fun e => weight e.1 ω))) =
        fun ω => Real.exp (a * minWeight (shiftWeight weight [i0]) n ω) :=
      funext fun ω => by rw [← hF_eval weight ω]
    rw [hF_fun] at hind2
    have hint_sh := integrable_exp_mul_minWeight hd (hind_sh [i0]) (hdist_sh [i0]) ha0.le had n
    have hint_prod := hind2.integrable_mul (hmgf_edge (rootEdge i0)).1 hint_sh
    have hint_lhs := integrable_exp_mul_minWeight hd hind hdist ha0.le had (n + 1)
    have hle_int := integral_mono hint_lhs hint_prod fun ω => by
      dsimp only [Pi.mul_apply]
      have h1 := minWeight_succ_le hd weight i0 n ω
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 ha0.le)
    dsimp only [Pi.mul_apply] at hle_int
    rw [hind2.integral_fun_mul_eq_mul_integral (hmgf_edge _).1.aestronglyMeasurable
      hint_sh.aestronglyMeasurable, (hmgf_edge _).2,
      integral_exp_minWeight_shiftWeight hd hind hdist [i0] a n] at hle_int
    have hpos_lhs : 0 < mgfMinWeight μ weight a (n + 1) :=
      lt_of_lt_of_le zero_lt_one (mgfMinWeight_ge_one hd hdist ha0.le hint_lhs)
    have hpos_n : 0 < mgfMinWeight μ weight a n :=
      lt_of_lt_of_le zero_lt_one (mgfMinWeight_ge_one hd hdist ha0.le
        (integrable_exp_mul_minWeight hd hind hdist ha0.le had n))
    have hlog := Real.log_le_log hpos_lhs hle_int
    rw [Real.log_mul (one_div_pos.mpr h1mda).ne' hpos_n.ne', one_div, Real.log_inv] at hlog
    unfold logMgfMinWeight
    linarith
  · intro m n
    obtain ⟨F0, hF0_meas, hF0_eval⟩ := minWeight_as_block_fn hd [i0] m
    obtain ⟨F1, hF1_meas, hF1_eval⟩ := minWeight_as_block_fn hd [i1] n
    let S : Fin 4 → Finset (Edge d)
      | 0 => {rootEdge i0}
      | 1 => {rootEdge i1}
      | 2 => (edgesUpTo d m).image (shiftEdge [i0])
      | 3 => (edgesUpTo d n).image (shiftEdge [i1])
    have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) S := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro e hex hey
      have hh : ∀ k : Fin 4, e ∈ S k →
          (k = 0 ∧ e = rootEdge i0) ∨ (k = 1 ∧ e = rootEdge i1) ∨
          (k = 2 ∧ e.val.head e.2 = i0 ∧ 2 ≤ e.val.length) ∨
          (k = 3 ∧ e.val.head e.2 = i1 ∧ 2 ≤ e.val.length) := by
        intro k hk
        fin_cases k
        · exact Or.inl ⟨rfl, Finset.mem_singleton.mp hk⟩
        · exact Or.inr (Or.inl ⟨rfl, Finset.mem_singleton.mp hk⟩)
        · rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩
          have := List.length_pos_iff.mpr u.2
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [shiftEdge]; omega⟩))
        · rcases Finset.mem_image.mp hk with ⟨u, _, rfl⟩
          have := List.length_pos_iff.mpr u.2
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by simp [shiftEdge]; omega⟩))
      rcases hh x hex with ⟨rfl, ha0⟩ | ⟨rfl, ha1⟩ | ⟨rfl, hha, hla⟩ | ⟨rfl, hha, hla⟩ <;>
      rcases hh y hey with ⟨rfl, hb0⟩ | ⟨rfl, hb1⟩ | ⟨rfl, hhb, hlb⟩ | ⟨rfl, hhb, hlb⟩
      · exact hxy rfl
      · exact h01 (by have := congrArg (fun z : Edge d => z.val.head z.2) (ha0.symm.trans hb1); exact this)
      · rw [ha0] at hlb; simp [rootEdge] at hlb
      · rw [ha0] at hlb; simp [rootEdge] at hlb
      · exact h01 (by have := congrArg (fun z : Edge d => z.val.head z.2) (hb0.symm.trans ha1); exact this)
      · exact hxy rfl
      · rw [ha1] at hlb; simp [rootEdge] at hlb
      · rw [ha1] at hlb; simp [rootEdge] at hlb
      · rw [hb0] at hla; simp [rootEdge] at hla
      · rw [hb1] at hla; simp [rootEdge] at hla
      · exact hxy rfl
      · exact h01 (hha.symm.trans hhb)
      · rw [hb0] at hla; simp [rootEdge] at hla
      · rw [hb1] at hla; simp [rootEdge] at hla
      · exact h01 (hhb.symm.trans hha)
      · exact hxy rfl
    let G : ∀ k : Fin 4, (S k → ℝ) → ℝ
      | 0 => fun u => Real.exp (a * u ⟨rootEdge i0, Finset.mem_singleton_self _⟩)
      | 1 => fun u => Real.exp (a * u ⟨rootEdge i1, Finset.mem_singleton_self _⟩)
      | 2 => fun u => Real.exp (a * F0 u)
      | 3 => fun u => Real.exp (a * F1 u)
    have hG_meas : ∀ k ∈ (Finset.univ : Finset (Fin 4)), Measurable (G k) := by
      intro k _
      fin_cases k
      · exact (measurable_const.mul (measurable_pi_apply _)).exp
      · exact (measurable_const.mul (measurable_pi_apply _)).exp
      · exact (measurable_const.mul hF0_meas).exp
      · exact (measurable_const.mul hF1_meas).exp
    have hG_int : ∀ k ∈ (Finset.univ : Finset (Fin 4)),
        Integrable (fun ω => G k (fun e => weight e.1 ω)) μ := by
      intro k _
      fin_cases k
      · exact (hmgf_edge (rootEdge i0)).1
      · exact (hmgf_edge (rootEdge i1)).1
      · change Integrable (fun ω => Real.exp (a * F0 (fun e => weight e.1 ω))) μ
        simp_rw [← hF0_eval weight]
        exact integrable_exp_mul_minWeight hd (hind_sh [i0]) (hdist_sh [i0]) ha0.le had m
      · change Integrable (fun ω => Real.exp (a * F1 (fun e => weight e.1 ω))) μ
        simp_rw [← hF1_eval weight]
        exact integrable_exp_mul_minWeight hd (hind_sh [i1]) (hdist_sh [i1]) ha0.le had n
    obtain ⟨hint_prod, hval_prod⟩ := block_integrable_and_integral_prod hind (fun e => (hdist e).1)
      (Finset.univ : Finset (Fin 4)) S hdisj G hG_meas hG_int
    have hint_lhs := integrable_exp_mul_minWeight hd hind hdist ha0.le had (m + n + 2)
    have hle_int := integral_mono hint_lhs hint_prod fun ω => by
      rw [Fin.prod_univ_four]
      dsimp only [G]
      rw [← hF0_eval weight ω, ← hF1_eval weight ω, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left (minWeight_add_two_le hd weight h01 m n ω) ha0.le
      linarith only [h1]
    rw [hval_prod, Fin.prod_univ_four] at hle_int
    have hi0 : ∫ ω, G 0 (fun e => weight e.1 ω) ∂μ = 1 / (1 - (d : ℝ) * a) := (hmgf_edge _).2
    have hi1 : ∫ ω, G 1 (fun e => weight e.1 ω) ∂μ = 1 / (1 - (d : ℝ) * a) := (hmgf_edge _).2
    have hi2 : ∫ ω, G 2 (fun e => weight e.1 ω) ∂μ = mgfMinWeight μ weight a m := by
      change ∫ ω, Real.exp (a * F0 (fun e => weight e.1 ω)) ∂μ = _
      simp_rw [← hF0_eval weight]
      exact integral_exp_minWeight_shiftWeight hd hind hdist [i0] a m
    have hi3 : ∫ ω, G 3 (fun e => weight e.1 ω) ∂μ = mgfMinWeight μ weight a n := by
      change ∫ ω, Real.exp (a * F1 (fun e => weight e.1 ω)) ∂μ = _
      simp_rw [← hF1_eval weight]
      exact integral_exp_minWeight_shiftWeight hd hind hdist [i1] a n
    rw [hi0, hi1, hi2, hi3] at hle_int
    have hpos_lhs : 0 < mgfMinWeight μ weight a (m + n + 2) :=
      lt_of_lt_of_le zero_lt_one (mgfMinWeight_ge_one hd hdist ha0.le hint_lhs)
    have hpos_m : 0 < mgfMinWeight μ weight a m :=
      lt_of_lt_of_le zero_lt_one (mgfMinWeight_ge_one hd hdist ha0.le
        (integrable_exp_mul_minWeight hd hind hdist ha0.le had m))
    have hpos_n : 0 < mgfMinWeight μ weight a n :=
      lt_of_lt_of_le zero_lt_one (mgfMinWeight_ge_one hd hdist ha0.le
        (integrable_exp_mul_minWeight hd hind hdist ha0.le had n))
    have hlog := Real.log_le_log hpos_lhs hle_int
    have h1r := one_div_pos.mpr h1mda
    rw [Real.log_mul (mul_pos (mul_pos h1r h1r) hpos_m).ne' hpos_n.ne',
      Real.log_mul (mul_pos h1r h1r).ne' hpos_m.ne',
      Real.log_mul h1r.ne' h1r.ne', one_div, Real.log_inv] at hlog
    unfold logMgfMinWeight
    linarith

private lemma mgf_geom_step {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (n : ℕ) :
    Integrable (fun ω => Real.exp (θ * minWeight weight (n + 1) ω)) μ ∧
      mgfMinWeight μ weight θ (n + 1) ≤
        (1 / (1 - θ)) ^ d * (mgfMinWeight μ weight (θ / (d : ℝ)) n) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have hθd_pos : 0 < θ / (d : ℝ) := div_pos hθ0 hd_pos
  have hθd_lt : θ / (d : ℝ) < 1 / (d : ℝ) := div_lt_div_of_pos_right hθ1 hd_pos
  have hdist_sh : ∀ w e, Measurable (shiftWeight weight w e) ∧
      Measure.map (shiftWeight weight w e) μ = expMeasure (1 / (d : ℝ)) := fun w e =>
    hdist (shiftEdge w e)
  have hind_sh : ∀ w, iIndepFun (shiftWeight weight w) μ := fun w => by
    change iIndepFun (fun e => weight (shiftEdge w e)) μ
    exact hind.precomp (shiftEdge_injective w)
  have hF_all : ∀ i : Fin d, ∃ F : ((edgesUpTo d n).image (shiftEdge [i]) → ℝ) → ℝ,
      Measurable F ∧ ∀ ω : Ω, minWeight (shiftWeight weight [i]) n ω = F (fun e => weight e.1 ω) := by
    intro i
    obtain ⟨F, hFm, hFe⟩ := minWeight_as_block_fn hd [i] n
    exact ⟨F, hFm, fun ω => hFe weight ω⟩
  choose Fi hFi_meas hFi_eval using hF_all
  let S : Fin d → Finset (Edge d) := fun i =>
    insert (rootEdge i) ((edgesUpTo d n).image (shiftEdge [i]))
  have hdisj : PairwiseDisjoint ((Finset.univ : Finset (Fin d)) : Set (Fin d)) S := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    have hh : ∀ idx, e ∈ S idx → e.val.head e.2 = idx := by
      intro idx hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · rfl
      · rcases Finset.mem_image.mp hm' with ⟨u, _, rfl⟩; rfl
    exact hij ((hh i hei).symm.trans (hh j hej))
  let G : ∀ i : Fin d, (S i → ℝ) → ℝ := fun i u =>
    Real.exp ((θ / (d : ℝ)) * u ⟨rootEdge i, Finset.mem_insert_self _ _⟩) *
      Real.exp ((θ / (d : ℝ)) * Fi i (fun e => u ⟨e.1, Finset.mem_insert_of_mem e.2⟩))
  have hG_meas : ∀ i ∈ (Finset.univ : Finset (Fin d)), Measurable (G i) := by
    intro i _
    have h1 : Measurable (fun u : S i → ℝ =>
        Real.exp ((θ / (d : ℝ)) * u ⟨rootEdge i, Finset.mem_insert_self _ _⟩)) :=
      (measurable_const.mul (measurable_pi_apply _)).exp
    have h2 : Measurable (fun u : S i → ℝ =>
        Real.exp ((θ / (d : ℝ)) * Fi i (fun e => u ⟨e.1, Finset.mem_insert_of_mem e.2⟩))) :=
      (measurable_const.mul ((hFi_meas i).comp
        (measurable_pi_lambda _ fun e => measurable_pi_apply _))).exp
    exact h1.mul h2
  have hbranch : ∀ i : Fin d,
      Integrable (fun ω => G i (fun e => weight e.1 ω)) μ ∧
      ∫ ω, G i (fun e => weight e.1 ω) ∂μ = (1 / (1 - θ)) * mgfMinWeight μ weight (θ / (d : ℝ)) n := by
    intro i
    have hdisj_i : Disjoint ({rootEdge i} : Finset (Edge d))
        ((edgesUpTo d n).image (shiftEdge [i])) := by
      rw [Finset.disjoint_singleton_left]
      intro hm
      rcases Finset.mem_image.mp hm with ⟨e, _, hEq⟩
      have hlen := congrArg (fun x : Edge d => x.val.length) hEq
      simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
      have := List.length_pos_iff.mpr e.2; omega
    have hind_i := block_indepFun hind (fun e => (hdist e).1) hdisj_i
      (F := fun u : ({rootEdge i} : Finset (Edge d)) → ℝ =>
        Real.exp ((θ / (d : ℝ)) * u ⟨rootEdge i, Finset.mem_singleton_self _⟩))
      (G := fun u : (edgesUpTo d n).image (shiftEdge [i]) → ℝ =>
        Real.exp ((θ / (d : ℝ)) * Fi i u))
      ((measurable_const.mul (measurable_pi_apply _)).exp)
      ((measurable_const.mul (hFi_meas i)).exp)
    have hFi_fun : (fun ω => Real.exp ((θ / (d : ℝ)) * Fi i (fun e => weight e.1 ω))) =
        fun ω => Real.exp ((θ / (d : ℝ)) * minWeight (shiftWeight weight [i]) n ω) :=
      funext fun ω => by rw [← hFi_eval i ω]
    rw [hFi_fun] at hind_i
    have hint1 : Integrable (fun ω => Real.exp ((θ / (d : ℝ)) * weight (rootEdge i) ω)) μ := by
      have h0 := integrable_exp_mul_expMeasure hr hθd_lt
      rw [← (hdist (rootEdge i)).2] at h0
      exact (integrable_map_measure h0.aestronglyMeasurable (hdist _).1.aemeasurable).mp h0
    have hint2 := integrable_exp_mul_minWeight hd (hind_sh [i]) (hdist_sh [i]) hθd_pos.le hθd_lt n
    have hG_eq : (fun ω => G i (fun e => weight e.1 ω)) =
        fun ω => Real.exp ((θ / (d : ℝ)) * weight (rootEdge i) ω) *
          Real.exp ((θ / (d : ℝ)) * minWeight (shiftWeight weight [i]) n ω) :=
      funext fun ω => by simp only [G, ← hFi_eval i ω]
    rw [hG_eq]
    refine ⟨hind_i.integrable_mul hint1 hint2, ?_⟩
    rw [hind_i.integral_fun_mul_eq_mul_integral hint1.aestronglyMeasurable hint2.aestronglyMeasurable,
      integral_exp_minWeight_shiftWeight hd hind hdist [i] (θ / (d : ℝ)) n]
    congr 1
    have hm := integral_map (μ := μ) (hdist (rootEdge i)).1.aemeasurable
      (by fun_prop : Measurable (fun x : ℝ => Real.exp ((θ / (d : ℝ)) * x))).aestronglyMeasurable
    rw [(hdist (rootEdge i)).2, integral_exp_mul_expMeasure hr hθd_lt] at hm
    rw [← hm]
    have h1mθ : 1 - θ ≠ 0 := by linarith
    field_simp [hd_pos.ne', h1mθ]
  obtain ⟨hint_prod, hval_prod⟩ := block_integrable_and_integral_prod hind (fun e => (hdist e).1)
    (Finset.univ : Finset (Fin d)) S hdisj G hG_meas (fun i _ => (hbranch i).1)
  have hpointwise : ∀ ω : Ω, Real.exp (θ * minWeight weight (n + 1) ω) ≤
      ∏ i : Fin d, G i (fun e => weight e.1 ω) := by
    intro ω
    have hsum_le : θ * minWeight weight (n + 1) ω ≤
        ∑ i : Fin d, ((θ / (d : ℝ)) * weight (rootEdge i) ω +
          (θ / (d : ℝ)) * minWeight (shiftWeight weight [i]) n ω) := by
      have h1 : ∀ i : Fin d, (θ / (d : ℝ)) * minWeight weight (n + 1) ω ≤
          (θ / (d : ℝ)) * weight (rootEdge i) ω +
          (θ / (d : ℝ)) * minWeight (shiftWeight weight [i]) n ω := by
        intro i
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (minWeight_succ_le hd weight i n ω) hθd_pos.le
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have hEq : (d : ℝ) * (θ / (d : ℝ) * minWeight weight (n + 1) ω) =
          θ * minWeight weight (n + 1) ω := by field_simp [hd_pos.ne']
      linarith
    calc Real.exp (θ * minWeight weight (n + 1) ω)
        ≤ Real.exp (∑ i : Fin d, ((θ / (d : ℝ)) * weight (rootEdge i) ω +
            (θ / (d : ℝ)) * minWeight (shiftWeight weight [i]) n ω)) := Real.exp_le_exp.mpr hsum_le
      _ = ∏ i : Fin d, Real.exp ((θ / (d : ℝ)) * weight (rootEdge i) ω +
            (θ / (d : ℝ)) * minWeight (shiftWeight weight [i]) n ω) := Real.exp_sum _ _
      _ = ∏ i : Fin d, G i (fun e => weight e.1 ω) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Real.exp_add]
          simp only [G, ← hFi_eval i ω]
  have hint_lhs : Integrable (fun ω => Real.exp (θ * minWeight weight (n + 1) ω)) μ := by
    refine hint_prod.mono' ((measurable_minWeight (fun e => (hdist e).1) (n + 1)).const_mul θ).exp.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpointwise ω
  refine ⟨hint_lhs, ?_⟩
  have hle := integral_mono hint_lhs hint_prod hpointwise
  rw [hval_prod] at hle
  refine hle.trans_eq ?_
  rw [Finset.prod_congr rfl fun i _ => (hbranch i).2, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow]

private lemma mgf_geom_iter {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      Integrable (fun ω => Real.exp (θ * minWeight weight (n + k) ω)) μ ∧
      mgfMinWeight μ weight θ (n + k) ≤
        C * (mgfMinWeight μ weight (θ / (d : ℝ) ^ k) n) ^ (d ^ k) := by
  induction k generalizing θ with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h1mθ : 0 < 1 - θ := by linarith
      refine ⟨(1 / (1 - θ)) ^ d, by positivity, fun n => ?_⟩
      simpa using mgf_geom_step hd hind hdist hθ0 hθ1 n
    | succ m =>
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hθd0 : 0 < θ / (d : ℝ) := div_pos hθ0 hd_pos
      have hθd1 : θ / (d : ℝ) < 1 := by
        have h1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        rw [div_lt_one hd_pos]
        linarith
      obtain ⟨C1, hC1_pos, hC1⟩ := ih hθd0 hθd1 (Nat.succ_le_succ (Nat.zero_le m))
      have h1mθ : 0 < 1 - θ := by linarith
      refine ⟨(1 / (1 - θ)) ^ d * C1 ^ d, by positivity, fun n => ?_⟩
      have hstep := mgf_geom_step hd hind hdist hθ0 hθ1 (n + (m + 1))
      have hidx : n + (m + 1 + 1) = (n + (m + 1)) + 1 := by omega
      rw [hidx]
      refine ⟨hstep.1, ?_⟩
      have hinner := (hC1 n).2
      have hnn_inner : 0 ≤ mgfMinWeight μ weight (θ / (d : ℝ)) (n + (m + 1)) :=
        integral_nonneg fun _ => (Real.exp_pos _).le
      have hpow_le := pow_le_pow_left₀ hnn_inner hinner d
      calc mgfMinWeight μ weight θ ((n + (m + 1)) + 1)
          ≤ (1 / (1 - θ)) ^ d * (mgfMinWeight μ weight (θ / (d : ℝ)) (n + (m + 1))) ^ d := hstep.2
        _ ≤ (1 / (1 - θ)) ^ d *
              (C1 * (mgfMinWeight μ weight ((θ / (d : ℝ)) / (d : ℝ) ^ (m + 1)) n) ^ (d ^ (m + 1))) ^ d :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (1 / (1 - θ)) ^ d * C1 ^ d *
              (mgfMinWeight μ weight (θ / (d : ℝ) ^ (m + 1 + 1)) n) ^ (d ^ (m + 1 + 1)) := by
            rw [mul_pow, ← pow_mul, div_div, ← pow_succ', ← pow_succ]
            ring

private lemma logMgf_le_linear_plus_sq {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ α : ℝ, 0 < α → α ≤ 1 / (4 * (d : ℝ)) →
      logMgfMinWeight μ weight α m ≤ α * meanMinWeight μ weight m + α ^ 2 * K := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let r : ℝ := 1 / (2 * (d : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 / (d : ℝ) := by
    simp only [r]
    exact one_div_lt_one_div_of_lt hd_pos (by linarith)
  have hint_r := integrable_exp_mul_minWeight hd hind hdist hr_pos.le hr_lt m
  let K : ℝ := (8 / r ^ 2) * mgfMinWeight μ weight r m
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨K, hK_nn, fun α hα0 hαle => ?_⟩
  have hα_lt : α < 1 / (d : ℝ) := lt_of_le_of_lt hαle (one_div_lt_one_div_of_lt hd_pos (by linarith))
  have hint_α := integrable_exp_mul_minWeight hd hind hdist hα0.le hα_lt m
  have hint_m := integrable_minWeight hd hdist m
  have hint_rhs : Integrable (fun ω => 1 + α * minWeight weight m ω +
      α ^ 2 * ((8 / r ^ 2) * Real.exp (r * minWeight weight m ω))) μ :=
    ((integrable_const 1).add (hint_m.const_mul α)).add ((hint_r.const_mul (8 / r ^ 2)).const_mul (α ^ 2))
  have hpt : ∀ᵐ ω ∂μ, Real.exp (α * minWeight weight m ω) ≤
      1 + α * minWeight weight m ω + α ^ 2 * ((8 / r ^ 2) * Real.exp (r * minWeight weight m ω)) := by
    filter_upwards [ae_nonneg_minWeight hd hdist m] with ω hω
    have h1 := exp_le_one_add_add_sq_mul_exp (mul_nonneg hα0.le hω)
    have hα_r2 : α ≤ r / 2 := by
      have hr2 : r / 2 = 1 / (4 * (d : ℝ)) := by simp only [r]; ring
      linarith only [hαle, hr2]
    have h2 : (α * minWeight weight m ω) ^ 2 * Real.exp (α * minWeight weight m ω) ≤
        α ^ 2 * ((8 / r ^ 2) * Real.exp (r * minWeight weight m ω)) := by
      rw [mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
      have hexp_le : Real.exp (α * minWeight weight m ω) ≤ Real.exp (r / 2 * minWeight weight m ω) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_r2 hω)
      exact (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)).trans
        (sq_mul_exp_half_le hr_pos hω)
    linarith
  have hmgf_le : mgfMinWeight μ weight α m ≤ 1 + α * meanMinWeight μ weight m + α ^ 2 * K := by
    have h12 : Integrable (fun ω => (1 : ℝ) + α * minWeight weight m ω) μ :=
      (integrable_const 1).add (hint_m.const_mul α)
    have h3 : Integrable (fun ω => α ^ 2 * ((8 / r ^ 2) * Real.exp (r * minWeight weight m ω))) μ :=
      (hint_r.const_mul (8 / r ^ 2)).const_mul (α ^ 2)
    have hle := integral_mono_ae hint_α (h12.add h3) hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add h12 h3, integral_add (integrable_const (1 : ℝ)) (hint_m.const_mul α),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_const_mul] at hle
    simpa only [mgfMinWeight, meanMinWeight, K, mul_assoc] using hle
  have hpos_mgf : 0 < mgfMinWeight μ weight α m :=
    lt_of_lt_of_le zero_lt_one (mgfMinWeight_ge_one hd hdist hα0.le hint_α)
  have hlog_le := Real.log_le_sub_one_of_pos hpos_mgf
  unfold logMgfMinWeight
  linarith

private lemma upper_tail_limsup_le {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {c : ℝ}
    (hc_lim : Tendsto (fun n : ℕ => meanMinWeight μ weight n / (n : ℝ)) atTop (𝓝 c))
    {y : ℝ} (hyc : c < y) :
    limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici y))) atTop ≤
      ((-(y - c) : ℝ) : EReal) := by
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := Nat.one_lt_cast.mpr (by omega)
  refine limsup_scaledLog_le_of_eventually_exp fun ε hε => ?_
  let θ : ℝ := max (1 / 2) (1 - ε / (4 * (y - c)))
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hθ1 : θ < 1 := max_lt (by norm_num) (by linarith [div_pos hε (show 0 < 4 * (y - c) by linarith)])
  have hθ_gap : (1 - θ) * (y - c) ≤ ε / 4 := by
    have h1 : 1 - ε / (4 * (y - c)) ≤ θ := le_max_right _ _
    have h2 : 1 - θ ≤ ε / (4 * (y - c)) := by linarith
    have hyc' : 0 < y - c := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hyc'.le
    have h4 : ε / (4 * (y - c)) * (y - c) = ε / 4 := by field_simp [hyc'.ne']
    linarith
  -- Choose m large so (meanMinWeight m + 2 d) / (m + 2) ≤ c + ε / 4
  have hm_tend : Tendsto (fun m : ℕ => (meanMinWeight μ weight m + 2 * (d : ℝ)) / ((m + 2 : ℕ) : ℝ))
      atTop (𝓝 c) := by
    have h1 : Tendsto (fun m : ℕ => (meanMinWeight μ weight m / (m : ℝ)) * ((m : ℝ) / ((m + 2 : ℕ) : ℝ)) +
        (2 * (d : ℝ)) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 (c * 1 + 0)) := by
      have hrat : Tendsto (fun m : ℕ => (m : ℝ) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ => 1 / (1 + 2 / (m : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
          tendsto_const_nhds.div
            (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
            (by norm_num)
        rw [add_zero, div_one] at hinv
        refine hinv.congr' ((eventually_gt_atTop 0).mono fun m hm => ?_)
        have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hm', hm2]
      have htail : Tendsto (fun m : ℕ => (2 * (d : ℝ)) / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      exact (hc_lim.mul hrat).add htail
    rw [mul_one, add_zero] at h1
    refine h1.congr' ((eventually_gt_atTop 0).mono fun m hm => ?_)
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm', hm2]
  obtain ⟨m, hm_bound⟩ := (hm_tend.eventually (Iic_mem_nhds (by linarith : c < c + ε / 4))).exists
  obtain ⟨K, hK_nn, hK⟩ := logMgf_le_linear_plus_sq hd hind hdist m
  -- Choose k ≥ 1 large so α = θ / d^k is small enough
  have hα_tend : Tendsto (fun k : ℕ => θ / (d : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hd_gt1)
  have hα_ev1 : ∀ᶠ k : ℕ in atTop, θ / (d : ℝ) ^ k ≤ 1 / (4 * (d : ℝ)) :=
    hα_tend.eventually (Iic_mem_nhds (by positivity))
  have hα_ev2 : ∀ᶠ k : ℕ in atTop, (θ / (d : ℝ) ^ k) * (K + 4 * (d : ℝ) ^ 2) ≤ ε / 4 := by
    have h0 : Tendsto (fun k : ℕ => (θ / (d : ℝ) ^ k) * (K + 4 * (d : ℝ) ^ 2)) atTop (𝓝 (0 * (K + 4 * (d : ℝ) ^ 2))) :=
      hα_tend.mul tendsto_const_nhds
    rw [zero_mul] at h0
    exact h0.eventually (Iic_mem_nhds (by positivity))
  obtain ⟨k, hk1, hα_le, hα_err⟩ :=
    ((eventually_ge_atTop 1).and (hα_ev1.and hα_ev2)).exists
  let α : ℝ := θ / (d : ℝ) ^ k
  have hα_pos : 0 < α := by positivity
  have hα_lt : α < 1 / (d : ℝ) := lt_of_le_of_lt hα_le (one_div_lt_one_div_of_lt hd_pos (by linarith))
  have hsub_α := logMgfMinWeight_subadditive hd2 hind hdist hα_pos hα_lt
  have hCα_nn : 0 ≤ -Real.log (1 - (d : ℝ) * α) := by
    have hlt1 : 1 - (d : ℝ) * α < 1 := by nlinarith
    have hpos1 : 0 < 1 - (d : ℝ) * α := by
      have : (d : ℝ) * α < 1 := by rwa [lt_div_iff₀' hd_pos] at hα_lt
      linarith
    linarith [Real.log_nonpos hpos1.le hlt1.le]
  have hnn_log : ∀ n : ℕ, 0 ≤ logMgfMinWeight μ weight α n := fun n =>
    Real.log_nonneg (mgfMinWeight_ge_one hd hdist hα_pos.le
      (integrable_exp_mul_minWeight hd hind hdist hα_pos.le hα_lt n))
  have hlim_α := subaddShift_tendsto_div hsub_α hnn_log hCα_nn
  have hΛ_le := subaddShift_lim_le hsub_α hnn_log hCα_nn m
  -- Elementary bound: -log(1 - u) ≤ u + 2 u^2 for 0 ≤ u ≤ 1/2
  have hlog_1m : -Real.log (1 - (d : ℝ) * α) ≤ (d : ℝ) * α + 2 * ((d : ℝ) * α) ^ 2 := by
    have hu0 : 0 ≤ (d : ℝ) * α := by positivity
    have hu_half : (d : ℝ) * α ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hα_le hd_pos.le
      have h2 : (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 / 4 := by field_simp [hd_pos.ne']
      linarith
    have h1mu_pos : 0 < 1 - (d : ℝ) * α := by linarith
    have hinv : (1 - (d : ℝ) * α)⁻¹ ≤ 1 + (d : ℝ) * α + 2 * ((d : ℝ) * α) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' h1mu_pos]
      nlinarith
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
    rw [Real.log_inv] at hlog
    linarith
  have hd_mul_Λ : ((d : ℝ) ^ k) * hsub_α.lim ≤ θ * (c + ε / 4) + ε / 4 := by
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hΛ_le (pow_nonneg hd_pos.le k)
    have h2 : logMgfMinWeight μ weight α m + 2 * (-Real.log (1 - (d : ℝ) * α)) ≤
        α * (meanMinWeight μ weight m + 2 * (d : ℝ)) + α ^ 2 * (K + 4 * (d : ℝ) ^ 2) := by
      have hKm := hK α hα_pos hα_le
      nlinarith [hlog_1m]
    have h3 : ((d : ℝ) ^ k) * α = θ := by
      simp only [α]
      field_simp [(pow_pos hd_pos k).ne']
    have hm2_ge1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
      have : 1 ≤ m + 2 := by omega
      exact_mod_cast this
    calc ((d : ℝ) ^ k) * hsub_α.lim
        ≤ ((d : ℝ) ^ k) * ((logMgfMinWeight μ weight α m + 2 * (-Real.log (1 - (d : ℝ) * α))) /
            ((m + 2 : ℕ) : ℝ)) := h1
      _ ≤ ((d : ℝ) ^ k) * ((α * (meanMinWeight μ weight m + 2 * (d : ℝ)) +
            α ^ 2 * (K + 4 * (d : ℝ) ^ 2)) / ((m + 2 : ℕ) : ℝ)) := by
          gcongr
      _ = θ * ((meanMinWeight μ weight m + 2 * (d : ℝ)) / ((m + 2 : ℕ) : ℝ)) +
          θ * (α * (K + 4 * (d : ℝ) ^ 2)) / ((m + 2 : ℕ) : ℝ) := by
          have hsq : ((d : ℝ) ^ k) * α ^ 2 = θ * α := by
            rw [sq, ← mul_assoc, h3]
          rw [mul_div_assoc', mul_add, ← mul_assoc, h3, ← mul_assoc, hsq, add_div, mul_div_assoc']
          simp only [α]
          ring
      _ ≤ θ * (c + ε / 4) + θ * (α * (K + 4 * (d : ℝ) ^ 2)) := by
          have hterm1 : θ * ((meanMinWeight μ weight m + 2 * (d : ℝ)) / ((m + 2 : ℕ) : ℝ)) ≤
              θ * (c + ε / 4) := mul_le_mul_of_nonneg_left hm_bound hθ0.le
          have hterm2 : θ * (α * (K + 4 * (d : ℝ) ^ 2)) / ((m + 2 : ℕ) : ℝ) ≤
              θ * (α * (K + 4 * (d : ℝ) ^ 2)) :=
            div_le_self (by positivity) hm2_ge1
          linarith
      _ ≤ θ * (c + ε / 4) + ε / 4 := by
          have : θ * (α * (K + 4 * (d : ℝ) ^ 2)) ≤ 1 * (ε / 4) := by
            have h1 : α * (K + 4 * (d : ℝ) ^ 2) ≤ ε / 4 := hα_err
            nlinarith
          linarith
  obtain ⟨C, hC_pos, hiter⟩ := mgf_geom_iter hd hind hdist hθ0 hθ1 k hk1
  have hC_zero : Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hshift_lim : Tendsto (fun n : ℕ =>
      logMgfMinWeight μ weight α (n - k) / ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 (hsub_α.lim * 1)) := by
    have h1 : Tendsto (fun n : ℕ => logMgfMinWeight μ weight α (n - k) / ((n - k : ℕ) : ℝ))
        atTop (𝓝 hsub_α.lim) :=
      hlim_α.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b hab => Nat.sub_le_sub_right hab k)
        (fun b => ⟨b + k, by omega⟩))
    have h2 : Tendsto (fun n : ℕ => ((n - k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have ht : Tendsto (fun n : ℕ => 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at ht
      refine ht.congr' ((eventually_ge_atTop (k + 1)).mono fun n hn => ?_)
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only
      rw [Nat.cast_sub (by omega : k ≤ n)]
      field_simp [hn']
    exact h1.mul h2
  rw [mul_one] at hshift_lim
  have hev_mgf : ∀ᶠ n : ℕ in atTop,
      Real.log C / (n : ℝ) + ((d : ℝ) ^ k) *
        (logMgfMinWeight μ weight α (n - k) / ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ))) ≤
        ((d : ℝ) ^ k) * hsub_α.lim + ε / 4 := by
    have htot := hC_zero.add (hshift_lim.const_mul ((d : ℝ) ^ k))
    rw [zero_add] at htot
    exact htot.eventually (Iic_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (k + 1), hev_mgf] with n hn hbound_n
  have hn1 : 1 ≤ n := by omega
  have hnk : (n - k) + k = n := Nat.sub_add_cancel (by omega)
  have hiter_n := hiter (n - k)
  rw [hnk] at hiter_n
  have hsub_ev : minAverage weight n ⁻¹' Ici y ⊆
      {ω | Real.exp (θ * ((n : ℝ) * y)) ≤ Real.exp (θ * minWeight weight n ω)} := by
    intro ω hω
    simp only [mem_preimage, mem_Ici, minAverage_eq_minWeight_div hd weight hn1 ω] at hω
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hw : (n : ℝ) * y ≤ minWeight weight n ω := by rwa [le_div_iff₀ hn', mul_comm] at hω
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hθ0.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => (Real.exp_pos _).le) hiter_n.1 (Real.exp (θ * ((n : ℝ) * y)))
  have hle_real : (μ (minAverage weight n ⁻¹' Ici y)).toReal ≤
      Real.exp ((n : ℝ) * (-(y - c) + ε)) := by
    have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_ev)
    have h2 : (μ {ω | Real.exp (θ * ((n : ℝ) * y)) ≤ Real.exp (θ * minWeight weight n ω)}).toReal ≤
        mgfMinWeight μ weight θ n / Real.exp (θ * ((n : ℝ) * y)) := by
      rw [le_div_iff₀' (Real.exp_pos _)]
      simpa [Measure.real, mgfMinWeight] using hmarkov
    refine (h1.trans h2).trans ?_
    have hpos_nk : 0 < mgfMinWeight μ weight α (n - k) :=
      lt_of_lt_of_le zero_lt_one (mgfMinWeight_ge_one hd hdist hα_pos.le
        (integrable_exp_mul_minWeight hd hind hdist hα_pos.le hα_lt (n - k)))
    have hpos_rhs : 0 < C * (mgfMinWeight μ weight α (n - k)) ^ (d ^ k) :=
      mul_pos hC_pos (pow_pos hpos_nk _)
    have hmgf_exp : mgfMinWeight μ weight θ n ≤
        Real.exp (Real.log C + ((d : ℝ) ^ k) * logMgfMinWeight μ weight α (n - k)) := by
      refine hiter_n.2.trans_eq ?_
      rw [← Real.exp_log hpos_rhs, Real.log_mul hC_pos.ne' (pow_pos hpos_nk _).ne', Real.log_pow]
      simp only [Nat.cast_pow, logMgfMinWeight]
    have hdiv_le : mgfMinWeight μ weight θ n / Real.exp (θ * ((n : ℝ) * y)) ≤
        Real.exp (Real.log C + ((d : ℝ) ^ k) * logMgfMinWeight μ weight α (n - k) - θ * ((n : ℝ) * y)) := by
      rw [Real.exp_sub]
      exact div_le_div_of_nonneg_right hmgf_exp (Real.exp_pos _).le
    refine hdiv_le.trans (Real.exp_le_exp.mpr ?_)
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnk' : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrewrite : Real.log C / (n : ℝ) + ((d : ℝ) ^ k) *
        (logMgfMinWeight μ weight α (n - k) / ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ))) =
        (Real.log C + ((d : ℝ) ^ k) * logMgfMinWeight μ weight α (n - k)) / (n : ℝ) := by
      field_simp [hn'.ne', hnk']
    rw [hrewrite, div_le_iff₀ hn'] at hbound_n
    have hmul_n : Real.log C + ((d : ℝ) ^ k) * logMgfMinWeight μ weight α (n - k) ≤
        (n : ℝ) * (((d : ℝ) ^ k) * hsub_α.lim + ε / 4) := by
      linarith only [hbound_n]
    have hθ_eps : θ * (ε / 4) ≤ ε / 4 := by
      have := mul_le_mul_of_nonneg_right hθ1.le (show 0 ≤ ε / 4 by linarith)
      linarith only [this]
    have hfinal_coeff : ((d : ℝ) ^ k) * hsub_α.lim + ε / 4 - θ * y ≤ -(y - c) + ε := by
      have h1 : θ * (c + ε / 4) = θ * c + θ * (ε / 4) := by ring
      have h2 : θ * c - θ * y = -(y - c) + (1 - θ) * (y - c) := by ring
      linarith only [hd_mul_Λ, hθ_gap, hθ_eps, h1, h2]
    have hmul_final := mul_le_mul_of_nonneg_left hfinal_coeff hn'.le
    have hrew2 : (n : ℝ) * (((d : ℝ) ^ k) * hsub_α.lim + ε / 4 - θ * y) =
        (n : ℝ) * (((d : ℝ) ^ k) * hsub_α.lim + ε / 4) - θ * ((n : ℝ) * y) := by ring
    linarith only [hmul_n, hmul_final, hrew2]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hle_real

/-! ### 5E: Strict positivity `L(x) > 0` for `0 < x < c` (`d ≥ 2`) -/

private lemma second_moment_minAverage_le {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (minWeight weight n ω / (n : ℝ)) ^ 2 ∂μ ≤ 2 * (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let i0 : Fin d := ⟨0, hd⟩
  have hint_sq_e : ∀ k : Fin n, Integrable (fun ω => (weight (spineEdge i0 k.1) ω) ^ 2) μ := by
    intro k
    have h2 := integrable_pow_expMeasure hr 2
    rw [← (hdist (spineEdge i0 k.1)).2] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable (hdist _).1.aemeasurable).mp h2
  have hval_sq_e : ∀ k : Fin n, ∫ ω, (weight (spineEdge i0 k.1) ω) ^ 2 ∂μ = 2 * (d : ℝ) ^ 2 := by
    intro k
    have hm := integral_map (μ := μ) (hdist (spineEdge i0 k.1)).1.aemeasurable
      (by fun_prop : Measurable (fun x : ℝ => x ^ 2)).aestronglyMeasurable
    rw [(hdist _).2, integral_sq_expMeasure hr] at hm
    rw [← hm, one_div_pow]
    field_simp [hd_pos.ne']
  have hint_lhs : Integrable (fun ω => (minWeight weight n ω / (n : ℝ)) ^ 2) μ := by
    have : (fun ω => (minWeight weight n ω / (n : ℝ)) ^ 2) =
        fun ω => ((n : ℝ) ^ 2)⁻¹ * (minWeight weight n ω) ^ 2 := by
      funext ω; rw [div_pow, div_eq_inv_mul]
    rw [this]
    exact (integrable_sq_minWeight hd hdist n).const_mul _
  have hint_rhs : Integrable (fun ω => (n : ℝ)⁻¹ * ∑ k : Fin n, (weight (spineEdge i0 k.1) ω) ^ 2) μ :=
    (integrable_finsetSum _ fun k _ => hint_sq_e k).const_mul _
  have hpt : ∀ᵐ ω ∂μ, (minWeight weight n ω / (n : ℝ)) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ k : Fin n, (weight (spineEdge i0 k.1) ω) ^ 2 := by
    filter_upwards [ae_nonneg_minWeight hd hdist n] with ω hω
    have h1 := pow_le_pow_left₀ hω (minWeight_le_spine weight i0 n ω) 2
    have hcs : (∑ k : Fin n, weight (spineEdge i0 k.1) ω) ^ 2 ≤
        (n : ℝ) * ∑ k : Fin n, (weight (spineEdge i0 k.1) ω) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun k => weight (spineEdge i0 k.1) ω)
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hn')]
    have hmul : (n : ℝ)⁻¹ * (∑ k : Fin n, (weight (spineEdge i0 k.1) ω) ^ 2) * (n : ℝ) ^ 2 =
        (n : ℝ) * ∑ k : Fin n, (weight (spineEdge i0 k.1) ω) ^ 2 := by
      field_simp [hn'.ne']
    rw [hmul]
    exact h1.trans hcs
  have hle := integral_mono_ae hint_lhs hint_rhs hpt
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hint_sq_e k] at hle
  have hsum : ∑ k : Fin n, ∫ ω, (weight (spineEdge i0 k.1) ω) ^ 2 ∂μ =
      (n : ℝ) * (2 * (d : ℝ) ^ 2) := by
    rw [Finset.sum_congr rfl fun k _ => hval_sq_e k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hle
  have hcancel : (n : ℝ)⁻¹ * ((n : ℝ) * (2 * (d : ℝ) ^ 2)) = 2 * (d : ℝ) ^ 2 := by
    field_simp [hn'.ne']
  linarith only [hle, hcancel]

private lemma good_vertices_prob_ge {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {h : ℕ} (hh : 1 ≤ h) :
    ENNReal.ofReal (1 / 4) ≤
      μ {ω | ((d ^ h : ℕ) : ℝ) / 4 ≤
        (((Finset.univ : Finset (Fin h → Fin d)).filter fun v =>
          ∑ e ∈ pathEdges (List.ofFn v), weight e ω ≤ 2 * (d : ℝ) * (h : ℝ)).card : ℝ)} := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_e : ∀ e : Edge d, Integrable (weight e) μ := by
    intro e
    have h1 := integrable_pow_expMeasure hr 1
    rw [← (hdist e).2] at h1
    have := (integrable_map_measure h1.aestronglyMeasurable (hdist e).1.aemeasurable).mp h1
    simpa [Function.comp_def] using this
  let ps : (Fin h → Fin d) → Ω → ℝ := fun v ω => ∑ e ∈ pathEdges (List.ofFn v), weight e ω
  have hps_meas : ∀ v, Measurable (ps v) := fun v =>
    Finset.measurable_sum _ fun e _ => (hdist e).1
  have hps_int : ∀ v, Integrable (ps v) μ := fun v =>
    integrable_finsetSum _ fun e _ => hint_e e
  have hps_mean : ∀ v, ∫ ω, ps v ω ∂μ = (h : ℝ) * (d : ℝ) := by
    intro v
    dsimp only [ps]
    rw [integral_finsetSum _ fun e _ => hint_e e,
      Finset.sum_congr rfl fun e _ => integral_weight_edge hd hdist e,
      Finset.sum_const, pathEdges_card, List.length_ofFn, nsmul_eq_mul]
  have hps_nn : ∀ v, ∀ᵐ ω ∂μ, 0 ≤ ps v ω := by
    intro v
    filter_upwards [ae_pos_all_edges hd hdist] with ω hω
    exact Finset.sum_nonneg fun e _ => (hω e).le
  have hprob_v : ∀ v : Fin h → Fin d, (1 / 2 : ℝ) ≤ (μ {ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}).toReal := by
    intro v
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (hps_nn v) (hps_int v) (2 * (d : ℝ) * (h : ℝ))
    rw [hps_mean v] at hmarkov
    have h2dh : 0 < 2 * (d : ℝ) * (h : ℝ) := by positivity
    have hge_le : (μ {ω | 2 * (d : ℝ) * (h : ℝ) ≤ ps v ω}).toReal ≤ 1 / 2 := by
      have h1 : (2 * (d : ℝ) * (h : ℝ)) * (μ {ω | 2 * (d : ℝ) * (h : ℝ) ≤ ps v ω}).toReal ≤
          (h : ℝ) * (d : ℝ) := by simpa [Measure.real] using hmarkov
      nlinarith
    have hgt_le : (μ {ω | 2 * (d : ℝ) * (h : ℝ) < ps v ω}).toReal ≤ 1 / 2 :=
      (ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun ω (hω : 2 * (d : ℝ) * (h : ℝ) < ps v ω) => le_of_lt hω)).trans hge_le
    have hmeas_le : MeasurableSet {ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)} :=
      measurableSet_le (hps_meas v) measurable_const
    have hcompl : {ω | 2 * (d : ℝ) * (h : ℝ) < ps v ω} = {ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}ᶜ := by
      ext ω; simp [not_le]
    rw [hcompl, prob_compl_eq_one_sub hmeas_le,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hgt_le
    linarith
  let N : Ω → ℝ := fun ω =>
    (((Finset.univ : Finset (Fin h → Fin d)).filter fun v => ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)).card : ℝ)
  have hN_eq : N = fun ω => ∑ v : Fin h → Fin d,
      ({ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}).indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    simp only [N, Set.indicator, mem_ofPred_eq]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have hint_ind : ∀ v : Fin h → Fin d,
      Integrable (({ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}).indicator (fun _ => (1 : ℝ))) μ := fun v =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_le (hps_meas v) measurable_const)
  have hN_int : Integrable N μ := by
    rw [hN_eq]
    exact integrable_finsetSum _ fun v _ => hint_ind v
  have hN_meas : Measurable N := by
    rw [hN_eq]
    exact Finset.measurable_sum _ fun v _ =>
      measurable_const.indicator (measurableSet_le (hps_meas v) measurable_const)
  have hE_N : ((d ^ h : ℕ) : ℝ) / 2 ≤ ∫ ω, N ω ∂μ := by
    rw [hN_eq, integral_finsetSum _ fun v _ => hint_ind v]
    have hterm : ∀ v : Fin h → Fin d,
        ∫ ω, ({ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}).indicator (fun _ => (1 : ℝ)) ω ∂μ =
          (μ {ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}).toReal := by
      intro v
      rw [integral_indicator_const _ (measurableSet_le (hps_meas v) measurable_const),
        smul_eq_mul, mul_one, Measure.real]
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    calc ((d ^ h : ℕ) : ℝ) / 2
        = ∑ _v : Fin h → Fin d, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ ∑ v : Fin h → Fin d, (μ {ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}).toReal :=
          Finset.sum_le_sum fun v _ => hprob_v v
  let E : Set Ω := {ω | ((d ^ h : ℕ) : ℝ) / 4 ≤ N ω}
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const hN_meas
  have hN_le_dh : ∀ ω, N ω ≤ ((d ^ h : ℕ) : ℝ) := by
    intro ω
    dsimp only [N]
    have hcard : ((Finset.univ : Finset (Fin h → Fin d)).filter fun v =>
        ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)).card ≤ d ^ h := by
      calc _ ≤ (Finset.univ : Finset (Fin h → Fin d)).card := Finset.card_filter_le _ _
        _ = d ^ h := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast hcard
  have hN_pt : ∀ ω, N ω ≤ ((d ^ h : ℕ) : ℝ) / 4 +
      E.indicator (fun _ => ((d ^ h : ℕ) : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      linarith [hN_le_dh ω, (Nat.cast_nonneg (α := ℝ) (d ^ h))]
    · rw [Set.indicator_of_notMem hω, add_zero]
      simp only [E, mem_ofPred_eq, not_le] at hω
      exact hω.le
  have hint_rhs : Integrable (fun ω => ((d ^ h : ℕ) : ℝ) / 4 +
      E.indicator (fun _ => ((d ^ h : ℕ) : ℝ)) ω) μ :=
    (integrable_const _).add ((integrable_const _).indicator hE_meas)
  have hle_int := integral_mono hN_int hint_rhs hN_pt
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hE_meas),
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas,
    smul_eq_mul, Measure.real] at hle_int
  have hdh_pos : (0 : ℝ) < ((d ^ h : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hd h)
  have hprob_real : (1 / 4 : ℝ) ≤ (μ E).toReal := by nlinarith only [hE_N, hle_int, hdh_pos]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact ENNReal.ofReal_le_ofReal hprob_real

private lemma lowerProb_eighth_step {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {x δ : ℝ} (hx0 : 0 < x) {n h : ℕ}
    (hh1 : 1 ≤ h) (hhn : h ≤ n) (hh_le_δn : (h : ℝ) ≤ δ * (n : ℝ))
    (hbeat : Real.log 2 ≤ ((d ^ h : ℕ) : ℝ) / 4 * lowerProb μ weight (n - h) x) :
    (1 / 8 : ℝ) ≤ lowerProb μ weight n (x + 2 * (d : ℝ) * δ) := by
  classical
  let x' : ℝ := x + 2 * (d : ℝ) * δ
  let V := Fin h → Fin d
  let ps : V → Ω → ℝ := fun v ω => ∑ e ∈ pathEdges (List.ofFn v), weight e ω
  let goodSet : Ω → Finset V := fun ω =>
    Finset.univ.filter fun v : V => ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)
  let heavy : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V => ((d ^ h : ℕ) : ℝ) / 4 ≤ (A.card : ℝ)
  let EA : Finset V → Set Ω := fun A => {ω | goodSet ω = A}
  have hEA_meas : ∀ A : Finset V, MeasurableSet (EA A) := by
    intro A
    have heq : EA A = (⋂ v ∈ A, {ω | ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}) ∩
        (⋂ v ∈ (Finset.univ \ A), {ω | ¬ ps v ω ≤ 2 * (d : ℝ) * (h : ℝ)}) := by
      ext ω
      simp only [EA, goodSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      constructor
      · intro hEq
        exact ⟨fun v hv => (hEq v).mpr hv, fun v hv hle => hv ((hEq v).mp hle)⟩
      · rintro ⟨h1, h2⟩ v
        constructor
        · intro hle
          by_contra hv
          exact h2 v hv hle
        · intro hv
          exact h1 v hv
    rw [heq]
    refine (Finset.measurableSet_biInter _ fun v _ =>
      measurableSet_le (Finset.measurable_sum _ fun e _ => (hdist e).1) measurable_const).inter
      (Finset.measurableSet_biInter _ fun v _ =>
      (measurableSet_le (Finset.measurable_sum _ fun e _ => (hdist e).1) measurable_const).compl)
  have hEA_bound : ∀ A ∈ heavy,
      μ (EA A ∩ {ω | (n : ℝ) * x' < minWeight weight n ω}) ≤ ENNReal.ofReal (1 / 2) * μ (EA A) := by
    intro A hA
    have hA_card : ((d ^ h : ℕ) : ℝ) / 4 ≤ (A.card : ℝ) := (Finset.mem_filter.mp hA).2
    have hF_all : ∀ v : V, ∃ F : ((edgesUpTo d (n - h)).image (shiftEdge (List.ofFn v)) → ℝ) → ℝ,
        Measurable F ∧ ∀ ω : Ω,
          minWeight (shiftWeight weight (List.ofFn v)) (n - h) ω = F (fun e => weight e.1 ω) := by
      intro v
      obtain ⟨F, hFm, hFe⟩ := minWeight_as_block_fn hd (List.ofFn v) (n - h)
      exact ⟨F, hFm, fun ω => hFe weight ω⟩
    choose Fv hFv_meas hFv_eval using hF_all
    let psBlock : V → (edgesUpTo d h → ℝ) → ℝ := fun v u =>
      ∑ e ∈ (pathEdges (List.ofFn v)).attach,
        u ⟨e.1, (mem_edgesUpTo_iff e.1).mpr (by
          have := (mem_edgesUpTo_iff e.1).mp (pathEdges_subset_edgesUpTo (List.ofFn v) e.2)
          simpa [List.length_ofFn] using this)⟩
    have hpsBlock_meas : ∀ v, Measurable (psBlock v) := fun v =>
      Finset.measurable_sum _ fun e _ => measurable_pi_apply _
    have hpsBlock_eval : ∀ v ω, psBlock v (fun e => weight e.1 ω) = ps v ω := by
      intro v ω
      dsimp only [psBlock, ps]
      exact Finset.sum_attach (pathEdges (List.ofFn v)) fun e => weight e ω
    let indA : (edgesUpTo d h → ℝ) → ℝ := fun u =>
      if (Finset.univ.filter fun v : V => psBlock v u ≤ 2 * (d : ℝ) * (h : ℝ)) = A then 1 else 0
    have hindA_meas : Measurable indA := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have hset : {u : edgesUpTo d h → ℝ |
          (Finset.univ.filter fun v : V => psBlock v u ≤ 2 * (d : ℝ) * (h : ℝ)) = A} =
          (⋂ v ∈ A, {u | psBlock v u ≤ 2 * (d : ℝ) * (h : ℝ)}) ∩
          (⋂ v ∈ (Finset.univ \ A), {u | ¬ psBlock v u ≤ 2 * (d : ℝ) * (h : ℝ)}) := by
        ext u
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.ext_iff,
          Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · intro hEq
          exact ⟨fun v hv => (hEq v).mpr hv, fun v hv hle => hv ((hEq v).mp hle)⟩
        · rintro ⟨h1, h2⟩ v
          constructor
          · intro hle; by_contra hv; exact h2 v hv hle
          · intro hv; exact h1 v hv
      rw [hset]
      exact (Finset.measurableSet_biInter _ fun v _ =>
          measurableSet_le (hpsBlock_meas v) measurable_const).inter
        (Finset.measurableSet_biInter _ fun v _ =>
          (measurableSet_le (hpsBlock_meas v) measurable_const).compl)
    let idxSet : Finset (Option V) := insert none (A.image some)
    let S : Option V → Finset (Edge d)
      | none => edgesUpTo d h
      | some v => (edgesUpTo d (n - h)).image (shiftEdge (List.ofFn v))
    have hdisj : PairwiseDisjoint (idxSet : Set (Option V)) S := by
      intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro e hea heb
      cases a with
      | none =>
        cases b with
        | none => exact hab rfl
        | some v =>
          have hle : e.val.length ≤ h := (mem_edgesUpTo_iff e).mp hea
          rcases Finset.mem_image.mp heb with ⟨u, _, rfl⟩
          have hpos := List.length_pos_iff.mpr u.2
          simp only [shiftEdge, List.length_append, List.length_ofFn] at hle
          omega
      | some v =>
        cases b with
        | none =>
          have hle : e.val.length ≤ h := (mem_edgesUpTo_iff e).mp heb
          rcases Finset.mem_image.mp hea with ⟨u, _, rfl⟩
          have hpos := List.length_pos_iff.mpr u.2
          simp only [shiftEdge, List.length_append, List.length_ofFn] at hle
          omega
        | some w =>
          rcases Finset.mem_image.mp hea with ⟨u1, _, hEq1⟩
          rcases Finset.mem_image.mp heb with ⟨u2, _, hEq2⟩
          have hval : List.ofFn v ++ u1.val = List.ofFn w ++ u2.val :=
            congrArg Subtype.val (hEq1.trans hEq2.symm)
          have htake : List.ofFn v = List.ofFn w := by
            have h1 := congrArg (List.take h) hval
            simp only [List.take_left', List.length_ofFn] at h1
            exact h1
          have hvw : v = w := List.ofFn_injective htake
          exact hab (congrArg some hvw)
    let Fblk : ∀ o : Option V, (S o → ℝ) → ℝ
      | none => indA
      | some v => Fv v
    have hFblk_meas : ∀ o ∈ idxSet, Measurable (Fblk o) := by
      intro o _
      cases o with
      | none => exact hindA_meas
      | some v => exact hFv_meas v
    let Bblk : Option V → Set ℝ
      | none => {1}
      | some _ => Ioi (((n - h : ℕ) : ℝ) * x)
    have hBblk_meas : ∀ o ∈ idxSet, MeasurableSet (Bblk o) := by
      intro o _
      cases o with
      | none => exact measurableSet_singleton 1
      | some _ => exact measurableSet_Ioi
    have hbi := block_measure_biInter hind (fun e => (hdist e).1)
      idxSet S hdisj Fblk hFblk_meas Bblk hBblk_meas
    have hfilt_eq : ∀ ω : Ω,
        (Finset.univ.filter fun v : V => psBlock v (fun e => weight e.1 ω) ≤ 2 * (d : ℝ) * (h : ℝ)) =
          goodSet ω := by
      intro ω
      ext v
      simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and, hpsBlock_eval]
    have hsub_fail : EA A ∩ {ω | (n : ℝ) * x' < minWeight weight n ω} ⊆
        ⋂ o ∈ idxSet, {ω | Fblk o (fun e => weight e.1 ω) ∈ Bblk o} := by
      rintro ω ⟨hωA, hωW⟩
      simp only [EA, mem_ofPred_eq] at hωA hωW
      simp only [mem_iInter, mem_ofPred_eq]
      intro o ho
      cases o with
      | none =>
        simp only [Fblk, Bblk, indA, mem_singleton_iff]
        rw [hfilt_eq ω, if_pos hωA]
      | some v =>
        have hvA : v ∈ A := by
          rcases Finset.mem_insert.mp ho with hcontra | hmem
          · cases hcontra
          · rcases Finset.mem_image.mp hmem with ⟨v', hv', hvEq⟩
            exact Option.some.inj hvEq ▸ hv'
        have hps_le : ps v ω ≤ 2 * (d : ℝ) * (h : ℝ) := by
          have hmem : v ∈ goodSet ω := by rw [hωA]; exact hvA
          exact (Finset.mem_filter.mp hmem).2
        simp only [Fblk, Bblk, mem_Ioi]
        rw [← hFv_eval v ω]
        have hdepth := minWeight_le_depth hd weight (List.ofFn v) (n := n)
          (by rw [List.length_ofFn]; exact hhn) ω
        simp only [List.length_ofFn] at hdepth
        have hnh_le_n : ((n - h : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n h)
        have hbound_x' : 2 * (d : ℝ) * (h : ℝ) + ((n - h : ℕ) : ℝ) * x ≤ (n : ℝ) * x' := by
          have h1 : 2 * (d : ℝ) * (h : ℝ) ≤ 2 * (d : ℝ) * (δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hh_le_δn (by positivity)
          have h2 : ((n - h : ℕ) : ℝ) * x ≤ (n : ℝ) * x :=
            mul_le_mul_of_nonneg_right hnh_le_n hx0.le
          have hx'eq : (n : ℝ) * x' = (n : ℝ) * x + 2 * (d : ℝ) * (δ * (n : ℝ)) := by
            simp only [x']; ring
          linarith only [h1, h2, hx'eq]
        linarith only [hωW, hdepth, hps_le, hbound_x']
    have hnone_notmem : none ∉ A.image some := by simp
    have hprod_eval : ∏ o ∈ idxSet, μ {ω | Fblk o (fun e => weight e.1 ω) ∈ Bblk o} =
        μ (EA A) * (ENNReal.ofReal (1 - lowerProb μ weight (n - h) x)) ^ A.card := by
      simp only [idxSet]
      rw [Finset.prod_insert hnone_notmem,
        Finset.prod_image (fun _ _ _ _ hEq => Option.some.inj hEq)]
      congr 1
      · congr 1
        ext ω
        simp only [EA, Fblk, Bblk, indA, mem_ofPred_eq, mem_singleton_iff]
        rw [hfilt_eq ω]
        split_ifs with hcond
        · exact iff_of_true rfl hcond
        · exact iff_of_false zero_ne_one hcond
      · have heach : ∀ v ∈ A, μ {ω | Fblk (some v) (fun e => weight e.1 ω) ∈ Bblk (some v)} =
            ENNReal.ofReal (1 - lowerProb μ weight (n - h) x) := by
          intro v _
          have hset : {ω | Fblk (some v) (fun e => weight e.1 ω) ∈ Bblk (some v)} =
              minWeight (shiftWeight weight (List.ofFn v)) (n - h) ⁻¹' Ioi (((n - h : ℕ) : ℝ) * x) := by
            ext ω
            simp only [Fblk, Bblk, mem_ofPred_eq, mem_preimage, mem_Ioi]
            rw [← hFv_eval v ω]
          have hsw_meas : Measurable (minWeight (shiftWeight weight (List.ofFn v)) (n - h)) :=
            measurable_minWeight (fun e => (hdist (shiftEdge (List.ofFn v) e)).1) (n - h)
          have hw_meas : Measurable (minWeight weight (n - h)) :=
            measurable_minWeight (fun e => (hdist e).1) (n - h)
          rw [hset, ← Measure.map_apply hsw_meas measurableSet_Ioi,
            map_minWeight_shiftWeight hd hind hdist (List.ofFn v) (n - h),
            Measure.map_apply hw_meas measurableSet_Ioi]
          have hcompl : minWeight weight (n - h) ⁻¹' Ioi (((n - h : ℕ) : ℝ) * x) =
              {ω | minWeight weight (n - h) ω ≤ ((n - h : ℕ) : ℝ) * x}ᶜ := by
            ext ω; simp [not_le]
          rw [hcompl, prob_compl_eq_one_sub (measurableSet_le hw_meas measurable_const)]
          rw [ENNReal.ofReal_sub 1 (lowerProb_pos hd hind hdist hx0 (n - h)).le,
            ENNReal.ofReal_one]
          unfold lowerProb
          rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]
        rw [Finset.prod_congr rfl heach, Finset.prod_const]
    have hpow_half : (ENNReal.ofReal (1 - lowerProb μ weight (n - h) x)) ^ A.card ≤
        ENNReal.ofReal (1 / 2) := by
      have h1m_nn : 0 ≤ 1 - lowerProb μ weight (n - h) x :=
        sub_nonneg.mpr (lowerProb_le_one (n - h) x)
      rw [← ENNReal.ofReal_pow h1m_nn]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 - lowerProb μ weight (n - h) x ≤ Real.exp (-lowerProb μ weight (n - h) x) := by
        have := Real.add_one_le_exp (-lowerProb μ weight (n - h) x)
        linarith
      have h2 := pow_le_pow_left₀ h1m_nn h1 A.card
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans ?_
      have hexp_half : Real.exp (-Real.log 2) = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
      rw [← hexp_half]
      apply Real.exp_le_exp.mpr
      have hlp_nn := (lowerProb_pos hd hind hdist hx0 (n - h)).le
      have hmul := mul_le_mul_of_nonneg_right hA_card hlp_nn
      linarith only [hmul, hbeat]
    calc μ (EA A ∩ {ω | (n : ℝ) * x' < minWeight weight n ω})
        ≤ μ (⋂ o ∈ idxSet, {ω | Fblk o (fun e => weight e.1 ω) ∈ Bblk o}) :=
          measure_mono hsub_fail
      _ = μ (EA A) * (ENNReal.ofReal (1 - lowerProb μ weight (n - h) x)) ^ A.card := by
          rw [hbi, hprod_eval]
      _ ≤ μ (EA A) * ENNReal.ofReal (1 / 2) := mul_le_mul_of_nonneg_left hpow_half zero_le
      _ = ENNReal.ofReal (1 / 2) * μ (EA A) := mul_comm _ _
  let Etop : Set Ω := {ω | ((d ^ h : ℕ) : ℝ) / 4 ≤ ((goodSet ω).card : ℝ)}
  have hEtop_eq : Etop = ⋃ A ∈ heavy, EA A := by
    ext ω
    simp only [Etop, heavy, EA, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro hcard; exact ⟨goodSet ω, hcard, rfl⟩
    · rintro ⟨A, hA, rfl⟩; exact hA
  have hEA_disj : PairwiseDisjoint (heavy : Set (Finset V)) EA := by
    intro A _ B _ hAB
    rw [Function.onFun, Set.disjoint_left]
    intro ω hA hB
    exact hAB (hA.symm.trans hB)
  have hEtop_meas : μ Etop = ∑ A ∈ heavy, μ (EA A) := by
    rw [hEtop_eq, measure_biUnion_finset hEA_disj (fun A _ => hEA_meas A)]
  have hfail_top : μ (Etop ∩ {ω | (n : ℝ) * x' < minWeight weight n ω}) ≤
      ENNReal.ofReal (1 / 2) * μ Etop := by
    have hdecomp : Etop ∩ {ω | (n : ℝ) * x' < minWeight weight n ω} =
        ⋃ A ∈ heavy, (EA A ∩ {ω | (n : ℝ) * x' < minWeight weight n ω}) := by
      rw [hEtop_eq, Set.iUnion₂_inter]
    rw [hdecomp]
    calc μ (⋃ A ∈ heavy, (EA A ∩ {ω | (n : ℝ) * x' < minWeight weight n ω}))
        ≤ ∑ A ∈ heavy, μ (EA A ∩ {ω | (n : ℝ) * x' < minWeight weight n ω}) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ A ∈ heavy, (ENNReal.ofReal (1 / 2) * μ (EA A)) :=
          Finset.sum_le_sum hEA_bound
      _ = ENNReal.ofReal (1 / 2) * ∑ A ∈ heavy, μ (EA A) := (Finset.mul_sum _ _ _).symm
      _ = ENNReal.ofReal (1 / 2) * μ Etop := by rw [← hEtop_meas]
  have hsucc_top : μ Etop ≤ μ (Etop ∩ {ω | minWeight weight n ω ≤ (n : ℝ) * x'}) +
      μ (Etop ∩ {ω | (n : ℝ) * x' < minWeight weight n ω}) := by
    have hsub : Etop ⊆ (Etop ∩ {ω | minWeight weight n ω ≤ (n : ℝ) * x'}) ∪
        (Etop ∩ {ω | (n : ℝ) * x' < minWeight weight n ω}) := by
      intro ω hω
      by_cases hle : minWeight weight n ω ≤ (n : ℝ) * x'
      · exact Or.inl ⟨hω, hle⟩
      · exact Or.inr ⟨hω, not_le.mp hle⟩
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hEtop_ge : ENNReal.ofReal (1 / 4) ≤ μ Etop := good_vertices_prob_ge hd hdist hh1
  have hto_top := ENNReal.toReal_mono (measure_ne_top μ _) hEtop_ge
  rw [ENNReal.toReal_ofReal (by norm_num)] at hto_top
  have hto_succ := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hsucc_top
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto_succ
  have hto_fail := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hfail_top
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto_fail
  have hmono_x' : (μ (Etop ∩ {ω | minWeight weight n ω ≤ (n : ℝ) * x'})).toReal ≤
      lowerProb μ weight n x' :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono Set.inter_subset_right)
  linarith only [hto_top, hto_succ, hto_fail, hmono_x']

private lemma lowerRate_pos_of_lt {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {L : ℝ → ℝ}
    (hL : ∀ x > 0, Tendsto (fun n : ℕ => negLogLowerProb μ weight x n / (n : ℝ)) atTop (𝓝 (L x)))
    {c : ℝ}
    (hc_pos : 0 < c)
    (hc_lim : Tendsto (fun n : ℕ => meanMinWeight μ weight n / (n : ℝ)) atTop (𝓝 c))
    (hupper : ∀ y > c,
      limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici y))) atTop ≤
        ((-(y - c) : ℝ) : EReal))
    {x : ℝ} (hx0 : 0 < x) (hxc : x < c) :
    0 < L x := by
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hL_nn : 0 ≤ L x := (lowerRate_properties hd2 hind hdist hL).1 x hx0
  by_contra hnotpos
  have hLx0 : L x = 0 := le_antisymm (not_lt.mp hnotpos) hL_nn
  let δ : ℝ := min (1 / 4) ((c - x) / (4 * (d : ℝ)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδ_le4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_mul : 2 * (d : ℝ) * δ ≤ (c - x) / 2 := by
    have h1 : δ ≤ (c - x) / (4 * (d : ℝ)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (d : ℝ) by positivity)
    have h3 : 2 * (d : ℝ) * ((c - x) / (4 * (d : ℝ))) = (c - x) / 2 := by
      field_simp [hd_pos.ne']; ring
    linarith only [h2, h3]
  let x' : ℝ := x + 2 * (d : ℝ) * δ
  have hx'_lt_c : x' < c := by linarith only [hxc, hδ_mul]
  let η : ℝ := (c - x') / 16
  have hη_pos : 0 < η := by positivity
  let ε0 : ℝ := η / (8 * (d : ℝ) ^ 2)
  have hε0_pos : 0 < ε0 := by positivity
  -- Show upper tail at c + η goes to 0
  have hq_zero : Tendsto (fun n : ℕ => (μ (minAverage weight n ⁻¹' Ici (c + η))).toReal)
      atTop (𝓝 0) := by
    have hup := hupper (c + η) (by linarith)
    have hlt : limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici (c + η)))) atTop <
        ((-(η / 2) : ℝ) : EReal) := by
      refine lt_of_le_of_lt hup ?_
      rw [EReal.coe_lt_coe_iff]
      linarith
    have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
    have hexp0 : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * -(η / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hexp0
    filter_upwards [eventually_gt_atTop 0, hev] with n hn hlt_n
    have hle := scaledLog_le_exp_of_lt hn (measure_ne_top μ _) hlt_n
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
  -- For large n, h = floor(δ n) gives d^h * lowerProb (n - h) x / 4 ≥ log 2
  have hpow_beat : ∀ᶠ n : ℕ in atTop,
      let h := Nat.floor (δ * (n : ℝ))
      1 ≤ h ∧ h ≤ n / 2 ∧
      Real.log 2 ≤ ((d ^ h : ℕ) : ℝ) / 4 * lowerProb μ weight (n - h) x := by
    have hh_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ Nat.floor (δ * (n : ℝ)) := by
      have ht : Tendsto (fun n : ℕ => δ * (n : ℝ)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hδ_pos tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
      exact Nat.le_floor (by exact_mod_cast hn)
    have hh_half : ∀ᶠ n : ℕ in atTop, Nat.floor (δ * (n : ℝ)) ≤ n / 2 := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      have h1 : (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ δ * (n : ℝ) :=
        Nat.floor_le (mul_nonneg hδ_pos.le (Nat.cast_nonneg n))
      have h2 : δ * (n : ℝ) ≤ (n : ℝ) / 4 := by nlinarith
      have h3 : (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ (n : ℝ) / 4 := h1.trans h2
      have h4 : 4 * Nat.floor (δ * (n : ℝ)) ≤ n := by
        have : (4 : ℝ) * (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast this
      omega
    have hexp_big : ∀ᶠ n : ℕ in atTop,
        let h := Nat.floor (δ * (n : ℝ))
        Real.log (4 * Real.log 2) ≤ (h : ℝ) * Real.log (d : ℝ) - negLogLowerProb μ weight x (n - h) := by
      have hnh_atTop : Tendsto (fun n : ℕ => n - Nat.floor (δ * (n : ℝ))) atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ⟨max (2 * b) 4, fun n hn => ?_⟩
        have h1 : (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ δ * (n : ℝ) :=
          Nat.floor_le (mul_nonneg hδ_pos.le (Nat.cast_nonneg n))
        have h2 : (4 : ℝ) * (Nat.floor (δ * (n : ℝ)) : ℝ) ≤ (n : ℝ) := by nlinarith
        have h3 : 4 * Nat.floor (δ * (n : ℝ)) ≤ n := by exact_mod_cast h2
        omega
      have hrate_zero : Tendsto (fun n : ℕ =>
          negLogLowerProb μ weight x (n - Nat.floor (δ * (n : ℝ))) /
            ((n - Nat.floor (δ * (n : ℝ)) : ℕ) : ℝ)) atTop (𝓝 0) := by
        rw [← hLx0]
        exact (hL x hx0).comp hnh_atTop
      have hrate_small := hrate_zero.eventually (Iic_mem_nhds (show (0 : ℝ) < δ * Real.log (d : ℝ) / 4 by positivity))
      have hlin_big : Tendsto (fun n : ℕ => (δ * Real.log (d : ℝ) / 2) * (n : ℝ) - Real.log (d : ℝ))
          atTop atTop :=
        (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      filter_upwards [hh_half, eventually_ge_atTop 4, hrate_small,
        hlin_big.eventually (eventually_ge_atTop (Real.log (4 * Real.log 2)))] with n hhalf hn4 hrsmall hbig
      dsimp only
      let h := Nat.floor (δ * (n : ℝ))
      have hnh_pos : (0 : ℝ) < ((n - h : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnh_le : ((n - h : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n h)
      have hneg_le : negLogLowerProb μ weight x (n - h) ≤ (δ * Real.log (d : ℝ) / 4) * (n : ℝ) := by
        have h1 : negLogLowerProb μ weight x (n - h) ≤
            (δ * Real.log (d : ℝ) / 4) * ((n - h : ℕ) : ℝ) := by
          rwa [div_le_iff₀ hnh_pos] at hrsmall
        have h2 : (δ * Real.log (d : ℝ) / 4) * ((n - h : ℕ) : ℝ) ≤
            (δ * Real.log (d : ℝ) / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hnh_le (by positivity)
        exact h1.trans h2
      have hh_low : δ * (n : ℝ) - 1 < (h : ℝ) := by
        have := Nat.lt_floor_add_one (δ * (n : ℝ))
        linarith
      have hh_mul : (δ * (n : ℝ) - 1) * Real.log (d : ℝ) ≤ (h : ℝ) * Real.log (d : ℝ) :=
        mul_le_mul_of_nonneg_right hh_low.le hlogd_pos.le
      have hquad_d : (δ * Real.log (d : ℝ) / 2) * (n : ℝ) - Real.log (d : ℝ) ≤
          (δ * (n : ℝ) - 1) * Real.log (d : ℝ) - (δ * Real.log (d : ℝ) / 4) * (n : ℝ) := by
        have hnn : 0 ≤ δ * (n : ℝ) * Real.log (d : ℝ) :=
          mul_nonneg (mul_nonneg hδ_pos.le (Nat.cast_nonneg n)) hlogd_pos.le
        linarith only [hnn]
      change Real.log (4 * Real.log 2) ≤ (h : ℝ) * Real.log (d : ℝ) - negLogLowerProb μ weight x (n - h)
      linarith only [hh_mul, hneg_le, hbig, hquad_d]
    filter_upwards [hh_ge1, hh_half, hexp_big] with n h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    let h := Nat.floor (δ * (n : ℝ))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4log2_pos : 0 < 4 * Real.log 2 := by positivity
    have hexp_le := Real.exp_le_exp.mpr h3
    rw [Real.exp_log h4log2_pos, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hd_pos] at hexp_le
    have hlp_pos := lowerProb_pos hd hind hdist hx0 (n - h)
    have hexp_neg : Real.exp (negLogLowerProb μ weight x (n - h)) = (lowerProb μ weight (n - h) x)⁻¹ := by
      unfold negLogLowerProb
      rw [Real.exp_neg, Real.exp_log hlp_pos]
    rw [hexp_neg, div_inv_eq_mul] at hexp_le
    have hcast : ((d ^ h : ℕ) : ℝ) = (d : ℝ) ^ h := by push_cast; rfl
    rw [hcast]
    linarith only [hexp_le]
  -- Deduce lowerProb n x' ≥ 1/8 eventually
  have hlower_eighth : ∀ᶠ n : ℕ in atTop, (1 / 8 : ℝ) ≤ lowerProb μ weight n x' := by
    filter_upwards [eventually_ge_atTop 4, hpow_beat] with n hn ⟨hh1, hh_half, hbeat⟩
    exact lowerProb_eighth_step hd hind hdist hx0 hh1 (by omega)
      (Nat.floor_le (mul_nonneg hδ_pos.le (Nat.cast_nonneg n))) hbeat
  -- Contradict meanMinWeight n / n → c using second moment + tail
  have hmean_lt : ∀ᶠ n : ℕ in atTop,
      meanMinWeight μ weight n / (n : ℝ) ≤ c - (c - x') / 32 := by
    have hq_small := hq_zero.eventually (Iic_mem_nhds (show (0 : ℝ) < ε0 * η by positivity))
    filter_upwards [eventually_ge_atTop 1, hlower_eighth, hq_small] with n hn h8 hqs
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let X : Ω → ℝ := fun ω => minWeight weight n ω / (n : ℝ)
    let E1 : Set Ω := {ω | minWeight weight n ω ≤ (n : ℝ) * x'}
    let E2 : Set Ω := {ω | (n : ℝ) * x' < minWeight weight n ω}
    let E3 : Set Ω := minAverage weight n ⁻¹' Ici (c + η)
    have hE1_meas : MeasurableSet E1 :=
      measurableSet_le (measurable_minWeight (fun e => (hdist e).1) n) measurable_const
    have hE2_meas : MeasurableSet E2 :=
      measurableSet_lt measurable_const (measurable_minWeight (fun e => (hdist e).1) n)
    have hE3_meas : MeasurableSet E3 :=
      measurable_minAverage hd (fun e => (hdist e).1) hn measurableSet_Ici
    have hX_pt : ∀ᵐ ω ∂μ, X ω ≤
        E1.indicator (fun _ => x') ω + E2.indicator (fun _ => c + η) ω +
        ε0 * (X ω) ^ 2 + E3.indicator (fun _ => 1 / (4 * ε0)) ω := by
      filter_upwards [ae_nonneg_minWeight hd hdist n] with ω hω
      have hX_eq_avg : X ω = minAverage weight n ω :=
        (minAverage_eq_minWeight_div hd weight hn ω).symm
      have hsq_nn : 0 ≤ ε0 * (X ω) ^ 2 := mul_nonneg hε0_pos.le (sq_nonneg _)
      by_cases h1 : ω ∈ E1
      · have h2 : ω ∉ E2 := by simp [E1, E2] at h1 ⊢; exact h1
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
        have hX_le : X ω ≤ x' := (div_le_iff₀ hn').mpr (by simpa [E1, mul_comm] using h1)
        have h3_nn : 0 ≤ E3.indicator (fun _ => 1 / (4 * ε0)) ω :=
          Set.indicator_nonneg (fun _ _ => div_nonneg zero_le_one (mul_nonneg (by norm_num) hε0_pos.le)) ω
        linarith only [hX_le, h3_nn, hsq_nn]
      · have h2 : ω ∈ E2 := by simp only [E1, E2, mem_ofPred_eq, not_le] at h1 ⊢; exact h1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_add]
        by_cases h3 : ω ∈ E3
        · rw [Set.indicator_of_mem h3]
          have hsq : 0 ≤ (2 * ε0 * X ω - 1) ^ 2 := sq_nonneg _
          have hquad : X ω ≤ ε0 * (X ω) ^ 2 + 1 / (4 * ε0) := by
            have h4 : 0 < 4 * ε0 := mul_pos (by norm_num) hε0_pos
            rw [← sub_nonneg]
            have heq : ε0 * (X ω) ^ 2 + 1 / (4 * ε0) - X ω =
                (2 * ε0 * X ω - 1) ^ 2 / (4 * ε0) := by field_simp [h4.ne']; ring
            rw [heq]
            exact div_nonneg hsq h4.le
          linarith only [hquad, hc_pos, hη_pos]
        · rw [Set.indicator_of_notMem h3, add_zero]
          have hlt : X ω < c + η := by
            simp only [E3, mem_preimage, mem_Ici, not_le, ← hX_eq_avg] at h3
            exact h3
          linarith only [hlt, hsq_nn]
    have hX_int : Integrable X μ := (integrable_minWeight hd hdist n).div_const _
    have hX2_int : Integrable (fun ω => ε0 * (X ω) ^ 2) μ := by
      have : (fun ω => ε0 * (X ω) ^ 2) = fun ω => (ε0 / (n : ℝ) ^ 2) * (minWeight weight n ω) ^ 2 := by
        funext ω; simp only [X, div_pow]; ring
      rw [this]
      exact (integrable_sq_minWeight hd hdist n).const_mul _
    have hI1 : Integrable (E1.indicator fun _ => x') μ := (integrable_const _).indicator hE1_meas
    have hI2 : Integrable (E2.indicator fun _ => c + η) μ := (integrable_const _).indicator hE2_meas
    have hI3 : Integrable (E3.indicator fun _ => 1 / (4 * ε0)) μ := (integrable_const _).indicator hE3_meas
    have hI12 : Integrable (fun ω => E1.indicator (fun _ => x') ω + E2.indicator (fun _ => c + η) ω) μ :=
      hI1.add hI2
    have hI123 : Integrable (fun ω =>
        E1.indicator (fun _ => x') ω + E2.indicator (fun _ => c + η) ω + ε0 * (X ω) ^ 2) μ :=
      hI12.add hX2_int
    have hle := integral_mono_ae hX_int (hI123.add hI3) hX_pt
    dsimp only [Pi.add_apply] at hle
    rw [integral_add hI123 hI3,
      integral_add hI12 hX2_int,
      integral_add hI1 hI2,
      integral_indicator_const _ hE1_meas,
      integral_indicator_const _ hE2_meas,
      integral_indicator_const _ hE3_meas,
      integral_const_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Measure.real, Measure.real, Measure.real] at hle
    have hE2_eq : (μ E2).toReal = 1 - lowerProb μ weight n x' := by
      have hce : E2 = E1ᶜ := by ext ω; simp [E1, E2, not_le]
      rw [hce, prob_compl_eq_one_sub hE1_meas,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    have hX_mean : ∫ ω, X ω ∂μ = meanMinWeight μ weight n / (n : ℝ) := by
      dsimp only [X, meanMinWeight]
      exact integral_div _ _
    have h2nd := second_moment_minAverage_le hd hdist hn
    have hterm_sq : ε0 * ∫ ω, (X ω) ^ 2 ∂μ ≤ η / 4 := by
      have h1 := mul_le_mul_of_nonneg_left h2nd hε0_pos.le
      have h2 : ε0 * (2 * (d : ℝ) ^ 2) = η / 4 := by
        simp only [ε0]; field_simp [hd_pos.ne']; ring
      linarith only [h1, h2]
    have hterm_tail : (μ E3).toReal * (1 / (4 * ε0)) ≤ η / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hqs (show 0 ≤ 1 / (4 * ε0) by positivity)
      have h2 : ε0 * η * (1 / (4 * ε0)) = η / 4 := by field_simp [hε0_pos.ne']
      linarith only [h1, h2]
    rw [hX_mean, hE2_eq] at hle
    change meanMinWeight μ weight n / (n : ℝ) ≤
        lowerProb μ weight n x' * x' + (1 - lowerProb μ weight n x') * (c + η) +
          ε0 * ∫ ω, (X ω) ^ 2 ∂μ + (μ E3).toReal * (1 / (4 * ε0)) at hle
    have hlin : lowerProb μ weight n x' * x' + (1 - lowerProb μ weight n x') * (c + η) ≤
        c + η - (c + η - x') * (1 / 8) := by
      have hdiff_pos : 0 ≤ c + η - x' := by linarith only [hx'_lt_c, hη_pos]
      have h1 := mul_le_mul_of_nonneg_left h8 hdiff_pos
      linarith only [h1]
    have hη_def : 16 * η = c - x' := by simp only [η]; ring
    linarith only [hle, hlin, hterm_sq, hterm_tail, hη_def, hx'_lt_c]
  have hle_c := le_of_tendsto hc_lim hmean_lt
  linarith only [hle_c, hx'_lt_c]

/-! ### 5F: Upper-tail lower bound, local lower bounds, and `main_dge2` -/

private lemma lowerRate_eq_zero_of_ge {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {L : ℝ → ℝ}
    (hL : ∀ x > 0, Tendsto (fun n : ℕ => negLogLowerProb μ weight x n / (n : ℝ)) atTop (𝓝 (L x)))
    {c : ℝ} (hc_pos : 0 < c)
    (hupper : ∀ y > c,
      limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici y))) atTop ≤
        ((-(y - c) : ℝ) : EReal))
    {x : ℝ} (hcx : c ≤ x) :
    L x = 0 := by
  have hd : 0 < d := by omega
  have hgt : ∀ y > c, L y = 0 := by
    intro y hyc
    have hy0 : 0 < y := hc_pos.trans hyc
    have hq_zero : Tendsto (fun n : ℕ => (μ (minAverage weight n ⁻¹' Ici y)).toReal)
        atTop (𝓝 0) := by
      have hup := hupper y hyc
      have hlt : limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici y))) atTop <
          ((-((y - c) / 2) : ℝ) : EReal) := by
        refine lt_of_le_of_lt hup ?_
        rw [EReal.coe_lt_coe_iff]
        linarith
      have hev := Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
      have hexp0 : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * -((y - c) / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)
      refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hexp0
      filter_upwards [eventually_gt_atTop 0, hev] with n hn hlt_n
      have hle := scaledLog_le_exp_of_lt hn (measure_ne_top μ _) hlt_n
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
    have hlp_one : Tendsto (fun n : ℕ => lowerProb μ weight n y) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 - (μ (minAverage weight n ⁻¹' Ici y)).toReal)
          atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hq_zero
      rw [sub_zero] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have huniv : (Set.univ : Set Ω) ⊆
            {ω | minWeight weight n ω ≤ (n : ℝ) * y} ∪ (minAverage weight n ⁻¹' Ici y) := by
          intro ω _
          by_cases h : minWeight weight n ω ≤ (n : ℝ) * y
          · exact Or.inl h
          · right
            simp only [mem_preimage, mem_Ici, minAverage_eq_minWeight_div hd weight hn ω]
            rw [le_div_iff₀ hn']
            linarith
        have hmu : (1 : ENNReal) ≤
            μ {ω | minWeight weight n ω ≤ (n : ℝ) * y} + μ (minAverage weight n ⁻¹' Ici y) := by
          calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
            _ ≤ μ ({ω | minWeight weight n ω ≤ (n : ℝ) * y} ∪ (minAverage weight n ⁻¹' Ici y)) :=
              measure_mono huniv
            _ ≤ μ {ω | minWeight weight n ω ≤ (n : ℝ) * y} + μ (minAverage weight n ⁻¹' Ici y) :=
              measure_union_le _ _
        have htr := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hmu
        rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at htr
        unfold lowerProb
        linarith
      · exact Eventually.of_forall fun n => by
          unfold lowerProb
          have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ)
            (s := {ω | minWeight weight n ω ≤ (n : ℝ) * y}))
          rwa [ENNReal.toReal_one] at this
    have hlog_zero : Tendsto (fun n : ℕ => negLogLowerProb μ weight y n) atTop (𝓝 0) := by
      have hcont := (Real.continuousAt_log one_ne_zero).tendsto.comp hlp_one
      rw [Real.log_one] at hcont
      simpa [negLogLowerProb] using hcont.neg
    have hdiv_zero : Tendsto (fun n : ℕ => negLogLowerProb μ weight y n / (n : ℝ)) atTop (𝓝 0) := by
      simpa using hlog_zero.div_atTop tendsto_natCast_atTop_atTop
    exact tendsto_nhds_unique (hL y hy0) hdiv_zero
  rcases eq_or_lt_of_le hcx with rfl | hlt
  · have hcont := (lowerRate_properties hd2 hind hdist hL).2.2.2.1.continuousAt (Ioi_mem_nhds hc_pos)
    have hseq : Tendsto (fun k : ℕ => c + 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
      have h0 : Tendsto (fun k : ℕ => c + 1 / ((k : ℝ) + 1)) atTop (𝓝 (c + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa using h0
    have hLc : Tendsto (fun k : ℕ => L (c + 1 / ((k : ℝ) + 1))) atTop (𝓝 (L c)) :=
      hcont.tendsto.comp hseq
    have hzero : (fun k : ℕ => L (c + 1 / ((k : ℝ) + 1))) = fun _ => 0 :=
      funext fun k => hgt _ (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    rw [hzero] at hLc
    exact tendsto_nhds_unique hLc tendsto_const_nhds
  · exact hgt x hlt

private lemma lowerRate_strictAnti {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {L : ℝ → ℝ}
    (hL : ∀ x > 0, Tendsto (fun n : ℕ => negLogLowerProb μ weight x n / (n : ℝ)) atTop (𝓝 (L x)))
    {c : ℝ} (hLc : L c = 0)
    (hLpos : ∀ x ∈ Ioo 0 c, 0 < L x)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hvc : v < c) :
    L v < L u := by
  have hconv := (lowerRate_properties hd2 hind hdist hL).2.2.1
  let θ : ℝ := (c - v) / (c - u)
  have hcu : 0 < c - u := by linarith
  have hθ0 : 0 < θ := div_pos (by linarith) hcu
  have hθ1 : θ < 1 := (div_lt_one hcu).mpr (by linarith)
  have hv_eq : θ * u + (1 - θ) * c = v := by
    simp only [θ]
    field_simp [hcu.ne']
    ring
  have hconv' := hconv.2
  have hineq := hconv' hu (hu.trans (huv.trans hvc)) (a := θ) (b := 1 - θ)
    hθ0.le (by linarith) (by ring)
  simp only [smul_eq_mul, hv_eq, hLc, mul_zero, add_zero] at hineq
  have hLu : 0 < L u := hLpos u ⟨hu, huv.trans hvc⟩
  nlinarith

private lemma upper_tail_root_cut_step {d : ℕ} (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {c y ε δ : ℝ} (hc_pos : 0 < c) (hyc : c < y) (hδ_pos : 0 < δ)
    (hδ_le_c2 : δ ≤ c / 2) (hδ_le_ε4 : δ ≤ ε / 4)
    (hsum_real : Summable (fun k : ℕ => (μ {ω | minWeight weight k ω ≤ (k : ℝ) * (c - δ)}).toReal))
    {K0 n : ℕ} (hn : K0 + 1 ≤ n)
    (hK0 : ∑' k : ℕ, (μ {ω | minWeight weight (k + K0) ω ≤ ((k + K0 : ℕ) : ℝ) * (c - δ)}).toReal ≤
      1 / (2 * (d : ℝ)))
    (hhalf : Real.exp ((n : ℝ) * (-(ε / 2))) ≤ 1 / 2)
    (hcut : (d : ℝ) * (c - δ) + (d : ℝ) * (c * (K0 : ℝ)) ≤ (ε / 4) * (n : ℝ)) :
    ENNReal.ofReal (Real.exp ((n : ℝ) * (-(y - c) - ε))) ≤ μ (minAverage weight n ⁻¹' Ici y) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  have hcmd : c - δ ∈ Ioo 0 c := ⟨by linarith, by linarith⟩
  have hn1 : 1 ≤ n := by omega
  let M : ℝ := (y - c + ε / 2) * (n : ℝ)
  have hM_nn : 0 ≤ M := mul_nonneg (by linarith) (Nat.cast_nonneg n)
  let rootSet : Finset (Edge d) := Finset.univ.image rootEdge
  let deepSet : Finset (Edge d) :=
    Finset.univ.biUnion fun i : Fin d => (edgesUpTo d n).image (shiftEdge [i])
  have hdisj_rd : Disjoint rootSet deepSet := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨i, _, rfl⟩
    rcases Finset.mem_biUnion.mp he2 with ⟨j, _, hej⟩
    rcases Finset.mem_image.mp hej with ⟨u, _, hEq⟩
    have hlen := congrArg (fun x : Edge d => x.val.length) hEq
    simp only [shiftEdge, rootEdge, List.length_append, List.length_singleton] at hlen
    have := List.length_pos_iff.mpr u.2; omega
  let An : Set Ω := ⋂ i ∈ (Finset.univ : Finset (Fin d)), {ω | M ≤ weight (rootEdge i) ω}
  let Bn : Set Ω := ⋂ i ∈ (Finset.univ : Finset (Fin d)),
    ⋂ k ∈ Finset.Ico K0 n, {ω | (k : ℝ) * (c - δ) < minWeight (shiftWeight weight [i]) k ω}
  have hAn_meas_val : μ An = ENNReal.ofReal (Real.exp ((n : ℝ) * (-(y - c) - ε / 2))) := by
    have hdisj_i : PairwiseDisjoint ((Finset.univ : Finset (Fin d)) : Set (Fin d))
        (fun i : Fin d => ({rootEdge i} : Finset (Edge d))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_singleton]
      intro h
      exact hij (congrArg (fun e : Edge d => e.val.head e.2) h)
    have hbi := block_measure_biInter hind (fun e => (hdist e).1)
      (Finset.univ : Finset (Fin d)) (fun i : Fin d => ({rootEdge i} : Finset (Edge d)))
      hdisj_i (fun i u => u ⟨rootEdge i, Finset.mem_singleton_self _⟩)
      (fun _ _ => measurable_pi_apply _) (fun _ => Ici M) (fun _ _ => measurableSet_Ici)
    have heach : ∀ i : Fin d, μ {ω | M ≤ weight (rootEdge i) ω} =
        ENNReal.ofReal (Real.exp (-(1 / (d : ℝ) * M))) := by
      intro i
      change μ ((weight (rootEdge i)) ⁻¹' Ici M) = _
      rw [← Measure.map_apply (hdist _).1 measurableSet_Ici, (hdist _).2,
        expMeasure_Ici_eq hr hM_nn]
    change μ (⋂ i ∈ (Finset.univ : Finset (Fin d)),
      {ω | (fun u : ({rootEdge i} : Finset (Edge d)) → ℝ =>
        u ⟨rootEdge i, Finset.mem_singleton_self _⟩) (fun e => weight e.1 ω) ∈ Ici M}) = _
    rw [hbi]
    have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        μ {ω | (fun u : ({rootEdge i} : Finset (Edge d)) → ℝ =>
          u ⟨rootEdge i, Finset.mem_singleton_self _⟩) (fun e => weight e.1 ω) ∈ Ici M} =
          ENNReal.ofReal (Real.exp (-(1 / (d : ℝ) * M))) := fun i _ => heach i
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    simp only [M]
    field_simp [hd_pos.ne']
    ring
  have hBn_ge : ENNReal.ofReal (1 / 2) ≤ μ Bn := by
    have hBn_meas : MeasurableSet Bn :=
      Finset.measurableSet_biInter _ fun i _ =>
        Finset.measurableSet_biInter _ fun k _ =>
          measurableSet_lt measurable_const
            (measurable_minWeight (fun e => (hdist (shiftEdge [i] e)).1) k)
    have hcompl_sub : Bnᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin d)),
        ⋃ k ∈ Finset.Ico K0 n, {ω | minWeight (shiftWeight weight [i]) k ω ≤ (k : ℝ) * (c - δ)} := by
      intro ω hω
      simp only [Bn, mem_compl_iff, mem_iInter, mem_ofPred_eq] at hω
      push Not at hω
      rcases hω with ⟨i, hi, k, hk, hle⟩
      exact Set.mem_biUnion hi (Set.mem_biUnion hk hle)
    have hcompl_le : (μ Bnᶜ).toReal ≤ 1 / 2 := by
      have h1 : μ Bnᶜ ≤ ∑ i ∈ (Finset.univ : Finset (Fin d)),
          ∑ k ∈ Finset.Ico K0 n,
            μ {ω | minWeight (shiftWeight weight [i]) k ω ≤ (k : ℝ) * (c - δ)} :=
        (measure_mono hcompl_sub).trans
          ((measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _))
      have heq_k : ∀ (i : Fin d) (k : ℕ),
          μ {ω | minWeight (shiftWeight weight [i]) k ω ≤ (k : ℝ) * (c - δ)} =
            μ {ω | minWeight weight k ω ≤ (k : ℝ) * (c - δ)} := by
        intro i k
        have hsw_m : Measurable (minWeight (shiftWeight weight [i]) k) :=
          measurable_minWeight (fun e => (hdist (shiftEdge [i] e)).1) k
        have hw_m : Measurable (minWeight weight k) :=
          measurable_minWeight (fun e => (hdist e).1) k
        change μ (minWeight (shiftWeight weight [i]) k ⁻¹' Iic ((k : ℝ) * (c - δ))) =
          μ (minWeight weight k ⁻¹' Iic ((k : ℝ) * (c - δ)))
        rw [← Measure.map_apply hsw_m measurableSet_Iic,
          map_minWeight_shiftWeight hd hind hdist [i] k,
          Measure.map_apply hw_m measurableSet_Iic]
      have hto := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun i _ =>
        ENNReal.sum_lt_top.mpr fun k _ => measure_lt_top μ _).ne h1
      rw [ENNReal.toReal_sum (fun i _ => (ENNReal.sum_lt_top.mpr fun k _ => measure_lt_top μ _).ne)] at hto
      have hsum_i : ∀ i : Fin d,
          (∑ k ∈ Finset.Ico K0 n,
            μ {ω | minWeight (shiftWeight weight [i]) k ω ≤ (k : ℝ) * (c - δ)}).toReal ≤
          ∑' k : ℕ, (μ {ω | minWeight weight (k + K0) ω ≤ ((k + K0 : ℕ) : ℝ) * (c - δ)}).toReal := by
        intro i
        rw [ENNReal.toReal_sum (fun k _ => measure_ne_top μ _)]
        have hcongr : ∑ k ∈ Finset.Ico K0 n,
            (μ {ω | minWeight (shiftWeight weight [i]) k ω ≤ (k : ℝ) * (c - δ)}).toReal =
            ∑ k ∈ Finset.range (n - K0),
            (μ {ω | minWeight weight (k + K0) ω ≤ ((k + K0 : ℕ) : ℝ) * (c - δ)}).toReal := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [heq_k i (K0 + k), add_comm K0 k]
        rw [hcongr]
        exact (hsum_real.comp_injective (add_left_injective K0)).sum_le_tsum _
          (fun _ _ => ENNReal.toReal_nonneg)
      have htot : (μ Bnᶜ).toReal ≤ (d : ℝ) *
          ∑' k : ℕ, (μ {ω | minWeight weight (k + K0) ω ≤ ((k + K0 : ℕ) : ℝ) * (c - δ)}).toReal := by
        refine hto.trans ?_
        calc ∑ i : Fin d, (∑ k ∈ Finset.Ico K0 n,
              μ {ω | minWeight (shiftWeight weight [i]) k ω ≤ (k : ℝ) * (c - δ)}).toReal
            ≤ ∑ _i : Fin d, ∑' k : ℕ,
              (μ {ω | minWeight weight (k + K0) ω ≤ ((k + K0 : ℕ) : ℝ) * (c - δ)}).toReal :=
              Finset.sum_le_sum fun i _ => hsum_i i
          _ = (d : ℝ) * ∑' k : ℕ,
              (μ {ω | minWeight weight (k + K0) ω ≤ ((k + K0 : ℕ) : ℝ) * (c - δ)}).toReal := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hK0 hd_pos.le
      have hcancel : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by field_simp [hd_pos.ne']
      linarith only [htot, hmul, hcancel]
    rw [prob_compl_eq_one_sub hBn_meas,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hcompl_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ Bn)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hAnBn_indep : μ (An ∩ Bn) = μ An * μ Bn := by
    classical
    let fA : (rootSet → ℝ) → ℝ := fun u =>
      if ∀ i : Fin d, M ≤ u ⟨rootEdge i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ then 1 else 0
    have hfA_meas : Measurable fA := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have hset : {u : rootSet → ℝ | ∀ i : Fin d,
          M ≤ u ⟨rootEdge i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩} =
          ⋂ i ∈ (Finset.univ : Finset (Fin d)),
            {u | M ≤ u ⟨rootEdge i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩} := by
        ext u; simp
      rw [hset]
      exact Finset.measurableSet_biInter _ fun i _ => measurableSet_le measurable_const (measurable_pi_apply _)
    have hF_ik : ∀ (i : Fin d) (k : ℕ), k < n →
        ∃ F : (deepSet → ℝ) → ℝ, Measurable F ∧
          ∀ ω : Ω, minWeight (shiftWeight weight [i]) k ω = F (fun e => weight e.1 ω) := by
      intro i k hkn
      obtain ⟨F0, hF0m, hF0e⟩ := minWeight_as_block_fn hd [i] k
      have hsub_ds : (edgesUpTo d k).image (shiftEdge [i]) ⊆ deepSet := by
        intro e he
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
        exact Finset.mem_image_of_mem _ ((mem_edgesUpTo_iff u).mpr
          (((mem_edgesUpTo_iff u).mp hu).trans hkn.le))
      refine ⟨fun u => F0 (fun e => u ⟨e.1, hsub_ds e.2⟩),
        hF0m.comp (measurable_pi_lambda _ fun e => measurable_pi_apply _),
        fun ω => hF0e weight ω⟩
    let fB : (deepSet → ℝ) → ℝ := fun u =>
      if ∀ i : Fin d, ∀ k (hk : k ∈ Finset.Ico K0 n),
        (k : ℝ) * (c - δ) <
          (Classical.choose (hF_ik i k (Finset.mem_Ico.mp hk).2)) u
      then 1 else 0
    have hfB_meas : Measurable fB := by
      refine Measurable.ite ?_ measurable_const measurable_const
      have hset : {u : deepSet → ℝ | ∀ i : Fin d, ∀ k (hk : k ∈ Finset.Ico K0 n),
          (k : ℝ) * (c - δ) < (Classical.choose (hF_ik i k (Finset.mem_Ico.mp hk).2)) u} =
          ⋂ i ∈ (Finset.univ : Finset (Fin d)),
            ⋂ k ∈ (Finset.Ico K0 n).attach,
              {u | (k.1 : ℝ) * (c - δ) < (Classical.choose (hF_ik i k.1 (Finset.mem_Ico.mp k.2).2)) u} := by
        ext u
        simp only [mem_ofPred_eq, mem_iInter, Finset.mem_univ, forall_true_left,
          Subtype.forall, Finset.mem_attach]
      rw [hset]
      refine Finset.measurableSet_biInter _ fun i _ =>
        Finset.measurableSet_biInter _ fun k _ =>
          measurableSet_lt measurable_const
            (Classical.choose_spec (hF_ik i k.1 (Finset.mem_Ico.mp k.2).2)).1
    have hind_rd := block_indepFun hind (fun e => (hdist e).1) hdisj_rd hfA_meas hfB_meas
    have hpreA : (fun ω => fA (fun e => weight e.1 ω)) ⁻¹' ({1} : Set ℝ) = An := by
      ext ω; simp [fA, An]
    have hpreB : (fun ω => fB (fun e => weight e.1 ω)) ⁻¹' ({1} : Set ℝ) = Bn := by
      ext ω
      simp only [fB, Bn, mem_preimage, mem_singleton_iff, mem_iInter, Finset.mem_univ,
        forall_true_left, mem_ofPred_eq]
      have hiff : (∀ (i : Fin d) (k : ℕ) (hk : k ∈ Finset.Ico K0 n),
          (k : ℝ) * (c - δ) < (Classical.choose (hF_ik i k (Finset.mem_Ico.mp hk).2))
            (fun e => weight e.1 ω)) ↔
          (∀ (i : Fin d) (k : ℕ), k ∈ Finset.Ico K0 n →
            (k : ℝ) * (c - δ) < minWeight (shiftWeight weight [i]) k ω) := by
        constructor <;> intro h i k hk
        · rw [(Classical.choose_spec (hF_ik i k (Finset.mem_Ico.mp hk).2)).2 ω]; exact h i k hk
        · rw [← (Classical.choose_spec (hF_ik i k (Finset.mem_Ico.mp hk).2)).2 ω]; exact h i k hk
      split_ifs with hcond
      · exact iff_of_true rfl (hiff.mp hcond)
      · exact iff_of_false zero_ne_one (mt hiff.mpr hcond)
    have hmul := hind_rd.measure_inter_preimage_eq_mul ({1} : Set ℝ) ({1} : Set ℝ)
      (measurableSet_singleton 1) (measurableSet_singleton 1)
    rwa [hpreA, hpreB] at hmul
  have hsub_y : An ∩ Bn ∩ {ω | ∀ e : Edge d, 0 < weight e ω} ⊆
      minAverage weight n ⁻¹' Ici y := by
    rintro ω ⟨⟨hA, hB⟩, hpos⟩
    simp only [An, Bn, mem_iInter, Finset.mem_univ, forall_true_left, mem_ofPred_eq] at hA hB hpos
    simp only [mem_preimage, mem_Ici, minAverage_eq_minWeight_div hd weight hn1 ω]
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hn']
    have hsub_cut : ∀ (i : Fin d) (k : ℕ), k < n →
        (c - δ) * (k : ℝ) - c * (K0 : ℝ) ≤ minWeight (shiftWeight weight [i]) k ω := by
      intro i k hkn
      by_cases hk : K0 ≤ k
      · have h1 := hB i k (Finset.mem_Ico.mpr ⟨hk, hkn⟩)
        have h2 : 0 ≤ c * (K0 : ℝ) := mul_nonneg hc_pos.le (Nat.cast_nonneg _)
        linarith only [h1, h2]
      · have hW_nn : 0 ≤ minWeight (shiftWeight weight [i]) k ω := by
          obtain ⟨T, _, hEq⟩ := exists_minWeight_eq hd (shiftWeight weight [i]) k ω
          rw [hEq]
          exact Finset.sum_nonneg fun e _ => (hpos (shiftEdge [i] e)).le
        have hk_le : (k : ℝ) ≤ (K0 : ℝ) := Nat.cast_le.mpr (by omega)
        have h1 : (c - δ) * (k : ℝ) ≤ c * (K0 : ℝ) :=
          mul_le_mul (by linarith only [hδ_pos]) hk_le (Nat.cast_nonneg k) hc_pos.le
        linarith only [hW_nn, h1]
    have hcut_ge := minWeight_ge_of_root_cut hd weight hn1 ω hM_nn hcmd.1.le
      (mul_nonneg hc_pos.le (Nat.cast_nonneg _)) hA hsub_cut
    have hδn : δ * (n : ℝ) ≤ (ε / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_le_ε4 hn'.le
    have hrew : M + (c - δ) * ((n : ℝ) - (d : ℝ)) - (d : ℝ) * (c * (K0 : ℝ)) =
        y * (n : ℝ) + (ε / 2) * (n : ℝ) - δ * (n : ℝ) -
          ((d : ℝ) * (c - δ) + (d : ℝ) * (c * (K0 : ℝ))) := by
      simp only [M]; ring
    linarith only [hcut_ge, hrew, hδn, hcut]
  have hAnBn_eq : μ (An ∩ Bn ∩ {ω | ∀ e : Edge d, 0 < weight e ω}) = μ (An ∩ Bn) := by
    apply le_antisymm (measure_mono Set.inter_subset_left)
    have hsub : An ∩ Bn ⊆ (An ∩ Bn ∩ {ω | ∀ e : Edge d, 0 < weight e ω}) ∪
        {ω | ∀ e : Edge d, 0 < weight e ω}ᶜ := by
      intro ω hω
      by_cases h : ∀ e : Edge d, 0 < weight e ω
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr h
    have hnull : μ ({ω | ∀ e : Edge d, 0 < weight e ω}ᶜ) = 0 := ae_iff.mp (ae_pos_all_edges hd hdist)
    calc μ (An ∩ Bn) ≤ μ ((An ∩ Bn ∩ {ω | ∀ e : Edge d, 0 < weight e ω}) ∪
            {ω | ∀ e : Edge d, 0 < weight e ω}ᶜ) := measure_mono hsub
      _ ≤ μ (An ∩ Bn ∩ {ω | ∀ e : Edge d, 0 < weight e ω}) +
            μ ({ω | ∀ e : Edge d, 0 < weight e ω}ᶜ) := measure_union_le _ _
      _ = μ (An ∩ Bn ∩ {ω | ∀ e : Edge d, 0 < weight e ω}) := by rw [hnull, add_zero]
  calc ENNReal.ofReal (Real.exp ((n : ℝ) * (-(y - c) - ε)))
      = ENNReal.ofReal (Real.exp ((n : ℝ) * (-(y - c) - ε / 2))) *
          ENNReal.ofReal (Real.exp ((n : ℝ) * (-(ε / 2)))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
    _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (-(y - c) - ε / 2))) * ENNReal.ofReal (1 / 2) :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hhalf) zero_le
    _ ≤ μ An * μ Bn := by
        rw [hAn_meas_val]
        exact mul_le_mul_of_nonneg_left hBn_ge zero_le
    _ = μ (An ∩ Bn ∩ {ω | ∀ e : Edge d, 0 < weight e ω}) := by
        rw [hAnBn_eq, hAnBn_indep]
    _ ≤ μ (minAverage weight n ⁻¹' Ici y) := measure_mono hsub_y

private lemma upper_tail_liminf_ge {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {weight : Edge d → Ω → ℝ}
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ)))
    {L : ℝ → ℝ}
    (hL : ∀ x > 0, Tendsto (fun n : ℕ => negLogLowerProb μ weight x n / (n : ℝ)) atTop (𝓝 (L x)))
    {c : ℝ} (hc_pos : 0 < c)
    (hLpos : ∀ x ∈ Ioo 0 c, 0 < L x)
    {y : ℝ} (hyc : c < y) :
    ((-(y - c) : ℝ) : EReal) ≤
      liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici y))) atTop := by
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine le_liminf_scaledLog_of_eventually_exp (fun _ => measure_ne_top μ _) fun ε hε => ?_
  let δ : ℝ := min (ε / 4) (c / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (half_pos hc_pos)
  have hδ_le_c2 : δ ≤ c / 2 := min_le_right _ _
  have hδ_le_ε4 : δ ≤ ε / 4 := min_le_left _ _
  have hcmd : c - δ ∈ Ioo 0 c := ⟨by linarith, by linarith⟩
  have hL_cmd : 0 < L (c - δ) := hLpos (c - δ) hcmd
  -- Summability of lower tail at c - δ
  have hlimsup_cmd : limsup (fun n => scaledLog n (μ {ω | minWeight weight n ω ≤ (n : ℝ) * (c - δ)})) atTop ≤
      ((-(L (c - δ)) : ℝ) : EReal) := by
    refine limsup_scaledLog_le_of_eventually_exp fun η hη => ?_
    have hev := (hL (c - δ) hcmd.1).eventually (Ici_mem_nhds (by linarith : L (c - δ) - η < L (c - δ)))
    filter_upwards [eventually_gt_atTop 0, hev] with n hn hge
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmul : (n : ℝ) * (L (c - δ) - η) ≤ negLogLowerProb μ weight (c - δ) n := by
      rwa [le_div_iff₀ hn', mul_comm] at hge
    have hlp_pos := lowerProb_pos hd hind hdist hcmd.1 n
    have hle_real : lowerProb μ weight n (c - δ) ≤ Real.exp ((n : ℝ) * (-L (c - δ) + η)) := by
      rw [← Real.exp_log hlp_pos]
      apply Real.exp_le_exp.mpr
      unfold negLogLowerProb at hmul
      linarith only [hmul]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hsum_fin : ∑' k : ℕ, μ {ω | minWeight weight k ω ≤ (k : ℝ) * (c - δ)} ≠ ∞ :=
    summable_of_limsup_scaledLog_neg (fun _ => measure_ne_top μ _) hL_cmd hlimsup_cmd
  have hsum_real : Summable (fun k : ℕ => (μ {ω | minWeight weight k ω ≤ (k : ℝ) * (c - δ)}).toReal) :=
    ENNReal.summable_toReal hsum_fin
  have htail_zero : Tendsto (fun K : ℕ =>
      ∑' k : ℕ, (μ {ω | minWeight weight (k + K) ω ≤ ((k + K : ℕ) : ℝ) * (c - δ)}).toReal)
      atTop (𝓝 0) := by
    let f : ℕ → ℝ := fun k => (μ {ω | minWeight weight k ω ≤ (k : ℝ) * (c - δ)}).toReal
    have hEq : (fun K : ℕ => ∑' k : ℕ, f (k + K)) =
        fun K : ℕ => (∑' k : ℕ, f k) - ∑ k ∈ Finset.range K, f k := by
      funext K
      have hsplit := hsum_real.sum_add_tsum_nat_add K
      linarith
    change Tendsto (fun K : ℕ => ∑' k : ℕ, f (k + K)) atTop (𝓝 0)
    rw [hEq]
    have ht : Tendsto (fun K : ℕ => (∑' k : ℕ, f k) - ∑ k ∈ Finset.range K, f k)
        atTop (𝓝 ((∑' k : ℕ, f k) - ∑' k : ℕ, f k)) :=
      tendsto_const_nhds.sub hsum_real.hasSum.tendsto_sum_nat
    rwa [sub_self] at ht
  obtain ⟨K0, hK0⟩ :=
    (htail_zero.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity))).exists
  have hN_half : ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (-(ε / 2))) ≤ 1 / 2 := by
    have h0 : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (-(ε / 2)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)
    exact h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hN_cut : ∀ᶠ n : ℕ in atTop,
      (d : ℝ) * (c - δ) + (d : ℝ) * (c * (K0 : ℝ)) ≤ (ε / 4) * (n : ℝ) := by
    have ht : Tendsto (fun n : ℕ => (ε / 4) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    exact ht.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (K0 + 1), hN_half, hN_cut] with n hn hhalf hcut
  exact upper_tail_root_cut_step hd hind hdist hc_pos hyc hδ_pos hδ_le_c2 hδ_le_ε4
    hsum_real hn hK0 hhalf hcut

private lemma main_dge2 {d : ℕ} (hd2 : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (weight : Edge d → Ω → ℝ)
    (hind : iIndepFun weight μ)
    (hdist : ∀ e, Measurable (weight e) ∧ Measure.map (weight e) μ = expMeasure (1 / (d : ℝ))) :
    ∃ (I : ℝ → EReal) (c : ℝ), GoodRate I ∧ LargeDeviations μ (minAverage weight) I ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => minAverage weight n ω) atTop (nhds c)) := by
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr : (0 : ℝ) < 1 / (d : ℝ) := one_div_pos.mpr hd_pos
  -- Define L(x) via Fekete subadditivity
  let L : ℝ → ℝ := fun x =>
    if hx : 0 < x then (negLogLowerProb_subadditive hd2 hind hdist hx).lim else 0
  have hL : ∀ x > 0, Tendsto (fun n : ℕ => negLogLowerProb μ weight x n / (n : ℝ)) atTop (𝓝 (L x)) := by
    intro x hx
    simp only [L, dif_pos hx]
    have hC_nn : 0 ≤ -Real.log (1 - Real.exp (-(1 / (d : ℝ) * x))) := by
      have h1m_pos : 0 < 1 - Real.exp (-(1 / (d : ℝ) * x)) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
      have h1m_le1 : 1 - Real.exp (-(1 / (d : ℝ) * x)) ≤ 1 := by linarith [Real.exp_pos (-(1 / (d : ℝ) * x))]
      linarith [Real.log_nonpos h1m_pos.le h1m_le1]
    exact subaddShift_tendsto_div (negLogLowerProb_subadditive hd2 hind hdist hx)
      (negLogLowerProb_nonneg hd hind hdist hx) hC_nn
  obtain ⟨hL_nn, hL_anti, _, hL_cont, hL_zero⟩ := lowerRate_properties hd2 hind hdist hL
  -- Define c via Fekete subadditivity of meanMinWeight
  have hsub_c := meanMinWeight_subadditive hd2 hind hdist
  let c : ℝ := hsub_c.lim
  have hc_lim : Tendsto (fun n : ℕ => meanMinWeight μ weight n / (n : ℝ)) atTop (𝓝 c) :=
    subaddShift_tendsto_div hsub_c (meanMinWeight_nonneg hd hdist) hd_pos.le
  have hc_pos : 0 < c := limitConst_pos hd hind hdist hc_lim
  have hupper_gt : ∀ y > c,
      limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici y))) atTop ≤
        ((-(y - c) : ℝ) : EReal) :=
    fun y hy => upper_tail_limsup_le hd2 hind hdist hc_lim hy
  have hL_pos_lt : ∀ x ∈ Ioo 0 c, 0 < L x := fun x hx =>
    lowerRate_pos_of_lt hd2 hind hdist hL hc_pos hc_lim hupper_gt hx.1 hx.2
  have hL_zero_ge : ∀ x, c ≤ x → L x = 0 := fun x hx =>
    lowerRate_eq_zero_of_ge hd2 hind hdist hL hc_pos hupper_gt hx
  have hupper_lt : ∀ x ∈ Ioo 0 c,
      limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic x))) atTop ≤
        ((-(L x) : ℝ) : EReal) := by
    intro x hx
    refine limsup_scaledLog_le_of_eventually_exp fun ε hε => ?_
    have hev := (hL x hx.1).eventually (Ici_mem_nhds (by linarith : L x - ε < L x))
    filter_upwards [eventually_ge_atTop 1, hev] with n hn hge
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : (n : ℝ) * (L x - ε) ≤ negLogLowerProb μ weight x n := by
      rwa [le_div_iff₀ hn', mul_comm] at hge
    have hlp_pos := lowerProb_pos hd hind hdist hx.1 n
    have hle_real : lowerProb μ weight n x ≤ Real.exp ((n : ℝ) * (-L x + ε)) := by
      rw [← Real.exp_log hlp_pos]
      apply Real.exp_le_exp.mpr
      unfold negLogLowerProb at hmul
      linarith only [hmul]
    have hset : minAverage weight n ⁻¹' Iic x = {ω | minWeight weight n ω ≤ (n : ℝ) * x} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq,
        minAverage_eq_minWeight_div hd weight hn ω, div_le_iff₀ hn', mul_comm]
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hlower_lt_lim : ∀ x ∈ Ioo 0 c,
      ((-(L x) : ℝ) : EReal) ≤
        liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic x))) atTop := by
    intro x hx
    refine le_liminf_scaledLog_of_eventually_exp (fun _ => measure_ne_top μ _) fun ε hε => ?_
    have hev := (hL x hx.1).eventually (Iic_mem_nhds (by linarith : L x < L x + ε))
    filter_upwards [eventually_ge_atTop 1, hev] with n hn hle
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul : negLogLowerProb μ weight x n ≤ (n : ℝ) * (L x + ε) := by
      rwa [div_le_iff₀ hn', mul_comm] at hle
    have hlp_pos := lowerProb_pos hd hind hdist hx.1 n
    have hge_real : Real.exp ((n : ℝ) * (-L x - ε)) ≤ lowerProb μ weight n x := by
      rw [← Real.exp_log hlp_pos]
      apply Real.exp_le_exp.mpr
      unfold negLogLowerProb at hmul
      linarith only [hmul]
    have hset : minAverage weight n ⁻¹' Iic x = {ω | minWeight weight n ω ≤ (n : ℝ) * x} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_ofPred_eq,
        minAverage_eq_minWeight_div hd weight hn ω, div_le_iff₀ hn', mul_comm]
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hge_real
  -- Build the unimodal rate function g(x) = if x < c then L x else x - c
  let g : ℝ → ℝ := fun x => if x < c then L x else x - c
  have hg_nn : ∀ x > 0, 0 ≤ g x := by
    intro x hx
    dsimp only [g]
    split_ifs with hlt
    · exact hL_nn x hx
    · linarith
  have hg_c : g c = 0 := by simp [g]
  have hg_pos_lt : ∀ x ∈ Ioo 0 c, 0 < g x := by
    intro x hx
    simp only [g, if_pos hx.2]
    exact hL_pos_lt x hx
  have hg_pos_gt : ∀ x > c, 0 < g x := by
    intro x hx
    simp only [g, if_neg (not_lt.mpr hx.le)]
    linarith
  have hg_cont : ContinuousOn g (Ioi 0) := by
    intro x hx
    have hL_at : ContinuousAt L x := hL_cont.continuousAt (Ioi_mem_nhds hx)
    have hsub_at : ContinuousAt (fun t : ℝ => t - c) x :=
      (continuous_id.sub continuous_const).continuousAt
    have hcont_at : ContinuousAt g x := by
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · refine hL_at.congr ?_
        filter_upwards [Iio_mem_nhds hlt] with t ht
        simp only [g, if_pos (show t < c from ht)]
      · rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ1, hδ1, hL_d⟩ := Metric.continuousAt_iff.mp hL_at ε hε
        refine ⟨min δ1 ε, lt_min hδ1 hε, fun t ht => ?_⟩
        rw [hg_c, Real.dist_eq, sub_zero]
        dsimp only [g]
        split_ifs with htc
        · have h1 := hL_d (lt_of_lt_of_le ht (min_le_left _ _))
          rwa [hL_zero_ge c le_rfl, Real.dist_eq, sub_zero] at h1
        · have h2 : |t - c| < ε := lt_of_lt_of_le (by simpa [Real.dist_eq] using ht) (min_le_right _ _)
          exact h2
      · refine hsub_at.congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        simp only [g, if_neg (not_lt.mpr (show c < t from ht).le)]
    exact hcont_at.continuousWithinAt
  have hg_zero : Tendsto g (𝓝[>] 0) atTop := by
    refine hL_zero.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hc_pos] with x hx
    simp [g, hx.2]
  have hg_inf : Tendsto g atTop atTop := by
    have ht : Tendsto (fun x : ℝ => x - c) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop c] with x hx
    simp [g, not_lt.mpr hx]
  have hg_upper_lt : ∀ x ∈ Ioo 0 c,
      limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic x))) atTop ≤
        ((-(g x) : ℝ) : EReal) := by
    intro x hx
    simp only [g, if_pos hx.2]
    exact hupper_lt x hx
  have hg_upper_gt : ∀ x > c,
      limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop ≤
        ((-(g x) : ℝ) : EReal) := by
    intro x hx
    simp only [g, if_neg (not_lt.mpr hx.le)]
    exact hupper_gt x hx
  have hg_lower : ∀ x > 0, ∀ ε > 0,
      ((-(g x) : ℝ) : EReal) ≤
        liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε)))) atTop := by
    intro x hx ε hε
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · -- Case 0 < x < c
      simp only [g, if_pos hlt]
      let δ : ℝ := min (ε / 2) (x / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hx)
      have hxmd_pos : 0 < x - δ := by linarith [min_le_right (ε / 2) (x / 2)]
      have hxmd_lt : x - δ < x := by linarith
      have hstrict : L x < L (x - δ) :=
        lowerRate_strictAnti hd2 hind hdist hL (hL_zero_ge c le_rfl) hL_pos_lt hxmd_pos hxmd_lt hlt
      let gap : ℝ := L (x - δ) - L x
      have hgap_pos : 0 < gap := sub_pos.mpr hstrict
      refine le_liminf_scaledLog_of_eventually_exp (fun _ => measure_ne_top μ _) fun η hη => ?_
      let η' : ℝ := min (η / 2) (gap / 3)
      have hη'_pos : 0 < η' := lt_min (half_pos hη) (by positivity)
      have hev_lo : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (Real.exp ((n : ℝ) * (-L x - η'))) ≤ μ (minAverage weight n ⁻¹' Iic x) := by
        have hli := hlower_lt_lim x ⟨hx, hlt⟩
        have hlt_li : ((-L x - η' : ℝ) : EReal) <
            liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic x))) atTop :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hli
        filter_upwards [eventually_gt_atTop 0,
          Filter.eventually_lt_of_lt_liminf hlt_li (by isBoundedDefault)] with n hn hgt_n
        have hne0 : μ (minAverage weight n ⁻¹' Iic x) ≠ 0 := by
          intro h0; simp [scaledLog, h0] at hgt_n
        unfold scaledLog at hgt_n
        rw [if_neg hne0, EReal.coe_lt_coe_iff] at hgt_n
        have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlog : (n : ℝ) * (-L x - η') < Real.log (μ (minAverage weight n ⁻¹' Iic x)).toReal := by
          rwa [lt_inv_mul_iff₀ hn'] at hgt_n
        have hpos_r := ENNReal.toReal_pos hne0 (measure_ne_top μ _)
        have hle_r : Real.exp ((n : ℝ) * (-L x - η')) ≤ (μ (minAverage weight n ⁻¹' Iic x)).toReal := by
          rw [← Real.exp_log hpos_r]
          exact Real.exp_le_exp.mpr hlog.le
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hle_r
      have hev_hi : ∀ᶠ n : ℕ in atTop,
          μ (minAverage weight n ⁻¹' Iic (x - δ)) ≤
            ENNReal.ofReal (Real.exp ((n : ℝ) * (-L (x - δ) + η'))) := by
        have hup := hupper_lt (x - δ) ⟨hxmd_pos, hxmd_lt.trans hlt⟩
        have hlt_up : limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic (x - δ)))) atTop <
            ((-L (x - δ) + η' : ℝ) : EReal) :=
          lt_of_le_of_lt hup (EReal.coe_lt_coe_iff.mpr (by linarith))
        filter_upwards [eventually_gt_atTop 0,
          Filter.eventually_lt_of_limsup_lt hlt_up (by isBoundedDefault)] with n hn hlt_n
        exact scaledLog_le_exp_of_lt hn (measure_ne_top μ _) hlt_n
      have hev_gap : ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (-(gap / 3))) ≤ 1 / 2 :=
        (Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hev_half : ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (-(η / 2))) ≤ 1 / 2 :=
        (Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_gt_atTop 0, hev_lo, hev_hi, hev_gap, hev_half] with n hn hlo hhi hgap hhalf
      have hsub_inc : minAverage weight n ⁻¹' Iic x ⊆
          minAverage weight n ⁻¹' Iic (x - δ) ∪ minAverage weight n ⁻¹' Ioo (x - ε) (x + ε) := by
        intro ω hω
        simp only [mem_preimage, mem_Iic] at hω
        by_cases hle : minAverage weight n ω ≤ x - δ
        · exact Or.inl hle
        · refine Or.inr ⟨?_, ?_⟩
          · have : x - δ < minAverage weight n ω := not_le.mp hle
            linarith [min_le_left (ε / 2) (x / 2)]
          · linarith
      have hmeas_union := (measure_mono (μ := μ) hsub_inc).trans (measure_union_le _ _)
      have hto_u := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hmeas_union
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto_u
      have hto_lo := ENNReal.toReal_mono (measure_ne_top μ _) hlo
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto_lo
      have hto_hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto_hi
      have hratio : Real.exp ((n : ℝ) * (-L (x - δ) + η')) ≤
          (1 / 2) * Real.exp ((n : ℝ) * (-L x - η')) := by
        have h1 : (n : ℝ) * (-L (x - δ) + η') ≤ (n : ℝ) * (-(gap / 3)) + (n : ℝ) * (-L x - η') := by
          have hc : -L (x - δ) + η' ≤ -(gap / 3) + (-L x - η') := by
            have : η' ≤ gap / 3 := min_le_right _ _
            simp only [gap]; linarith
          have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
          linarith only [hmul]
        calc Real.exp ((n : ℝ) * (-L (x - δ) + η'))
            ≤ Real.exp ((n : ℝ) * (-(gap / 3)) + (n : ℝ) * (-L x - η')) := Real.exp_le_exp.mpr h1
          _ = Real.exp ((n : ℝ) * (-(gap / 3))) * Real.exp ((n : ℝ) * (-L x - η')) := Real.exp_add _ _
          _ ≤ (1 / 2) * Real.exp ((n : ℝ) * (-L x - η')) :=
              mul_le_mul_of_nonneg_right hgap (Real.exp_pos _).le
      have hdiff : (1 / 2) * Real.exp ((n : ℝ) * (-L x - η')) ≤
          (μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε))).toReal := by
        linarith only [hto_u, hto_lo, hto_hi, hratio]
      have hfinal : Real.exp ((n : ℝ) * (-L x - η)) ≤
          (μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε))).toReal := by
        have hη'_le : η' ≤ η / 2 := min_le_left _ _
        have h1 : (n : ℝ) * (-L x - η) ≤ (n : ℝ) * (-(η / 2)) + (n : ℝ) * (-L x - η') := by
          have hc : -L x - η ≤ -(η / 2) + (-L x - η') := by linarith
          have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
          linarith only [hmul]
        calc Real.exp ((n : ℝ) * (-L x - η))
            ≤ Real.exp ((n : ℝ) * (-(η / 2)) + (n : ℝ) * (-L x - η')) := Real.exp_le_exp.mpr h1
          _ = Real.exp ((n : ℝ) * (-(η / 2))) * Real.exp ((n : ℝ) * (-L x - η')) := Real.exp_add _ _
          _ ≤ (1 / 2) * Real.exp ((n : ℝ) * (-L x - η')) :=
              mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
          _ ≤ (μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε))).toReal := hdiff
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hfinal
    · -- Case x = c
      rw [hg_c]
      let δ : ℝ := min (ε / 2) (c / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hc_pos)
      have hcmd : c - δ ∈ Ioo 0 c := ⟨by linarith [min_le_right (ε / 2) (c / 2)], by linarith⟩
      refine le_liminf_scaledLog_of_eventually_exp (fun _ => measure_ne_top μ _) fun η hη => ?_
      have hlo_zero : Tendsto (fun n : ℕ => (μ (minAverage weight n ⁻¹' Iic (c - δ))).toReal)
          atTop (𝓝 0) := by
        have hup := hupper_lt (c - δ) hcmd
        have hLpos_d := hL_pos_lt (c - δ) hcmd
        have hlt_up : limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Iic (c - δ)))) atTop <
            ((-(L (c - δ) / 2) : ℝ) : EReal) :=
          lt_of_le_of_lt hup (EReal.coe_lt_coe_iff.mpr (by linarith))
        have hev := Filter.eventually_lt_of_limsup_lt hlt_up (by isBoundedDefault)
        have hexp0 := Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (by linarith : -(L (c - δ) / 2) < 0)
            tendsto_natCast_atTop_atTop)
        refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hexp0
        filter_upwards [eventually_gt_atTop 0, hev] with n hn hlt_n
        have hle := scaledLog_le_exp_of_lt hn (measure_ne_top μ _) hlt_n
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
      have hhi_zero : Tendsto (fun n : ℕ => (μ (minAverage weight n ⁻¹' Ici (c + δ))).toReal)
          atTop (𝓝 0) := by
        have hup := hupper_gt (c + δ) (by linarith)
        have hlt_up : limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici (c + δ)))) atTop <
            ((-(δ / 2) : ℝ) : EReal) :=
          lt_of_le_of_lt hup (EReal.coe_lt_coe_iff.mpr (by linarith))
        have hev := Filter.eventually_lt_of_limsup_lt hlt_up (by isBoundedDefault)
        have hexp0 := Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (by linarith : -(δ / 2) < 0)
            tendsto_natCast_atTop_atTop)
        refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hexp0
        filter_upwards [eventually_gt_atTop 0, hev] with n hn hlt_n
        have hle := scaledLog_le_exp_of_lt hn (measure_ne_top μ _) hlt_n
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
      have hev_half : ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (-0 - η)) ≤ 1 / 2 :=
        (Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hlo_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        hhi_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        hev_half] with n hlo hhi hhalf
      have hcover : (Set.univ : Set Ω) ⊆ minAverage weight n ⁻¹' Iic (c - δ) ∪
          (minAverage weight n ⁻¹' Ici (c + δ) ∪ minAverage weight n ⁻¹' Ioo (c - ε) (c + ε)) := by
        intro ω _
        by_cases h1 : minAverage weight n ω ≤ c - δ
        · exact Or.inl h1
        · by_cases h2 : c + δ ≤ minAverage weight n ω
          · exact Or.inr (Or.inl h2)
          · refine Or.inr (Or.inr ⟨?_, ?_⟩)
            · have : c - δ < minAverage weight n ω := not_le.mp h1
              linarith [min_le_left (ε / 2) (c / 2)]
            · have : minAverage weight n ω < c + δ := not_le.mp h2
              linarith [min_le_left (ε / 2) (c / 2)]
      have hmu := (measure_mono (μ := μ) hcover).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
      rw [measure_univ] at hmu
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,
          ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩⟩) hmu
      rw [ENNReal.toReal_one,
        ENNReal.toReal_add (measure_ne_top μ _)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto
      have hge_half : (1 / 2 : ℝ) ≤ (μ (minAverage weight n ⁻¹' Ioo (c - ε) (c + ε))).toReal := by
        linarith only [hto, hlo, hhi]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hhalf.trans hge_half)
    · -- Case x > c
      simp only [g, if_neg (not_lt.mpr hgt.le)]
      let δ : ℝ := ε / 2
      have hδ_pos : 0 < δ := half_pos hε
      refine le_liminf_scaledLog_of_eventually_exp (fun _ => measure_ne_top μ _) fun η hη => ?_
      let η' : ℝ := min (η / 2) (δ / 3)
      have hη'_pos : 0 < η' := lt_min (half_pos hη) (by positivity)
      have hev_lo : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (Real.exp ((n : ℝ) * (-(x - c) - η'))) ≤ μ (minAverage weight n ⁻¹' Ici x) := by
        have hli := upper_tail_liminf_ge hd2 hind hdist hL hc_pos hL_pos_lt hgt
        have hlt_li : ((-(x - c) - η' : ℝ) : EReal) <
            liminf (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici x))) atTop :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hli
        filter_upwards [eventually_gt_atTop 0,
          Filter.eventually_lt_of_lt_liminf hlt_li (by isBoundedDefault)] with n hn hgt_n
        have hne0 : μ (minAverage weight n ⁻¹' Ici x) ≠ 0 := by
          intro h0; simp [scaledLog, h0] at hgt_n
        unfold scaledLog at hgt_n
        rw [if_neg hne0, EReal.coe_lt_coe_iff] at hgt_n
        have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlog : (n : ℝ) * (-(x - c) - η') < Real.log (μ (minAverage weight n ⁻¹' Ici x)).toReal := by
          rwa [lt_inv_mul_iff₀ hn'] at hgt_n
        have hpos_r := ENNReal.toReal_pos hne0 (measure_ne_top μ _)
        have hle_r : Real.exp ((n : ℝ) * (-(x - c) - η')) ≤ (μ (minAverage weight n ⁻¹' Ici x)).toReal := by
          rw [← Real.exp_log hpos_r]
          exact Real.exp_le_exp.mpr hlog.le
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hle_r
      have hev_hi : ∀ᶠ n : ℕ in atTop,
          μ (minAverage weight n ⁻¹' Ici (x + δ)) ≤
            ENNReal.ofReal (Real.exp ((n : ℝ) * (-(x + δ - c) + η'))) := by
        have hup := hupper_gt (x + δ) (by linarith)
        have hlt_up : limsup (fun n => scaledLog n (μ (minAverage weight n ⁻¹' Ici (x + δ)))) atTop <
            ((-(x + δ - c) + η' : ℝ) : EReal) :=
          lt_of_le_of_lt hup (EReal.coe_lt_coe_iff.mpr (by linarith))
        filter_upwards [eventually_gt_atTop 0,
          Filter.eventually_lt_of_limsup_lt hlt_up (by isBoundedDefault)] with n hn hlt_n
        exact scaledLog_le_exp_of_lt hn (measure_ne_top μ _) hlt_n
      have hev_gap : ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (-(δ / 3))) ≤ 1 / 2 :=
        (Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hev_half : ∀ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) * (-(η / 2))) ≤ 1 / 2 :=
        (Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.atTop_mul_const_of_neg (by linarith) tendsto_natCast_atTop_atTop)).eventually
          (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [eventually_gt_atTop 0, hev_lo, hev_hi, hev_gap, hev_half] with n hn hlo hhi hgap hhalf
      have hsub_inc : minAverage weight n ⁻¹' Ici x ⊆
          minAverage weight n ⁻¹' Ici (x + δ) ∪ minAverage weight n ⁻¹' Ioo (x - ε) (x + ε) := by
        intro ω hω
        simp only [mem_preimage, mem_Ici] at hω
        by_cases hge : x + δ ≤ minAverage weight n ω
        · exact Or.inl hge
        · refine Or.inr ⟨?_, ?_⟩
          · linarith
          · have : minAverage weight n ω < x + δ := not_le.mp hge
            have hδε : δ < ε := by simp only [δ]; linarith
            linarith
      have hmeas_union := (measure_mono (μ := μ) hsub_inc).trans (measure_union_le _ _)
      have hto_u := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hmeas_union
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto_u
      have hto_lo := ENNReal.toReal_mono (measure_ne_top μ _) hlo
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto_lo
      have hto_hi := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto_hi
      have hratio : Real.exp ((n : ℝ) * (-(x + δ - c) + η')) ≤
          (1 / 2) * Real.exp ((n : ℝ) * (-(x - c) - η')) := by
        have h1 : (n : ℝ) * (-(x + δ - c) + η') ≤ (n : ℝ) * (-(δ / 3)) + (n : ℝ) * (-(x - c) - η') := by
          have hc : -(x + δ - c) + η' ≤ -(δ / 3) + (-(x - c) - η') := by
            have : η' ≤ δ / 3 := min_le_right _ _
            linarith
          have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
          linarith only [hmul]
        calc Real.exp ((n : ℝ) * (-(x + δ - c) + η'))
            ≤ Real.exp ((n : ℝ) * (-(δ / 3)) + (n : ℝ) * (-(x - c) - η')) := Real.exp_le_exp.mpr h1
          _ = Real.exp ((n : ℝ) * (-(δ / 3))) * Real.exp ((n : ℝ) * (-(x - c) - η')) := Real.exp_add _ _
          _ ≤ (1 / 2) * Real.exp ((n : ℝ) * (-(x - c) - η')) :=
              mul_le_mul_of_nonneg_right hgap (Real.exp_pos _).le
      have hdiff : (1 / 2) * Real.exp ((n : ℝ) * (-(x - c) - η')) ≤
          (μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε))).toReal := by
        linarith only [hto_u, hto_lo, hto_hi, hratio]
      have hfinal : Real.exp ((n : ℝ) * (-(x - c) - η)) ≤
          (μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε))).toReal := by
        have hη'_le : η' ≤ η / 2 := min_le_left _ _
        have h1 : (n : ℝ) * (-(x - c) - η) ≤ (n : ℝ) * (-(η / 2)) + (n : ℝ) * (-(x - c) - η') := by
          have hc : -(x - c) - η ≤ -(η / 2) + (-(x - c) - η') := by linarith
          have hmul := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n)
          linarith only [hmul]
        calc Real.exp ((n : ℝ) * (-(x - c) - η))
            ≤ Real.exp ((n : ℝ) * (-(η / 2)) + (n : ℝ) * (-(x - c) - η')) := Real.exp_le_exp.mpr h1
          _ = Real.exp ((n : ℝ) * (-(η / 2))) * Real.exp ((n : ℝ) * (-(x - c) - η')) := Real.exp_add _ _
          _ ≤ (1 / 2) * Real.exp ((n : ℝ) * (-(x - c) - η')) :=
              mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le
          _ ≤ (μ (minAverage weight n ⁻¹' Ioo (x - ε) (x + ε))).toReal := hdiff
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal hfinal
  exact ⟨unimodalRate g, c, ldp_and_as_of_unimodal hc_pos
    (fun n hn => ae_pos_minAverage hd hdist hn) hg_nn hg_c hg_pos_lt hg_pos_gt
    hg_cont hg_zero hg_inf hg_upper_lt hg_upper_gt hg_lower⟩

end Mo225299

theorem OMA.solution : type_of% @OMA.S_mo_225299.main := by
  intro d hd Ω _ μ _ weight hind hdist
  by_cases hd1 : d = 1
  · subst hd1
    exact Mo225299.main_d1 μ weight hind hdist
  · exact Mo225299.main_dge2 (by omega) μ weight hind hdist
