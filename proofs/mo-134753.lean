import OMAStatements.S_mo_134753

-- Problem: Upper bounds on art gallery problems using independent witnesses
-- Upstream: statements/mo-134753.lean (declaration OMA.S_mo_134753.main)
-- Credit: @csjune (disproof via x-monotone stepped gallery with narrow teeth; approach inspired by desk note of @jaykobdetar)

namespace OMA.Mo134753Disproof

open OMA.S_mo_134753

private noncomputable def M (N : ℕ) : ℝ := 10 * (N : ℝ) + 10
private noncomputable def ax (k : ℕ) : ℝ := 3 * (k : ℝ) + 1
private noncomputable def dx (k : ℕ) : ℝ := 3 * (k : ℝ) + 3
private noncomputable def fl (N k : ℕ) : ℝ := -2 + (k : ℝ) / (N : ℝ)
private noncomputable def sl (N k : ℕ) : ℝ := 4 * (M N) ^ k
private noncomputable def ce (N k : ℕ) : ℝ := 3 * sl N k
private noncomputable def tw (N k : ℕ) : ℝ := 3 / (2 * (N : ℝ) * sl N k)
private noncomputable def te (N k : ℕ) : ℝ := tw N k / (12 * (N : ℝ))
private noncomputable def bx (N k : ℕ) : ℝ := ax k + tw N k

private def pt (x y : ℝ) : ℂ := ⟨x, y⟩

private def rect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ :=
  {z : ℂ | x₀ ≤ z.re ∧ z.re ≤ x₁ ∧ y₀ ≤ z.im ∧ z.im ≤ y₁}

private noncomputable def strip0 (N k : ℕ) : Set ℂ :=
  rect (3 * (k : ℝ)) (ax k) (fl N k) (ce N k)

private noncomputable def strip1 (N k : ℕ) : Set ℂ :=
  rect (ax k) (bx N k) (fl N k - te N k) (ce N k)

private noncomputable def strip2 (N k : ℕ) : Set ℂ :=
  rect (bx N k) (dx k) (fl N (k + 1)) (ce N k)

private noncomputable def R (N : ℕ) : Set ℂ :=
  ⋃ k : Fin N, (strip0 N k.val ∪ strip1 N k.val ∪ strip2 N k.val)

private noncomputable def corner (N k : ℕ) : ℂ :=
  pt (ax k) (fl N k - te N k)

private noncomputable def InSliver (N k : ℕ) (z : ℂ) : Prop :=
  ax k ≤ z.re ∧ z.re ≤ bx N k ∧ fl N k - te N k ≤ z.im ∧ z.im < fl N k ∧
    (-fl N k) * (z.re - ax k) < ax k * (fl N k - z.im)

private noncomputable def vertRaw (N i : ℕ) : ℂ :=
  if i = 0 then pt 0 (fl N 0)
  else if i = 1 then pt 0 (ce N 0)
  else if i < 2 * N then
    if i % 2 = 0 then pt (dx (i / 2 - 1)) (ce N (i / 2 - 1))
    else pt (dx (i / 2 - 1)) (ce N (i / 2))
  else if i = 2 * N then pt (dx (N - 1)) (ce N (N - 1))
  else if i = 2 * N + 1 then pt (dx (N - 1)) (fl N N)
  else
    let q := (i - (2 * N + 2)) / 4
    let r := (i - (2 * N + 2)) % 4
    let k := N - 1 - q
    if r = 0 then pt (bx N k) (fl N (k + 1))
    else if r = 1 then pt (bx N k) (fl N k - te N k)
    else if r = 2 then pt (ax k) (fl N k - te N k)
    else pt (ax k) (fl N k)

private noncomputable def vert (N : ℕ) (i : Fin (6 * N + 2)) : ℂ :=
  vertRaw N i.val

private noncomputable def botPt (N m : ℕ) : ℂ :=
  if m ≤ 4 * N then vertRaw N (2 * N + 1 + m) else pt 0 (fl N 0)

section ParamLemmas

private lemma N_pos_real {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < (N : ℝ) := by
  exact_mod_cast (by omega : 0 < N)

private lemma M_ge {N : ℕ} (hN : 1 ≤ N) : 20 ≤ M N := by
  unfold M
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma sl_ge_four {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 4 ≤ sl N k := by
  unfold sl
  have hM : (1 : ℝ) ≤ M N := by linarith [M_ge hN]
  have hp : (1 : ℝ) ≤ (M N) ^ k := one_le_pow₀ hM
  linarith

private lemma sl_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < sl N k := by
  linarith [sl_ge_four hN k]

private lemma sl_step {N : ℕ} (k : ℕ) : sl N (k + 1) = M N * sl N k := by
  unfold sl; rw [pow_succ]; ring

private lemma sl_mul_le {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i < j) :
    M N * sl N i ≤ sl N j := by
  have hM1 : (1 : ℝ) ≤ M N := by linarith [M_ge hN]
  have hpow : (M N) ^ (i + 1) ≤ (M N) ^ j := pow_le_pow_right₀ hM1 hij
  have h1 : M N * sl N i = sl N (i + 1) := (sl_step i).symm
  rw [h1]
  unfold sl
  linarith

private lemma sl_strictMono {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i < j) :
    sl N i < sl N j := by
  have h1 := sl_mul_le hN hij
  have h2 := sl_pos hN i
  have h3 := M_ge hN
  nlinarith

private lemma ce_ge_twelve {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 12 ≤ ce N k := by
  unfold ce; linarith [sl_ge_four hN k]

private lemma ce_strictMono {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i < j) :
    ce N i < ce N j := by
  unfold ce; linarith [sl_strictMono hN hij]

private lemma ce_mono {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i ≤ j) :
    ce N i ≤ ce N j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (ce_strictMono hN hlt)

private lemma fl_step {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    fl N (k + 1) - fl N k = 1 / (N : ℝ) := by
  unfold fl
  have hNr : (N : ℝ) ≠ 0 := (N_pos_real hN).ne'
  push_cast
  field_simp
  ring

private lemma fl_strictMono {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i < j) :
    fl N i < fl N j := by
  unfold fl
  have hNr := N_pos_real hN
  have hijr : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have : (i : ℝ) / (N : ℝ) < (j : ℝ) / (N : ℝ) := div_lt_div_of_pos_right hijr hNr
  linarith

private lemma fl_mono {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i ≤ j) :
    fl N i ≤ fl N j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (fl_strictMono hN hlt)

private lemma fl_ge_neg_two {N : ℕ} (k : ℕ) : -2 ≤ fl N k := by
  unfold fl
  have : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
  linarith

private lemma fl_le_neg_one {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    fl N k ≤ -1 := by
  unfold fl
  have hNr := N_pos_real hN
  have hkr : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNr).mpr hkr
  linarith

private lemma tw_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < tw N k := by
  unfold tw
  have := N_pos_real hN
  have := sl_pos hN k
  positivity

private lemma tw_mul_sl {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    tw N k * sl N k = 3 / (2 * (N : ℝ)) := by
  unfold tw
  have hNr : (N : ℝ) ≠ 0 := (N_pos_real hN).ne'
  have hsl : sl N k ≠ 0 := (sl_pos hN k).ne'
  field_simp

private lemma tw_lt_half {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : tw N k < 1 / 2 := by
  unfold tw
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsl : (4 : ℝ) ≤ sl N k := sl_ge_four hN k
  have hden : (8 : ℝ) ≤ 2 * (N : ℝ) * sl N k := by nlinarith
  have hpos : (0 : ℝ) < 2 * (N : ℝ) * sl N k := by linarith
  rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma te_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < te N k := by
  unfold te
  have := N_pos_real hN
  have := tw_pos hN k
  positivity

private lemma te_lt_tw_div_12 {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    te N k ≤ tw N k / 12 := by
  unfold te
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have htw := tw_pos hN k
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)]
  nlinarith

private lemma te_lt_one_div_24 {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    te N k < 1 / 24 := by
  linarith [te_lt_tw_div_12 hN k, tw_lt_half hN k]

private lemma bx_gt_ax {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : ax k < bx N k := by
  unfold bx; linarith [tw_pos hN k]

private lemma bx_lt_dx {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : bx N k < dx k := by
  unfold bx ax dx; linarith [tw_lt_half hN k]

private lemma dx_eq_three_succ (k : ℕ) : dx k = 3 * ((k + 1 : ℕ) : ℝ) := by
  unfold dx; push_cast; ring

private lemma dx_lt_ax_succ (k : ℕ) : dx k < ax (k + 1) := by
  unfold dx ax; push_cast; linarith

end ParamLemmas

section SegmentLemmas

private lemma pt_re (x y : ℝ) : (pt x y).re = x := rfl
private lemma pt_im (x y : ℝ) : (pt x y).im = y := rfl

private lemma mem_segment_re_im {p q z : ℂ} (hz : z ∈ segment ℝ p q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      z.re = (1 - t) * p.re + t * q.re ∧ z.im = (1 - t) * p.im + t * q.im := by
  rw [segment_eq_image] at hz
  rcases hz with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact ⟨t, ht0, ht1, by simp, by simp⟩

private lemma mem_segment_of_param {p q : ℂ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    pt ((1 - t) * p.re + t * q.re) ((1 - t) * p.im + t * q.im) ∈ segment ℝ p q := by
  rw [segment_eq_image]
  refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
  apply Complex.ext <;> simp [pt]

private lemma mem_segment_iff_horz {p q z : ℂ} (hy : p.im = q.im) :
    z ∈ segment ℝ p q ↔ z.im = p.im ∧ min p.re q.re ≤ z.re ∧ z.re ≤ max p.re q.re := by
  constructor
  · intro hz
    obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hz
    refine ⟨by rw [him, ← hy]; ring, ?_, ?_⟩
    · rw [hre]
      have h1 : min p.re q.re ≤ p.re := min_le_left _ _
      have h2 : min p.re q.re ≤ q.re := min_le_right _ _
      nlinarith
    · rw [hre]
      have h1 : p.re ≤ max p.re q.re := le_max_left _ _
      have h2 : q.re ≤ max p.re q.re := le_max_right _ _
      nlinarith
  · rintro ⟨him, hlo, hhi⟩
    by_cases hpeq : p.re = q.re
    · have hzr : z.re = p.re := by
        rw [hpeq, min_self] at hlo
        rw [hpeq, max_self] at hhi
        linarith
      have hzp : z = p := Complex.ext hzr him
      rw [hzp]
      exact left_mem_segment ℝ p q
    · let t := (z.re - p.re) / (q.re - p.re)
      have hne : q.re - p.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hpeq)
      have ht0 : 0 ≤ t := by
        dsimp only [t]
        rcases lt_or_gt_of_ne hpeq with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt)] at hlo
          exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left (le_of_lt hgt)] at hhi
          exact div_nonneg_of_nonpos (by linarith) (by linarith)
      have ht1 : t ≤ 1 := by
        dsimp only [t]
        rcases lt_or_gt_of_ne hpeq with hlt | hgt
        · rw [max_eq_right (le_of_lt hlt)] at hhi
          rw [div_le_one (by linarith)]
          linarith
        · rw [min_eq_right (le_of_lt hgt)] at hlo
          rw [div_le_iff_of_neg (by linarith)]
          linarith
      have hz_eq : z = pt ((1 - t) * p.re + t * q.re) ((1 - t) * p.im + t * q.im) := by
        apply Complex.ext
        · simp only [pt_re, t]
          field_simp
          ring
        · simp only [pt_im]
          rw [him, ← hy]
          ring
      rw [hz_eq]
      exact mem_segment_of_param ht0 ht1

private lemma mem_segment_iff_vert {p q z : ℂ} (hx : p.re = q.re) :
    z ∈ segment ℝ p q ↔ z.re = p.re ∧ min p.im q.im ≤ z.im ∧ z.im ≤ max p.im q.im := by
  constructor
  · intro hz
    obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hz
    refine ⟨by rw [hre, ← hx]; ring, ?_, ?_⟩
    · rw [him]
      have h1 : min p.im q.im ≤ p.im := min_le_left _ _
      have h2 : min p.im q.im ≤ q.im := min_le_right _ _
      nlinarith
    · rw [him]
      have h1 : p.im ≤ max p.im q.im := le_max_left _ _
      have h2 : q.im ≤ max p.im q.im := le_max_right _ _
      nlinarith
  · rintro ⟨hre, hlo, hhi⟩
    by_cases hpeq : p.im = q.im
    · have hzi : z.im = p.im := by
        rw [hpeq, min_self] at hlo
        rw [hpeq, max_self] at hhi
        linarith
      have hzp : z = p := Complex.ext hre hzi
      rw [hzp]
      exact left_mem_segment ℝ p q
    · let t := (z.im - p.im) / (q.im - p.im)
      have hne : q.im - p.im ≠ 0 := sub_ne_zero.mpr (Ne.symm hpeq)
      have ht0 : 0 ≤ t := by
        dsimp only [t]
        rcases lt_or_gt_of_ne hpeq with hlt | hgt
        · rw [min_eq_left (le_of_lt hlt)] at hlo
          exact div_nonneg (by linarith) (by linarith)
        · rw [max_eq_left (le_of_lt hgt)] at hhi
          exact div_nonneg_of_nonpos (by linarith) (by linarith)
      have ht1 : t ≤ 1 := by
        dsimp only [t]
        rcases lt_or_gt_of_ne hpeq with hlt | hgt
        · rw [max_eq_right (le_of_lt hlt)] at hhi
          rw [div_le_one (by linarith)]
          linarith
        · rw [min_eq_right (le_of_lt hgt)] at hlo
          rw [div_le_iff_of_neg (by linarith)]
          linarith
      have hz_eq : z = pt ((1 - t) * p.re + t * q.re) ((1 - t) * p.im + t * q.im) := by
        apply Complex.ext
        · simp only [pt_re]
          rw [hre, ← hx]
          ring
        · simp only [pt_im, t]
          field_simp
          ring
      rw [hz_eq]
      exact mem_segment_of_param ht0 ht1

private lemma mem_segment_pt_horz {x₀ x₁ y : ℝ} {z : ℂ} :
    z ∈ segment ℝ (pt x₀ y) (pt x₁ y) ↔ z.im = y ∧ min x₀ x₁ ≤ z.re ∧ z.re ≤ max x₀ x₁ :=
  mem_segment_iff_horz (p := pt x₀ y) (q := pt x₁ y) rfl

private lemma mem_segment_pt_vert {x y₀ y₁ : ℝ} {z : ℂ} :
    z ∈ segment ℝ (pt x y₀) (pt x y₁) ↔ z.re = x ∧ min y₀ y₁ ≤ z.im ∧ z.im ≤ max y₀ y₁ :=
  mem_segment_iff_vert (p := pt x y₀) (q := pt x y₁) rfl

private lemma isClosed_segment' (p q : ℂ) : IsClosed (segment ℝ p q) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

private lemma isClosed_rect (x₀ x₁ y₀ y₁ : ℝ) : IsClosed (rect x₀ x₁ y₀ y₁) := by
  unfold rect
  refine (isClosed_le continuous_const Complex.continuous_re).inter ?_
  refine (isClosed_le Complex.continuous_re continuous_const).inter ?_
  refine (isClosed_le continuous_const Complex.continuous_im).inter ?_
  exact isClosed_le Complex.continuous_im continuous_const

private lemma convex_rect (x₀ x₁ y₀ y₁ : ℝ) : Convex ℝ (rect x₀ x₁ y₀ y₁) := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
    zero_mul, sub_zero, add_zero]
  · calc x₀ = (a + b) * x₀ := by rw [hab, one_mul]
      _ = a * x₀ + b * x₀ := add_mul a b x₀
      _ ≤ a * p.re + b * q.re :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 ha) (mul_le_mul_of_nonneg_left hq1 hb)
  · calc a * p.re + b * q.re ≤ a * x₁ + b * x₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
      _ = (a + b) * x₁ := (add_mul a b x₁).symm
      _ = x₁ := by rw [hab, one_mul]
  · calc y₀ = (a + b) * y₀ := by rw [hab, one_mul]
      _ = a * y₀ + b * y₀ := add_mul a b y₀
      _ ≤ a * p.im + b * q.im :=
          add_le_add (mul_le_mul_of_nonneg_left hp3 ha) (mul_le_mul_of_nonneg_left hq3 hb)
  · calc a * p.im + b * q.im ≤ a * y₁ + b * y₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hp4 ha) (mul_le_mul_of_nonneg_left hq4 hb)
      _ = (a + b) * y₁ := (add_mul a b y₁).symm
      _ = y₁ := by rw [hab, one_mul]

private lemma finRotate_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [finRotate_apply]
  have : NeZero n := ⟨by omega⟩
  rw [Fin.val_add]
  have h1 : (1 : Fin n).val = 1 % n := rfl
  rw [h1]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have heq : i.val + 1 = n := by omega
      rw [heq, Nat.mod_self]

end SegmentLemmas

section PolygonStructure

private lemma vertRaw_zero (N : ℕ) : vertRaw N 0 = pt 0 (fl N 0) := by
  unfold vertRaw; simp

private lemma vertRaw_one (N : ℕ) : vertRaw N 1 = pt 0 (ce N 0) := by
  unfold vertRaw; simp

private lemma vertRaw_top_even {N k : ℕ} (hk : k + 1 < N) :
    vertRaw N (2 * k + 2) = pt (dx k) (ce N k) := by
  unfold vertRaw
  have h2 : 2 * k + 2 ≠ 1 := by omega
  have h3 : 2 * k + 2 < 2 * N := by omega
  have h4 : (2 * k + 2) % 2 = 0 := by omega
  simp [h2, h3, h4]

private lemma vertRaw_top_odd {N k : ℕ} (hk : k + 1 < N) :
    vertRaw N (2 * k + 3) = pt (dx k) (ce N (k + 1)) := by
  unfold vertRaw
  have h2 : 2 * k + 3 ≠ 1 := by omega
  have h3 : 2 * k + 3 < 2 * N := by omega
  have h6 : (2 * k + 3) / 2 = k + 1 := by omega
  simp [h2, h3, h6]

private lemma vertRaw_twoN {N : ℕ} (hN : 1 ≤ N) :
    vertRaw N (2 * N) = pt (dx (N - 1)) (ce N (N - 1)) := by
  unfold vertRaw
  have h1 : 2 * N ≠ 0 := by omega
  have h2 : 2 * N ≠ 1 := by omega
  simp [h1, h2]

private lemma vertRaw_twoN_succ {N : ℕ} (hN : 1 ≤ N) :
    vertRaw N (2 * N + 1) = pt (dx (N - 1)) (fl N N) := by
  unfold vertRaw
  have h0 : N ≠ 0 := by omega
  have h3 : ¬ (2 * N + 1 < 2 * N) := by omega
  simp [h0, h3]

private lemma vertRaw_bot_r0 {N q : ℕ} (_hq : q < N) :
    vertRaw N (2 * N + 2 + 4 * q) = pt (bx N (N - 1 - q)) (fl N (N - 1 - q + 1)) := by
  unfold vertRaw
  have h2 : 2 * N + 2 + 4 * q ≠ 1 := by omega
  have h3 : ¬ (2 * N + 2 + 4 * q < 2 * N) := by omega
  have h4 : 2 * N + 2 + 4 * q ≠ 2 * N := by omega
  have h5 : 2 * N + 2 + 4 * q ≠ 2 * N + 1 := by omega
  simp [h2, h3, h4, h5]

private lemma vertRaw_bot_r1 {N q : ℕ} (hq : q < N) :
    vertRaw N (2 * N + 3 + 4 * q) =
      pt (bx N (N - 1 - q)) (fl N (N - 1 - q) - te N (N - 1 - q)) := by
  unfold vertRaw
  have h2 : 2 * N + 3 + 4 * q ≠ 1 := by omega
  have h3 : ¬ (2 * N + 3 + 4 * q < 2 * N) := by omega
  have h4 : 2 * N + 3 + 4 * q ≠ 2 * N := by omega
  have h5 : 2 * N + 3 + 4 * q ≠ 2 * N + 1 := by omega
  have hq' : (2 * N + 3 + 4 * q - (2 * N + 2)) / 4 = q := by omega
  have hr' : (2 * N + 3 + 4 * q - (2 * N + 2)) % 4 = 1 := by omega
  simp [h2, h3, h4, h5, hq', hr']

private lemma vertRaw_bot_r2 {N q : ℕ} (_hq : q < N) :
    vertRaw N (2 * N + 4 + 4 * q) =
      pt (ax (N - 1 - q)) (fl N (N - 1 - q) - te N (N - 1 - q)) := by
  unfold vertRaw
  have h2 : 2 * N + 4 + 4 * q ≠ 1 := by omega
  have h3 : ¬ (2 * N + 4 + 4 * q < 2 * N) := by omega
  have h4 : 2 * N + 4 + 4 * q ≠ 2 * N := by omega
  have h5 : 2 * N + 4 + 4 * q ≠ 2 * N + 1 := by omega
  have hq' : (2 * N + 4 + 4 * q - (2 * N + 2)) / 4 = q := by omega
  have hr' : (2 * N + 4 + 4 * q - (2 * N + 2)) % 4 = 2 := by omega
  simp [h2, h3, h4, h5, hq', hr']

private lemma vertRaw_bot_r3 {N q : ℕ} (hq : q < N) :
    vertRaw N (2 * N + 5 + 4 * q) = pt (ax (N - 1 - q)) (fl N (N - 1 - q)) := by
  unfold vertRaw
  have h2 : 2 * N + 5 + 4 * q ≠ 1 := by omega
  have h3 : ¬ (2 * N + 5 + 4 * q < 2 * N) := by omega
  have h4 : 2 * N + 5 + 4 * q ≠ 2 * N := by omega
  have h5 : 2 * N + 5 + 4 * q ≠ 2 * N + 1 := by omega
  have hq' : (2 * N + 5 + 4 * q - (2 * N + 2)) / 4 = q := by omega
  have hr' : (2 * N + 5 + 4 * q - (2 * N + 2)) % 4 = 3 := by omega
  simp [h2, h3, h4, h5, hq', hr']

private lemma top_vert_coords {N i : ℕ} (hN : 1 ≤ N) (h1 : 1 ≤ i) (h2 : i ≤ 2 * N) :
    (i = 1 ∧ vertRaw N i = pt 0 (ce N 0)) ∨
    (∃ k, k < N ∧ i = 2 * k + 2 ∧ vertRaw N i = pt (dx k) (ce N k)) ∨
    (∃ k, k + 1 < N ∧ i = 2 * k + 3 ∧ vertRaw N i = pt (dx k) (ce N (k + 1))) := by
  by_cases hi1 : i = 1
  · left; exact ⟨hi1, hi1 ▸ vertRaw_one N⟩
  · by_cases hi2N : i = 2 * N
    · right; left
      refine ⟨N - 1, by omega, by omega, ?_⟩
      rw [hi2N, vertRaw_twoN hN]
    · by_cases hev : i % 2 = 0
      · right; left
        refine ⟨i / 2 - 1, by omega, by omega, ?_⟩
        have heq : i = 2 * (i / 2 - 1) + 2 := by omega
        have hv := vertRaw_top_even (N := N) (k := i / 2 - 1) (by omega)
        rw [← heq] at hv; exact hv
      · right; right
        refine ⟨i / 2 - 1, by omega, by omega, ?_⟩
        have heq : i = 2 * (i / 2 - 1) + 3 := by omega
        have hv := vertRaw_top_odd (N := N) (k := i / 2 - 1) (by omega)
        rw [← heq] at hv; exact hv

private lemma top_step_spec {N i : ℕ} (hN : 1 ≤ N) (h1 : 1 ≤ i) (h2 : i < 2 * N) :
    ((vertRaw N (i + 1)).im = (vertRaw N i).im ∧ (vertRaw N i).re < (vertRaw N (i + 1)).re) ∨
    ((vertRaw N (i + 1)).re = (vertRaw N i).re ∧ (vertRaw N i).im < (vertRaw N (i + 1)).im) := by
  by_cases hi1 : i = 1
  · subst hi1
    left
    rw [vertRaw_one N]
    by_cases hN1 : N = 1
    · subst hN1
      rw [show (1 + 1 : ℕ) = 2 * 1 by omega, vertRaw_twoN (by omega)]
      simp [pt, dx]
    · rw [show (1 + 1 : ℕ) = 2 * 0 + 2 by omega, vertRaw_top_even (by omega)]
      simp [pt, dx]
  · by_cases hev : i % 2 = 0
    · right
      let k := i / 2 - 1
      have hk : k + 1 < N := by omega
      have hi_eq : i = 2 * k + 2 := by omega
      rw [hi_eq, show 2 * k + 2 + 1 = 2 * k + 3 by omega, vertRaw_top_even hk, vertRaw_top_odd hk]
      exact ⟨rfl, ce_strictMono hN (by omega)⟩
    · left
      let k := i / 2 - 1
      have hk : k + 1 < N := by omega
      have hi_eq : i = 2 * k + 3 := by omega
      rw [hi_eq, vertRaw_top_odd hk]
      by_cases hlast : k + 2 = N
      · have hi1_eq : 2 * k + 3 + 1 = 2 * N := by omega
        rw [hi1_eq, vertRaw_twoN hN, show N - 1 = k + 1 by omega]
        refine ⟨rfl, ?_⟩
        simp only [pt_re, dx]
        push_cast; linarith
      · have hi1_eq : 2 * k + 3 + 1 = 2 * (k + 1) + 2 := by omega
        rw [hi1_eq, vertRaw_top_even (by omega)]
        refine ⟨rfl, ?_⟩
        simp only [pt_re, dx]
        push_cast; linarith

private lemma top_im_pos {N i : ℕ} (hN : 1 ≤ N) (h1 : 1 ≤ i) (h2 : i ≤ 2 * N) :
    0 < (vertRaw N i).im := by
  rcases top_vert_coords hN h1 h2 with ⟨_, h⟩ | ⟨k, _, _, h⟩ | ⟨k, _, _, h⟩
  · rw [h, pt_im]; linarith [ce_ge_twelve hN 0]
  · rw [h, pt_im]; linarith [ce_ge_twelve hN k]
  · rw [h, pt_im]; linarith [ce_ge_twelve hN (k + 1)]

private lemma top_re_bounds {N i : ℕ} (hN : 1 ≤ N) (h1 : 1 ≤ i) (h2 : i ≤ 2 * N) :
    0 ≤ (vertRaw N i).re ∧ (vertRaw N i).re ≤ dx (N - 1) ∧
      ((vertRaw N i).re = 0 ↔ i = 1) ∧
      ((vertRaw N i).re = dx (N - 1) ↔ i = 2 * N) := by
  rcases top_vert_coords hN h1 h2 with ⟨hi, h⟩ | ⟨k, hk, hi, h⟩ | ⟨k, hk, hi, h⟩
  · rw [h, pt_re, hi]
    refine ⟨le_rfl, ?_, by simp, ?_⟩
    · unfold dx; positivity
    · constructor
      · intro h0; exfalso; unfold dx at h0
        have : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by positivity
        linarith
      · intro h12; omega
  · rw [h, pt_re]
    have hdx_le : dx k ≤ dx (N - 1) := by
      unfold dx; have : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ N - 1)
      linarith
    refine ⟨by unfold dx; positivity, hdx_le, ?_, ?_⟩
    · constructor
      · intro h0; exfalso; unfold dx at h0
        have : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      · intro h1eq; omega
    · constructor
      · intro heq
        unfold dx at heq
        have hkN : (k : ℝ) = ((N - 1 : ℕ) : ℝ) := by linarith
        have hkN' : k = N - 1 := by exact_mod_cast hkN
        omega
      · intro heq
        have hkN : k = N - 1 := by omega
        rw [hkN]
  · rw [h, pt_re]
    have hdx_lt : dx k < dx (N - 1) := by
      unfold dx; have : (k : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k < N - 1)
      linarith
    refine ⟨by unfold dx; positivity, le_of_lt hdx_lt, ?_, ?_⟩
    · constructor
      · intro h0; exfalso; unfold dx at h0
        have : (0 : ℝ) ≤ (k : ℝ) := by positivity
        linarith
      · intro h1eq; omega
    · constructor
      · intro heq; linarith
      · intro heq; omega

private lemma top_phi_step {N i : ℕ} (hN : 1 ≤ N) (h1 : 1 ≤ i) (h2 : i < 2 * N) :
    (vertRaw N i).re + (vertRaw N i).im < (vertRaw N (i + 1)).re + (vertRaw N (i + 1)).im := by
  rcases top_step_spec hN h1 h2 with ⟨hy, hx⟩ | ⟨hx, hy⟩ <;> linarith

private lemma top_phi_strictMono {N i j : ℕ} (hN : 1 ≤ N) (h1 : 1 ≤ i) (hij : i < j)
    (h2 : j ≤ 2 * N) :
    (vertRaw N i).re + (vertRaw N i).im < (vertRaw N j).re + (vertRaw N j).im := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases him : i = m
    · subst him; exact top_phi_step hN h1 (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (top_phi_step hN (by omega) (by omega))

private lemma botPt_step_spec {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ 4 * N) :
    (m % 2 = 0 →
      (botPt N (m + 1)).im = (botPt N m).im ∧ (botPt N (m + 1)).re < (botPt N m).re) ∧
    (m % 2 = 1 →
      (botPt N (m + 1)).re = (botPt N m).re ∧ (botPt N (m + 1)).im ≠ (botPt N m).im) := by
  unfold botPt
  constructor
  · intro hev
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_le, ↓reduceIte, show 0 + 1 ≤ 4 * N by omega, Nat.add_zero]
      rw [vertRaw_twoN_succ hN, show 2 * N + 1 + 1 = 2 * N + 2 + 4 * 0 by omega,
        vertRaw_bot_r0 (by omega), show N - 1 - 0 + 1 = N by omega]
      exact ⟨rfl, bx_lt_dx hN (N - 1)⟩
    · by_cases hmLast : m = 4 * N
      · subst hmLast
        simp only [le_refl, ↓reduceIte, show ¬ (4 * N + 1 ≤ 4 * N) by omega]
        rw [show 2 * N + 1 + 4 * N = 2 * N + 5 + 4 * (N - 1) by omega,
          vertRaw_bot_r3 (by omega), show N - 1 - (N - 1) = 0 by omega]
        refine ⟨rfl, ?_⟩
        simp only [pt_re, ax]; norm_num
      · simp only [hm, ↓reduceIte, show m + 1 ≤ 4 * N by omega]
        by_cases hmod4 : m % 4 = 2
        · let q := m / 4
          have hq : q < N := by omega
          have hm1 : 2 * N + 1 + m = 2 * N + 3 + 4 * q := by omega
          have hm2 : 2 * N + 1 + (m + 1) = 2 * N + 4 + 4 * q := by omega
          rw [hm1, hm2, vertRaw_bot_r1 hq, vertRaw_bot_r2 hq]
          exact ⟨rfl, bx_gt_ax hN (N - 1 - q)⟩
        · let q := m / 4 - 1
          have hq : q + 1 < N := by omega
          have hm1 : 2 * N + 1 + m = 2 * N + 5 + 4 * q := by omega
          have hm2 : 2 * N + 1 + (m + 1) = 2 * N + 2 + 4 * (q + 1) := by omega
          rw [hm1, hm2, vertRaw_bot_r3 (by omega), vertRaw_bot_r0 hq]
          have hk : N - 1 - (q + 1) + 1 = N - 1 - q := by omega
          rw [hk]
          refine ⟨rfl, ?_⟩
          simp only [pt_re]
          have h1 := bx_lt_dx hN (N - 1 - (q + 1))
          have h2 := dx_lt_ax_succ (N - 1 - (q + 1))
          rw [hk] at h2
          linarith
  · intro hodd
    have hm_lt : m + 1 ≤ 4 * N := by omega
    simp only [hm, hm_lt, ↓reduceIte]
    by_cases hmod4 : m % 4 = 1
    · let q := m / 4
      have hq : q < N := by omega
      have hm1 : 2 * N + 1 + m = 2 * N + 2 + 4 * q := by omega
      have hm2 : 2 * N + 1 + (m + 1) = 2 * N + 3 + 4 * q := by omega
      rw [hm1, hm2, vertRaw_bot_r0 hq, vertRaw_bot_r1 hq]
      refine ⟨rfl, ?_⟩
      simp only [pt_im]
      have hfl := fl_strictMono hN (show N - 1 - q < N - 1 - q + 1 by omega)
      have hte := te_pos hN (N - 1 - q)
      linarith
    · let q := m / 4
      have hq : q < N := by omega
      have hm1 : 2 * N + 1 + m = 2 * N + 4 + 4 * q := by omega
      have hm2 : 2 * N + 1 + (m + 1) = 2 * N + 5 + 4 * q := by omega
      rw [hm1, hm2, vertRaw_bot_r2 hq, vertRaw_bot_r3 hq]
      refine ⟨rfl, ?_⟩
      simp only [pt_im]
      have hte := te_pos hN (N - 1 - q)
      linarith

private lemma botPt_im_neg {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ 4 * N + 1) :
    (botPt N m).im < 0 := by
  unfold botPt
  by_cases hmle : m ≤ 4 * N
  · simp only [hmle, ↓reduceIte]
    by_cases hm0 : m = 0
    · subst hm0; rw [Nat.add_zero, vertRaw_twoN_succ hN, pt_im]
      linarith [fl_le_neg_one hN (le_refl N)]
    · let q := (m - 1) / 4
      have hq : q < N := by omega
      have hr : (m - 1) % 4 = 0 ∨ (m - 1) % 4 = 1 ∨ (m - 1) % 4 = 2 ∨ (m - 1) % 4 = 3 := by omega
      rcases hr with hr0 | hr1 | hr2 | hr3
      · rw [show 2 * N + 1 + m = 2 * N + 2 + 4 * q by omega, vertRaw_bot_r0 hq, pt_im]
        linarith [fl_le_neg_one hN (show N - 1 - q + 1 ≤ N by omega)]
      · rw [show 2 * N + 1 + m = 2 * N + 3 + 4 * q by omega, vertRaw_bot_r1 hq, pt_im]
        linarith [fl_le_neg_one hN (show N - 1 - q ≤ N by omega), te_pos hN (N - 1 - q)]
      · rw [show 2 * N + 1 + m = 2 * N + 4 + 4 * q by omega, vertRaw_bot_r2 hq, pt_im]
        linarith [fl_le_neg_one hN (show N - 1 - q ≤ N by omega), te_pos hN (N - 1 - q)]
      · rw [show 2 * N + 1 + m = 2 * N + 5 + 4 * q by omega, vertRaw_bot_r3 hq, pt_im]
        linarith [fl_le_neg_one hN (show N - 1 - q ≤ N by omega)]
  · simp only [hmle, ↓reduceIte, pt_im]
    linarith [fl_le_neg_one hN (Nat.zero_le N)]

private lemma botPt_re_antitone {N m₁ m₂ : ℕ} (hN : 1 ≤ N) (h12 : m₁ ≤ m₂)
    (h2 : m₂ ≤ 4 * N + 1) :
    (botPt N m₂).re ≤ (botPt N m₁).re := by
  induction m₂ with
  | zero =>
    have hm0 : m₁ = 0 := by omega
    rw [hm0]
  | succ m ih =>
    by_cases hm : m₁ = m + 1
    · subst hm; exact le_rfl
    · have hprev := ih (by omega) (by omega)
      have hst := botPt_step_spec hN (show m ≤ 4 * N by omega)
      by_cases hev : m % 2 = 0
      · linarith [(hst.1 hev).2]
      · linarith [(hst.2 (by omega)).1]

private lemma botPt_re_step2 {N m : ℕ} (hN : 1 ≤ N) (hm : m + 2 ≤ 4 * N + 1) :
    (botPt N (m + 2)).re < (botPt N m).re := by
  have h1 := botPt_step_spec hN (show m ≤ 4 * N by omega)
  have h2 := botPt_step_spec hN (show m + 1 ≤ 4 * N by omega)
  by_cases hev : m % 2 = 0
  · linarith [(h1.1 hev).2, (h2.2 (by omega)).1]
  · linarith [(h1.2 (by omega)).1, (h2.1 (by omega)).2]

private lemma botPt_re_strict_of_add2 {N m₁ m₂ : ℕ} (hN : 1 ≤ N) (h12 : m₁ + 2 ≤ m₂)
    (h2 : m₂ ≤ 4 * N + 1) :
    (botPt N m₂).re < (botPt N m₁).re := by
  exact lt_of_le_of_lt (botPt_re_antitone hN h12 h2) (botPt_re_step2 hN (by omega))

private lemma botPt_zero {N : ℕ} (hN : 1 ≤ N) :
    botPt N 0 = pt (dx (N - 1)) (fl N N) := by
  unfold botPt; simp [vertRaw_twoN_succ hN]

private lemma botPt_last {N : ℕ} :
    botPt N (4 * N + 1) = pt 0 (fl N 0) := by
  unfold botPt; simp

private lemma edge_eq_botPt {N : ℕ} (hN : 1 ≤ N) (i : Fin (6 * N + 2))
    (hi : 2 * N + 1 ≤ i.val) :
    edge (vert N) i = segment ℝ (botPt N (i.val - (2 * N + 1)))
      (botPt N (i.val - (2 * N + 1) + 1)) := by
  unfold edge vert
  have hrot := finRotate_val (by omega : 0 < 6 * N + 2) i
  have hm : i.val - (2 * N + 1) ≤ 4 * N := by omega
  have hleft : vertRaw N i.val = botPt N (i.val - (2 * N + 1)) := by
    unfold botPt
    simp only [hm, ↓reduceIte]
    congr 1; omega
  have hright : vertRaw N (finRotate (6 * N + 2) i).val =
      botPt N (i.val - (2 * N + 1) + 1) := by
    rw [hrot]
    split_ifs with hlt
    · unfold botPt
      have hm1 : i.val - (2 * N + 1) + 1 ≤ 4 * N := by omega
      simp only [hm1, ↓reduceIte]
      congr 1; omega
    · rw [vertRaw_zero]
      unfold botPt
      have hnot : ¬ (i.val - (2 * N + 1) + 1 ≤ 4 * N) := by omega
      simp [hnot]
  rw [hleft, hright]

private lemma edge_eq_top {N : ℕ} (hN : 1 ≤ N) (i : Fin (6 * N + 2))
    (hi : i.val < 2 * N + 1) :
    edge (vert N) i = segment ℝ (vertRaw N i.val) (vertRaw N (i.val + 1)) := by
  unfold edge vert
  rw [finRotate_val (by omega : 0 < 6 * N + 2) i]
  have hlt : i.val + 1 < 6 * N + 2 := by omega
  simp [hlt]

private lemma isOrthogonal_vert (N : ℕ) (hN : 1 ≤ N) : IsOrthogonal (vert N) := by
  intro i
  unfold vert
  have hrot := finRotate_val (by omega : 0 < 6 * N + 2) i
  by_cases hi0 : i.val = 0
  · rw [hrot, hi0]; simp [vertRaw_zero, vertRaw_one, pt]
  · by_cases hitop : i.val < 2 * N
    · rw [hrot]
      have hlt : i.val + 1 < 6 * N + 2 := by omega
      simp only [hlt, ↓reduceIte]
      rcases top_step_spec hN (by omega) hitop with ⟨hy, _⟩ | ⟨hx, _⟩
      · exact Or.inr hy
      · exact Or.inl hx
    · by_cases hi2N : i.val = 2 * N
      · rw [hrot, hi2N]
        have hlt : 2 * N + 1 < 6 * N + 2 := by omega
        simp only [hlt, ↓reduceIte, vertRaw_twoN hN, vertRaw_twoN_succ hN, pt_re]
        exact Or.inl trivial
      · have hbot : 2 * N + 1 ≤ i.val := by omega
        let m := i.val - (2 * N + 1)
        have hm : m ≤ 4 * N := by omega
        have hleft : vertRaw N i.val = botPt N m := by
          unfold botPt; simp only [hm, ↓reduceIte]; congr 1; omega
        have hright : vertRaw N (finRotate (6 * N + 2) i).val = botPt N (m + 1) := by
          rw [hrot]
          split_ifs with hlt
          · unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]; congr 1; omega
          · rw [vertRaw_zero]; unfold botPt; simp [show ¬ (m + 1 ≤ 4 * N) by omega]
        rw [hleft, hright]
        have hst := botPt_step_spec hN hm
        by_cases hev : m % 2 = 0
        · exact Or.inr (hst.1 hev).1
        · exact Or.inl (hst.2 (by omega)).1

private lemma vert_injective (N : ℕ) (hN : 1 ≤ N) : Function.Injective (vert N) := by
  intro i j hij
  apply Fin.ext
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  change vertRaw N i.val = vertRaw N j.val at hij
  by_cases hi0 : i.val = 0
  · rw [hi0, vertRaw_zero] at hij
    by_cases hjtop : j.val ≤ 2 * N
    · have := top_im_pos hN (by omega) hjtop
      have hfl := fl_le_neg_one hN (Nat.zero_le N)
      rw [← hij, pt_im] at this; linarith
    · let m := j.val - (2 * N + 1)
      have hm : m ≤ 4 * N := by omega
      have hjb : vertRaw N j.val = botPt N m := by
        unfold botPt; simp only [hm, ↓reduceIte]; congr 1; omega
      rw [hjb] at hij
      have hre : (botPt N m).re = 0 := by rw [← hij, pt_re]
      have hgt : 0 < (botPt N m).re := by
        by_cases hmLast : m = 4 * N
        · rw [hmLast]
          have hst := (botPt_step_spec hN (le_refl (4 * N))).1 (by omega)
          have h0 : (botPt N (4 * N + 1)).re = 0 := by rw [botPt_last, pt_re]
          linarith [hst.2]
        · have hst := botPt_re_strict_of_add2 hN (show m + 2 ≤ 4 * N + 1 by omega) (le_refl _)
          rw [botPt_last, pt_re] at hst; exact hst
      linarith
  · by_cases hjtop : j.val ≤ 2 * N
    · have hphi := top_phi_strictMono hN (by omega) hlt hjtop
      rw [hij] at hphi; linarith
    · by_cases hitop : i.val ≤ 2 * N
      · have h1 := top_im_pos hN (by omega) hitop
        let m := j.val - (2 * N + 1)
        have hjb : vertRaw N j.val = botPt N m := by
          unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]; congr 1; omega
        have h2 := botPt_im_neg hN (show m ≤ 4 * N + 1 by omega)
        rw [← hjb, ← hij] at h2; linarith
      · let m₁ := i.val - (2 * N + 1)
        let m₂ := j.val - (2 * N + 1)
        have hib : vertRaw N i.val = botPt N m₁ := by
          unfold botPt; simp only [show m₁ ≤ 4 * N by omega, ↓reduceIte]; congr 1; omega
        have hjb : vertRaw N j.val = botPt N m₂ := by
          unfold botPt; simp only [show m₂ ≤ 4 * N by omega, ↓reduceIte]; congr 1; omega
        rw [hib, hjb] at hij
        by_cases hstep : m₂ = m₁ + 1
        · rw [hstep] at hij
          have hst := botPt_step_spec hN (show m₁ ≤ 4 * N by omega)
          by_cases hev : m₁ % 2 = 0
          · have := (hst.1 hev).2; rw [hij] at this; linarith
          · exact (hst.2 (by omega)).2 (by rw [hij])
        · have := botPt_re_strict_of_add2 hN (show m₁ + 2 ≤ m₂ by omega) (by omega)
          rw [hij] at this; linarith

private lemma edge_top_im_pos {N : ℕ} (hN : 1 ≤ N) {i : Fin (6 * N + 2)}
    (h1 : 1 ≤ i.val) (h2 : i.val < 2 * N) {z : ℂ} (hz : z ∈ edge (vert N) i) :
    0 < z.im := by
  rw [edge_eq_top hN i (by omega)] at hz
  obtain ⟨t, ht0, ht1, _, him⟩ := mem_segment_re_im hz
  have ha := top_im_pos hN h1 (by omega)
  have hb := top_im_pos hN (i := i.val + 1) (by omega) (by omega)
  by_cases ht : t = 0
  · rw [him, ht]; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1' : 0 ≤ (1 - t) * (vertRaw N i.val).im := mul_nonneg (by linarith) (le_of_lt ha)
    have h2' : 0 < t * (vertRaw N (i.val + 1)).im := mul_pos htpos hb
    linarith

private lemma edge_bot_im_neg {N : ℕ} (hN : 1 ≤ N) {i : Fin (6 * N + 2)}
    (h1 : 2 * N + 1 ≤ i.val) {z : ℂ} (hz : z ∈ edge (vert N) i) :
    z.im < 0 := by
  rw [edge_eq_botPt hN i h1] at hz
  obtain ⟨t, ht0, ht1, _, him⟩ := mem_segment_re_im hz
  have ha := botPt_im_neg hN (show i.val - (2 * N + 1) ≤ 4 * N + 1 by omega)
  have hb := botPt_im_neg hN (show i.val - (2 * N + 1) + 1 ≤ 4 * N + 1 by omega)
  by_cases ht : t = 0
  · rw [him, ht]; linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    have h1' : (1 - t) * (botPt N (i.val - (2 * N + 1))).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt ha)
    have h2' : t * (botPt N (i.val - (2 * N + 1) + 1)).im < 0 :=
      mul_neg_of_pos_of_neg htpos hb
    linarith

private lemma isSimplePolygon_vert (N : ℕ) (hN : 1 ≤ N) : IsSimplePolygon (vert N) := by
  refine ⟨by omega, vert_injective N hN, fun i j hij z hz => ?_⟩
  rcases hz with ⟨hzi, hzj⟩
  wlog hlt : i.val < j.val generalizing i j
  · have := this j i (Ne.symm hij) hzj hzi (by omega)
    exact ⟨this.2, this.1⟩
  -- Helper: show z = vert N k implies z in endpoints when k is endpoint of both
  by_cases hi0 : i.val = 0
  · -- Zone L: edge 0 is vertical at x = 0 from (0, F_0) to (0, C_0)
    have hzi' := hzi
    rw [edge_eq_top hN i (by omega), hi0, vertRaw_zero, vertRaw_one, mem_segment_pt_vert] at hzi'
    have hzre : z.re = 0 := hzi'.1
    by_cases hjtop : j.val < 2 * N
    · rw [edge_eq_top hN j (by omega)] at hzj
      obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hzj
      have hb1 := top_re_bounds hN (by omega) (by omega : j.val ≤ 2 * N)
      have hb2 := top_re_bounds hN (by omega) (by omega : j.val + 1 ≤ 2 * N)
      have hpos2 : 0 < (vertRaw N (j.val + 1)).re :=
        lt_of_le_of_ne hb2.1 (Ne.symm (mt hb2.2.2.1.mp (by omega)))
      have ht_zero : t = 0 := by nlinarith only [ht0, ht1, hre, hzre, hb1.1, hpos2]
      have hre1 : (vertRaw N j.val).re = 0 := by rw [ht_zero] at hre; linarith
      have hj1 : j.val = 1 := hb1.2.2.1.mp hre1
      have hzeq : z = vert N j := by
        apply Complex.ext
        · change z.re = (vertRaw N j.val).re; linarith
        · change z.im = (vertRaw N j.val).im; rw [him, ht_zero]; ring
      have hrot_i : finRotate (6 * N + 2) i = j := by
        apply Fin.ext; rw [finRotate_val (by omega)]; simp [hi0, hj1]
      exact ⟨Or.inr (hrot_i ▸ hzeq), Or.inl hzeq⟩
    · by_cases hj2N : j.val = 2 * N
      · rw [edge_eq_top hN j (by omega), hj2N, vertRaw_twoN hN, vertRaw_twoN_succ hN,
          mem_segment_pt_vert] at hzj
        have hdx : (0 : ℝ) < dx (N - 1) := by unfold dx; positivity
        linarith [hzj.1]
      · -- Zone L vs Zone B
        have hjbot : 2 * N + 1 ≤ j.val := by omega
        let m := j.val - (2 * N + 1)
        rw [edge_eq_botPt hN j hjbot] at hzj
        change z ∈ segment ℝ (botPt N m) (botPt N (m + 1)) at hzj
        obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hzj
        by_cases hlast : m = 4 * N
        · have hjlast : j.val = 6 * N + 1 := by omega
          have hrot_j : finRotate (6 * N + 2) j = i := by
            apply Fin.ext; rw [finRotate_val (by omega), hjlast, hi0]; simp
          have hst := (botPt_step_spec hN (le_refl (4 * N))).1 (by omega)
          have h0 : (botPt N (4 * N + 1)).re = 0 := by rw [botPt_last, pt_re]
          have hpos1 : 0 < (botPt N (4 * N)).re := by linarith [hst.2]
          rw [hlast] at hre him
          have ht_one : t = 1 := by nlinarith only [ht0, ht1, hre, hzre, h0, hpos1]
          have hzeq : z = vert N i := by
            apply Complex.ext
            · change z.re = (vertRaw N i.val).re; rw [hi0, vertRaw_zero, pt_re]; exact hzre
            · change z.im = (vertRaw N i.val).im
              rw [hi0, vertRaw_zero, pt_im, him, ht_one, botPt_last, pt_im]; ring
          exact ⟨Or.inl hzeq, Or.inr (hrot_j ▸ hzeq)⟩
        · have hlt2 : 0 < (botPt N (m + 1)).re := by
            by_cases hm2 : m + 1 = 4 * N
            · rw [hm2]
              have hst := (botPt_step_spec hN (le_refl (4 * N))).1 (by omega)
              have h0 : (botPt N (4 * N + 1)).re = 0 := by rw [botPt_last, pt_re]
              linarith [hst.2]
            · have h := botPt_re_strict_of_add2 hN (show m + 1 + 2 ≤ 4 * N + 1 by omega) (le_refl _)
              rw [botPt_last, pt_re] at h; exact h
          have hge1 : (botPt N (m + 1)).re ≤ (botPt N m).re :=
            botPt_re_antitone hN (Nat.le_succ m) (by omega)
          nlinarith only [ht0, ht1, hre, hzre, hlt2, hge1]
  · by_cases hitop : i.val < 2 * N
    · -- Zone T
      by_cases hjtop : j.val < 2 * N
      · -- Zone T vs Zone T via strict monotonicity of x + y
        rw [edge_eq_top hN i (by omega)] at hzi
        rw [edge_eq_top hN j (by omega)] at hzj
        obtain ⟨ti, hti0, hti1, hrei, himi⟩ := mem_segment_re_im hzi
        obtain ⟨tj, htj0, htj1, hrej, himj⟩ := mem_segment_re_im hzj
        have hphii := top_phi_step hN (by omega) hitop
        have hphij := top_phi_step hN (by omega) hjtop
        have hle1 : z.re + z.im ≤ (vertRaw N (i.val + 1)).re + (vertRaw N (i.val + 1)).im := by
          nlinarith only [hti0, hti1, hrei, himi, hphii]
        have hle2 : (vertRaw N j.val).re + (vertRaw N j.val).im ≤ z.re + z.im := by
          nlinarith only [htj0, htj1, hrej, himj, hphij]
        by_cases hadj : j.val = i.val + 1
        · have hti_one : ti = 1 := by rw [hadj] at hle2; nlinarith only [hti0, hti1, hrei, himi, hphii, hle2]
          have hzeq : z = vert N j := by
            apply Complex.ext
            · change z.re = (vertRaw N j.val).re; rw [hrei, hti_one, hadj]; ring
            · change z.im = (vertRaw N j.val).im; rw [himi, hti_one, hadj]; ring
          have hrot_i : finRotate (6 * N + 2) i = j := by
            apply Fin.ext; rw [finRotate_val (by omega)]; simp [show i.val + 1 < 6 * N + 2 by omega, hadj]
          exact ⟨Or.inr (hrot_i ▸ hzeq), Or.inl hzeq⟩
        · have hstrict := top_phi_strictMono hN (by omega) (show i.val + 1 < j.val by omega) (by omega)
          linarith
      · by_cases hj2N : j.val = 2 * N
        · -- Zone T vs Zone R (x = dx (N - 1))
          rw [edge_eq_top hN j (by omega), hj2N, vertRaw_twoN hN, vertRaw_twoN_succ hN,
            mem_segment_pt_vert] at hzj
          have hzre : z.re = dx (N - 1) := hzj.1
          rw [edge_eq_top hN i (by omega)] at hzi
          obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hzi
          have hb1 := top_re_bounds hN (by omega) (by omega : i.val ≤ 2 * N)
          have hb2 := top_re_bounds hN (by omega) (by omega : i.val + 1 ≤ 2 * N)
          have hlt1 : (vertRaw N i.val).re < dx (N - 1) :=
            lt_of_le_of_ne hb1.2.1 (mt hb1.2.2.2.mp (by omega))
          have ht_one : t = 1 := by nlinarith only [ht0, ht1, hre, hzre, hlt1, hb2.2.1]
          have hre2 : (vertRaw N (i.val + 1)).re = dx (N - 1) := by rw [ht_one] at hre; linarith
          have hi_last : i.val + 1 = 2 * N := hb2.2.2.2.mp hre2
          have hzeq : z = vert N j := by
            apply Complex.ext
            · change z.re = (vertRaw N j.val).re; rw [hj2N, vertRaw_twoN hN, pt_re]; exact hzre
            · change z.im = (vertRaw N j.val).im; rw [him, ht_one, hi_last, hj2N]; ring
          have hrot_i : finRotate (6 * N + 2) i = j := by
            apply Fin.ext; rw [finRotate_val (by omega)]
            simp [hi_last, hj2N, show 2 * N < 6 * N + 2 by omega]
          exact ⟨Or.inr (hrot_i ▸ hzeq), Or.inl hzeq⟩
        · -- Zone T (y > 0) vs Zone B (y < 0)
          have hpos := edge_top_im_pos hN (by omega) hitop hzi
          have hneg := edge_bot_im_neg hN (by omega) hzj
          linarith
    · by_cases hi2N : i.val = 2 * N
      · -- Zone R vs Zone B
        rw [edge_eq_top hN i (by omega), hi2N, vertRaw_twoN hN, vertRaw_twoN_succ hN,
          mem_segment_pt_vert] at hzi
        have hzre : z.re = dx (N - 1) := hzi.1
        have hjbot : 2 * N + 1 ≤ j.val := by omega
        let m := j.val - (2 * N + 1)
        rw [edge_eq_botPt hN j hjbot] at hzj
        change z ∈ segment ℝ (botPt N m) (botPt N (m + 1)) at hzj
        obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hzj
        by_cases hm0 : m = 0
        · have hj1 : j.val = 2 * N + 1 := by omega
          have hst := (botPt_step_spec hN (Nat.zero_le (4 * N))).1 rfl
          have h0 : (botPt N 0).re = dx (N - 1) := by rw [botPt_zero hN, pt_re]
          rw [hm0] at hre him
          have ht_zero : t = 0 := by nlinarith only [ht0, ht1, hre, hzre, h0, hst.2]
          have hzeq : z = vert N j := by
            apply Complex.ext
            · change z.re = (vertRaw N j.val).re; rw [hj1, vertRaw_twoN_succ hN, pt_re]; exact hzre
            · change z.im = (vertRaw N j.val).im
              rw [hj1, vertRaw_twoN_succ hN, pt_im, him, ht_zero, botPt_zero hN, pt_im]; ring
          have hrot_i : finRotate (6 * N + 2) i = j := by
            apply Fin.ext; rw [finRotate_val (by omega), hi2N, hj1]
            simp [show 2 * N + 1 < 6 * N + 2 by omega]
          exact ⟨Or.inr (hrot_i ▸ hzeq), Or.inl hzeq⟩
        · have hlt1 : (botPt N m).re < dx (N - 1) := by
            have hst := (botPt_step_spec hN (Nat.zero_le (4 * N))).1 rfl
            have h0 : (botPt N 0).re = dx (N - 1) := by rw [botPt_zero hN, pt_re]
            have hle := botPt_re_antitone hN (show 1 ≤ m by omega) (by omega)
            linarith [hst.2]
          have hle2 : (botPt N (m + 1)).re ≤ (botPt N m).re :=
            botPt_re_antitone hN (Nat.le_succ m) (by omega)
          nlinarith only [ht0, ht1, hre, hzre, hlt1, hle2]
      · -- Zone B vs Zone B
        have hibot : 2 * N + 1 ≤ i.val := by omega
        have hjbot : 2 * N + 1 ≤ j.val := by omega
        let m₁ := i.val - (2 * N + 1)
        let m₂ := j.val - (2 * N + 1)
        have hm12 : m₁ < m₂ := by omega
        rw [edge_eq_botPt hN i hibot] at hzi
        rw [edge_eq_botPt hN j hjbot] at hzj
        change z ∈ segment ℝ (botPt N m₁) (botPt N (m₁ + 1)) at hzi
        change z ∈ segment ℝ (botPt N m₂) (botPt N (m₂ + 1)) at hzj
        have hst1 := botPt_step_spec hN (show m₁ ≤ 4 * N by omega)
        have hst2 := botPt_step_spec hN (show m₂ ≤ 4 * N by omega)
        have hanti1 : (botPt N (m₁ + 1)).re ≤ z.re := by
          obtain ⟨t, ht0, ht1, hre, _⟩ := mem_segment_re_im hzi
          have hle := botPt_re_antitone hN (Nat.le_succ m₁) (by omega)
          nlinarith only [ht0, ht1, hre, hle]
        have hanti2 : z.re ≤ (botPt N m₂).re := by
          obtain ⟨t, ht0, ht1, hre, _⟩ := mem_segment_re_im hzj
          have hle := botPt_re_antitone hN (Nat.le_succ m₂) (by omega)
          nlinarith only [ht0, ht1, hre, hle]
        by_cases hadj : m₂ = m₁ + 1
        · rw [hadj] at hzj hst2
          have hzeq : z = vert N j := by
            have hjb : vert N j = botPt N (m₁ + 1) := by
              unfold vert botPt
              simp only [show m₁ + 1 ≤ 4 * N by omega, ↓reduceIte]
              congr 1; omega
            rw [hjb]
            by_cases hev : m₁ % 2 = 0
            · have hy1 := (hst1.1 hev).1
              have hx2 := (hst2.2 (by omega)).1
              rw [mem_segment_iff_horz hy1.symm] at hzi
              rw [mem_segment_iff_vert hx2.symm] at hzj
              exact Complex.ext hzj.1 (by rw [hzi.1, hy1])
            · have hx1 := (hst1.2 (by omega)).1
              have hy2 := (hst2.1 (by omega)).1
              rw [mem_segment_iff_vert hx1.symm] at hzi
              rw [mem_segment_iff_horz hy2.symm] at hzj
              exact Complex.ext (by rw [hzi.1, hx1]) hzj.1
          have hrot_i : finRotate (6 * N + 2) i = j := by
            apply Fin.ext; rw [finRotate_val (by omega)]
            simp [show i.val + 1 = j.val by omega]
          exact ⟨Or.inr (hrot_i ▸ hzeq), Or.inl hzeq⟩
        · by_cases hgap2 : m₂ = m₁ + 2
          · rw [hgap2] at hzj hst2 hanti2
            by_cases hev : m₁ % 2 = 0
            · have hy1 := (hst1.1 hev).1
              have hmid := (botPt_step_spec hN (show m₁ + 1 ≤ 4 * N by omega)).2 (by omega)
              have hy2 := (hst2.1 (by omega)).1
              rw [mem_segment_iff_horz hy1.symm] at hzi
              rw [mem_segment_iff_horz hy2.symm] at hzj
              have : (botPt N (m₁ + 2)).im = (botPt N (m₁ + 1)).im := by
                rw [← hzj.1, hzi.1, hy1]
              exact False.elim (hmid.2 this)
            · have hx1 := (hst1.2 (by omega)).1
              have hmid := (botPt_step_spec hN (show m₁ + 1 ≤ 4 * N by omega)).1 (by omega)
              linarith [hmid.2]
          · have := botPt_re_strict_of_add2 hN (show m₁ + 1 + 2 ≤ m₂ by omega) (by omega)
            linarith

end PolygonStructure

section RegionCharacterization

private lemma mem_R_bounds {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ R N) :
    0 ≤ z.re ∧ z.re ≤ dx (N - 1) ∧ -3 ≤ z.im ∧ z.im ≤ ce N (N - 1) := by
  unfold R at hz
  rw [Set.mem_iUnion] at hz
  rcases hz with ⟨⟨k, hk⟩, hstrip⟩
  have hkN : k ≤ N - 1 := by omega
  have hce : ce N k ≤ ce N (N - 1) := ce_mono hN hkN
  have hdx : dx k ≤ dx (N - 1) := by
    unfold dx; have : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hkN
    linarith
  have hflk := fl_ge_neg_two (N := N) k
  have hflk1 := fl_ge_neg_two (N := N) (k + 1)
  have hte := te_lt_one_div_24 hN k
  rcases hstrip with (h0 | h1) | h2
  · rcases h0 with ⟨hx0, hx1, hy0, hy1⟩
    refine ⟨by linarith [show (0 : ℝ) ≤ 3 * (k : ℝ) by positivity], ?_, by linarith, by linarith⟩
    unfold ax dx at *; linarith
  · rcases h1 with ⟨hx0, hx1, hy0, hy1⟩
    refine ⟨by unfold ax at *; linarith, ?_, by linarith, by linarith⟩
    linarith [bx_lt_dx hN k]
  · rcases h2 with ⟨hx0, hx1, hy0, hy1⟩
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    have := bx_gt_ax hN k; unfold ax at *; linarith

private lemma isBounded_R (N : ℕ) (hN : 1 ≤ N) : Bornology.IsBounded (R N) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ))
    (r := dx (N - 1) + ce N (N - 1) + 4)).subset (fun z hz => ?_)
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨hx0, hx1, hy0, hy1⟩ := mem_R_bounds hN hz
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  have habx : |z.re| ≤ dx (N - 1) := abs_le.mpr ⟨by linarith [show (0 : ℝ) ≤ dx (N - 1) by unfold dx; positivity], hx1⟩
  have haby : |z.im| ≤ ce N (N - 1) + 4 := abs_le.mpr ⟨by linarith [ce_ge_twelve hN (N - 1)], by linarith⟩
  linarith

private lemma isClosed_R (N : ℕ) : IsClosed (R N) := by
  unfold R
  refine isClosed_iUnion_of_finite (fun k => ?_)
  exact ((isClosed_rect _ _ _ _).union (isClosed_rect _ _ _ _)).union (isClosed_rect _ _ _ _)

private lemma mem_R_of_strip0 {N : ℕ} {k : ℕ} (hk : k < N) {z : ℂ} (hz : z ∈ strip0 N k) :
    z ∈ R N :=
  Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Or.inl (Or.inl hz)⟩

private lemma mem_R_of_strip1 {N : ℕ} {k : ℕ} (hk : k < N) {z : ℂ} (hz : z ∈ strip1 N k) :
    z ∈ R N :=
  Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Or.inl (Or.inr hz)⟩

private lemma mem_R_of_strip2 {N : ℕ} {k : ℕ} (hk : k < N) {z : ℂ} (hz : z ∈ strip2 N k) :
    z ∈ R N :=
  Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Or.inr hz⟩

private lemma strip_of_re {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ dx (N - 1)) :
    ∃ k : Fin N, (3 * (k.val : ℝ) ≤ x ∧ x ≤ ax k.val) ∨
      (ax k.val ≤ x ∧ x ≤ bx N k.val) ∨ (bx N k.val ≤ x ∧ x ≤ dx k.val) := by
  let q := Nat.min (N - 1) ⌊x / 3⌋₊
  have hq : q < N := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
  refine ⟨⟨q, hq⟩, ?_⟩
  have hlo : 3 * (q : ℝ) ≤ x := by
    have hqle : (q : ℝ) ≤ (⌊x / 3⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
    have hfl : (⌊x / 3⌋₊ : ℝ) ≤ x / 3 := Nat.floor_le (by linarith)
    linarith
  have hhi : x ≤ dx q := by
    by_cases hcase : ⌊x / 3⌋₊ ≤ N - 1
    · have hqeq : q = ⌊x / 3⌋₊ := Nat.min_eq_right hcase
      rw [hqeq]
      have hlt : x / 3 < (⌊x / 3⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x / 3)
      unfold dx; linarith
    · have hqeq : q = N - 1 := Nat.min_eq_left (by omega)
      rw [hqeq]; exact hx1
  by_cases h1 : x ≤ ax q
  · exact Or.inl ⟨hlo, h1⟩
  · by_cases h2 : x ≤ bx N q
    · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
    · exact Or.inr (Or.inr ⟨by linarith, hhi⟩)

private lemma pt_zero_im_mem_R {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ dx (N - 1)) : pt x 0 ∈ R N := by
  obtain ⟨⟨k, hk⟩, h0 | h1 | h2⟩ := strip_of_re hN hx0 hx1
  · exact mem_R_of_strip0 hk ⟨h0.1, h0.2,
      by simp only [pt_im]; linarith [fl_le_neg_one hN (by omega : k ≤ N)],
      by simp only [pt_im]; linarith [ce_ge_twelve hN k]⟩
  · exact mem_R_of_strip1 hk ⟨h1.1, h1.2,
      by simp only [pt_im]; linarith [fl_le_neg_one hN (by omega : k ≤ N), te_pos hN k],
      by simp only [pt_im]; linarith [ce_ge_twelve hN k]⟩
  · exact mem_R_of_strip2 hk ⟨h2.1, h2.2,
      by simp only [pt_im]; linarith [fl_le_neg_one hN (by omega : k + 1 ≤ N)],
      by simp only [pt_im]; linarith [ce_ge_twelve hN k]⟩

private lemma boundary_subset_R (N : ℕ) (hN : 1 ≤ N) : boundary (vert N) ⊆ R N := by
  intro z hz
  rw [boundary, Set.mem_iUnion] at hz
  rcases hz with ⟨i, hzi⟩
  by_cases hi0 : i.val = 0
  · rw [edge_eq_top hN i (by omega), hi0, vertRaw_zero, vertRaw_one, mem_segment_pt_vert] at hzi
    have hlt : fl N 0 < ce N 0 := by linarith [fl_le_neg_one hN (Nat.zero_le N), ce_ge_twelve hN 0]
    rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hzi
    exact mem_R_of_strip0 (by omega) ⟨by push_cast; linarith [hzi.1], by unfold ax; linarith [hzi.1], hzi.2.1, hzi.2.2⟩
  · by_cases hitop : i.val < 2 * N
    · rw [edge_eq_top hN i (by omega)] at hzi
      by_cases hev : i.val % 2 = 0
      · let k := i.val / 2 - 1
        have hk : k + 1 < N := by omega
        have hi_eq : i.val = 2 * k + 2 := by omega
        rw [hi_eq, vertRaw_top_even hk, show 2 * k + 2 + 1 = 2 * k + 3 by omega,
          vertRaw_top_odd hk, mem_segment_pt_vert] at hzi
        have hlt := ce_strictMono hN (show k < k + 1 by omega)
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hzi
        refine mem_R_of_strip0 hk ⟨?_, ?_, ?_, hzi.2.2⟩
        · rw [hzi.1, dx_eq_three_succ]
        · rw [hzi.1]; exact le_of_lt (dx_lt_ax_succ k)
        · linarith [fl_le_neg_one hN (by omega : k + 1 ≤ N), ce_ge_twelve hN k, hzi.2.1]
      · -- Horizontal top edge at y = ce N k, x in [3k, dx k]
        let k := i.val / 2
        have hk : k < N := by omega
        have hleft_pt : vertRaw N i.val = pt (3 * (k : ℝ)) (ce N k) := by
          by_cases hi1 : i.val = 1
          · rw [hi1, vertRaw_one]; simp [k, hi1]
          · have hk1 : k - 1 + 1 < N := by omega
            rw [show i.val = 2 * (k - 1) + 3 by omega, vertRaw_top_odd hk1,
              show k - 1 + 1 = k by omega, dx_eq_three_succ, show k - 1 + 1 = k by omega]
        have hright_pt : vertRaw N (i.val + 1) = pt (dx k) (ce N k) := by
          by_cases hlast : k + 1 = N
          · rw [show i.val + 1 = 2 * N by omega, vertRaw_twoN hN, show N - 1 = k by omega]
          · rw [show i.val + 1 = 2 * k + 2 by omega, vertRaw_top_even (by omega)]
        rw [hleft_pt, hright_pt, mem_segment_pt_horz] at hzi
        have hlt : 3 * (k : ℝ) < dx k := by unfold dx; linarith
        rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hzi
        have hfl0 : fl N k ≤ ce N k := by linarith [fl_le_neg_one hN (by omega : k ≤ N), ce_ge_twelve hN k]
        have hfl1 : fl N k - te N k ≤ ce N k := by linarith [te_pos hN k]
        have hfl2 : fl N (k + 1) ≤ ce N k := by linarith [fl_le_neg_one hN (by omega : k + 1 ≤ N), ce_ge_twelve hN k]
        by_cases hx1 : z.re ≤ ax k
        · exact mem_R_of_strip0 hk ⟨hzi.2.1, hx1, by linarith [hzi.1], by linarith [hzi.1]⟩
        · by_cases hx2 : z.re ≤ bx N k
          · exact mem_R_of_strip1 hk ⟨by linarith, hx2, by linarith [hzi.1], by linarith [hzi.1]⟩
          · exact mem_R_of_strip2 hk ⟨by linarith, hzi.2.2, by linarith [hzi.1], by linarith [hzi.1]⟩
    · by_cases hi2N : i.val = 2 * N
      · rw [edge_eq_top hN i (by omega), hi2N, vertRaw_twoN hN, vertRaw_twoN_succ hN,
          mem_segment_pt_vert] at hzi
        have hlt : fl N N < ce N (N - 1) := by
          linarith [fl_le_neg_one hN (le_refl N), ce_ge_twelve hN (N - 1)]
        rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hzi
        refine mem_R_of_strip2 (by omega : N - 1 < N)
          ⟨le_of_lt (bx_lt_dx hN (N - 1)) |>.trans (by linarith [hzi.1]), by linarith [hzi.1], ?_, hzi.2.2⟩
        rw [show N - 1 + 1 = N by omega]; exact hzi.2.1
      · -- Bottom edges
        have hibot : 2 * N + 1 ≤ i.val := by omega
        let m := i.val - (2 * N + 1)
        rw [edge_eq_botPt hN i hibot] at hzi
        change z ∈ segment ℝ (botPt N m) (botPt N (m + 1)) at hzi
        by_cases hmLast : m = 4 * N
        · rw [hmLast] at hzi
          have hp0 : botPt N (4 * N) = pt (ax 0) (fl N 0) := by
            unfold botPt; simp only [le_refl, ↓reduceIte]
            rw [show 2 * N + 1 + 4 * N = 2 * N + 5 + 4 * (N - 1) by omega,
              vertRaw_bot_r3 (by omega), show N - 1 - (N - 1) = 0 by omega]
          rw [hp0, botPt_last, mem_segment_pt_horz] at hzi
          have hlt : (0 : ℝ) < ax 0 := by unfold ax; norm_num
          rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hzi
          exact mem_R_of_strip0 (by omega)
            ⟨by push_cast; linarith [hzi.2.1], hzi.2.2, by linarith [hzi.1],
              by linarith [hzi.1, fl_le_neg_one hN (Nat.zero_le N), ce_ge_twelve hN 0]⟩
        · by_cases hm0 : m = 0
          · rw [hm0, botPt_zero hN] at hzi
            have hp1 : botPt N 1 = pt (bx N (N - 1)) (fl N N) := by
              unfold botPt; simp only [show 1 ≤ 4 * N by omega, ↓reduceIte]
              rw [show 2 * N + 1 + 1 = 2 * N + 2 + 4 * 0 by omega,
                vertRaw_bot_r0 (by omega), show N - 1 - 0 + 1 = N by omega, show N - 1 - 0 = N - 1 by omega]
            rw [hp1, mem_segment_pt_horz] at hzi
            have hlt := bx_lt_dx hN (N - 1)
            rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hzi
            refine mem_R_of_strip2 (by omega : N - 1 < N) ⟨hzi.2.1, hzi.2.2, ?_, ?_⟩
            · rw [show N - 1 + 1 = N by omega]; linarith [hzi.1]
            · linarith [hzi.1, fl_le_neg_one hN (le_refl N), ce_ge_twelve hN (N - 1)]
          · have hm_lt : m < 4 * N := by omega
            have hmod : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 ∨ m % 4 = 0 := by omega
            rcases hmod with h1 | h2 | h3 | h0
            · let q := m / 4; let k := N - 1 - q
              have hq : q < N := by omega
              have hp1 : botPt N m = pt (bx N k) (fl N (k + 1)) := by
                unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
                rw [show 2 * N + 1 + m = 2 * N + 2 + 4 * q by omega, vertRaw_bot_r0 hq]
              have hp2 : botPt N (m + 1) = pt (bx N k) (fl N k - te N k) := by
                unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
                rw [show 2 * N + 1 + (m + 1) = 2 * N + 3 + 4 * q by omega, vertRaw_bot_r1 hq]
              rw [hp1, hp2, mem_segment_pt_vert] at hzi
              have hlt : fl N k - te N k < fl N (k + 1) := by
                linarith [fl_strictMono hN (show k < k + 1 by omega), te_pos hN k]
              rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hzi
              exact mem_R_of_strip1 (by omega : k < N)
                ⟨le_of_lt (bx_gt_ax hN k) |>.trans (by linarith [hzi.1]), by linarith [hzi.1],
                  hzi.2.1, by linarith [hzi.2.2, fl_le_neg_one hN (by omega : k + 1 ≤ N), ce_ge_twelve hN k]⟩
            · let q := m / 4; let k := N - 1 - q
              have hq : q < N := by omega
              have hp1 : botPt N m = pt (bx N k) (fl N k - te N k) := by
                unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
                rw [show 2 * N + 1 + m = 2 * N + 3 + 4 * q by omega, vertRaw_bot_r1 hq]
              have hp2 : botPt N (m + 1) = pt (ax k) (fl N k - te N k) := by
                unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
                rw [show 2 * N + 1 + (m + 1) = 2 * N + 4 + 4 * q by omega, vertRaw_bot_r2 hq]
              rw [hp1, hp2, mem_segment_pt_horz] at hzi
              have hlt := bx_gt_ax hN k
              rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hzi
              exact mem_R_of_strip1 (by omega : k < N)
                ⟨hzi.2.1, hzi.2.2, by linarith [hzi.1],
                  by linarith [hzi.1, fl_le_neg_one hN (by omega : k ≤ N), te_pos hN k, ce_ge_twelve hN k]⟩
            · let q := m / 4; let k := N - 1 - q
              have hq : q < N := by omega
              have hp1 : botPt N m = pt (ax k) (fl N k - te N k) := by
                unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
                rw [show 2 * N + 1 + m = 2 * N + 4 + 4 * q by omega, vertRaw_bot_r2 hq]
              have hp2 : botPt N (m + 1) = pt (ax k) (fl N k) := by
                unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
                rw [show 2 * N + 1 + (m + 1) = 2 * N + 5 + 4 * q by omega, vertRaw_bot_r3 hq]
              rw [hp1, hp2, mem_segment_pt_vert] at hzi
              have hlt : fl N k - te N k < fl N k := by linarith [te_pos hN k]
              rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hzi
              exact mem_R_of_strip1 (by omega : k < N)
                ⟨by linarith [hzi.1], le_of_lt (bx_gt_ax hN k) |>.trans' (by linarith [hzi.1]),
                  hzi.2.1, by linarith [hzi.2.2, fl_le_neg_one hN (by omega : k ≤ N), ce_ge_twelve hN k]⟩
            · let q := m / 4 - 1; let k := N - 1 - (q + 1)
              have hq : q + 1 < N := by omega
              have hk : k + 1 = N - 1 - q := by omega
              have hp1 : botPt N m = pt (ax (k + 1)) (fl N (k + 1)) := by
                unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
                rw [show 2 * N + 1 + m = 2 * N + 5 + 4 * q by omega, vertRaw_bot_r3 (by omega), ← hk]
              have hp2 : botPt N (m + 1) = pt (bx N k) (fl N (k + 1)) := by
                unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
                rw [show 2 * N + 1 + (m + 1) = 2 * N + 2 + 4 * (q + 1) by omega, vertRaw_bot_r0 hq]
              rw [hp1, hp2, mem_segment_pt_horz] at hzi
              have hlt : bx N k < ax (k + 1) := lt_trans (bx_lt_dx hN k) (dx_lt_ax_succ k)
              rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)] at hzi
              by_cases hxd : z.re ≤ dx k
              · exact mem_R_of_strip2 (by omega : k < N)
                  ⟨hzi.2.1, hxd, by linarith [hzi.1],
                    by linarith [hzi.1, fl_le_neg_one hN (by omega : k + 1 ≤ N), ce_ge_twelve hN k]⟩
              · exact mem_R_of_strip0 (by omega : k + 1 < N)
                  ⟨by rw [← dx_eq_three_succ k]; linarith, hzi.2.2, by linarith [hzi.1],
                    by linarith [hzi.1, fl_le_neg_one hN (by omega : k + 1 ≤ N), ce_ge_twelve hN (k + 1)]⟩

private lemma open_rect_mem_nhds {x₀ x₁ y₀ y₁ : ℝ} {z : ℂ}
    (hx0 : x₀ < z.re) (hx1 : z.re < x₁) (hy0 : y₀ < z.im) (hy1 : z.im < y₁) :
    {w : ℂ | x₀ < w.re ∧ w.re < x₁ ∧ y₀ < w.im ∧ w.im < y₁} ∈ nhds z := by
  refine IsOpen.mem_nhds ?_ ⟨hx0, hx1, hy0, hy1⟩
  refine (isOpen_lt continuous_const Complex.continuous_re).inter ?_
  refine (isOpen_lt Complex.continuous_re continuous_const).inter ?_
  refine (isOpen_lt continuous_const Complex.continuous_im).inter ?_
  exact isOpen_lt Complex.continuous_im continuous_const

private lemma mem_boundary_of_edge {N : ℕ} (i : Fin (6 * N + 2)) {z : ℂ}
    (hz : z ∈ edge (vert N) i) : z ∈ boundary (vert N) :=
  Set.mem_iUnion.mpr ⟨i, hz⟩

private lemma top_horz_in_boundary {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {z : ℂ}
    (hx0 : 3 * (k : ℝ) ≤ z.re) (hx1 : z.re ≤ dx k) (hy : z.im = ce N k) :
    z ∈ boundary (vert N) := by
  refine mem_boundary_of_edge ⟨2 * k + 1, by omega⟩ ?_
  rw [edge_eq_top hN ⟨2 * k + 1, by omega⟩ (show 2 * k + 1 < 2 * N + 1 by omega)]
  have hl : vertRaw N (2 * k + 1) = pt (3 * (k : ℝ)) (ce N k) := by
    by_cases hk0 : k = 0
    · subst hk0; simp [vertRaw_one]
    · rw [show 2 * k + 1 = 2 * (k - 1) + 3 by omega, vertRaw_top_odd (by omega),
        show k - 1 + 1 = k by omega, dx_eq_three_succ, show k - 1 + 1 = k by omega]
  have hr : vertRaw N (2 * k + 1 + 1) = pt (dx k) (ce N k) := by
    by_cases hlast : k + 1 = N
    · rw [show 2 * k + 1 + 1 = 2 * N by omega, vertRaw_twoN hN, show N - 1 = k by omega]
    · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, vertRaw_top_even (by omega)]
  change z ∈ segment ℝ (vertRaw N (2 * k + 1)) (vertRaw N (2 * k + 1 + 1))
  rw [hl, hr, mem_segment_pt_horz]
  have hlt : 3 * (k : ℝ) < dx k := by unfold dx; linarith
  rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
  exact ⟨hy, hx0, hx1⟩

private lemma top_vert_in_boundary {N k : ℕ} (hN : 1 ≤ N) (hk : k + 1 < N) {z : ℂ}
    (hx : z.re = dx k) (hy0 : ce N k ≤ z.im) (hy1 : z.im ≤ ce N (k + 1)) :
    z ∈ boundary (vert N) := by
  refine mem_boundary_of_edge ⟨2 * k + 2, by omega⟩ ?_
  rw [edge_eq_top hN ⟨2 * k + 2, by omega⟩ (show 2 * k + 2 < 2 * N + 1 by omega)]
  change z ∈ segment ℝ (vertRaw N (2 * k + 2)) (vertRaw N (2 * k + 2 + 1))
  rw [vertRaw_top_even hk, show 2 * k + 2 + 1 = 2 * k + 3 by omega, vertRaw_top_odd hk,
    mem_segment_pt_vert]
  have hlt := ce_strictMono hN (show k < k + 1 by omega)
  rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
  exact ⟨hx, hy0, hy1⟩

private lemma bot_left_in_boundary {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {z : ℂ}
    (hx0 : 3 * (k : ℝ) ≤ z.re) (hx1 : z.re ≤ ax k) (hy : z.im = fl N k) :
    z ∈ boundary (vert N) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine mem_boundary_of_edge ⟨6 * N + 1, by omega⟩ ?_
    rw [edge_eq_botPt hN ⟨6 * N + 1, by omega⟩ (show 2 * N + 1 ≤ 6 * N + 1 by omega)]
    change z ∈ segment ℝ (botPt N (6 * N + 1 - (2 * N + 1))) (botPt N (6 * N + 1 - (2 * N + 1) + 1))
    rw [show 6 * N + 1 - (2 * N + 1) = 4 * N by omega]
    have hp0 : botPt N (4 * N) = pt (ax 0) (fl N 0) := by
      unfold botPt; simp only [le_refl, ↓reduceIte]
      rw [show 2 * N + 1 + 4 * N = 2 * N + 5 + 4 * (N - 1) by omega,
        vertRaw_bot_r3 (by omega), show N - 1 - (N - 1) = 0 by omega]
    rw [hp0, botPt_last, mem_segment_pt_horz]
    have hlt : (0 : ℝ) < ax 0 := by unfold ax; norm_num
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    exact ⟨hy, by linarith, hx1⟩
  · let q := N - 1 - k
    let m := 4 * (q + 1)
    refine mem_boundary_of_edge ⟨2 * N + 1 + m, by omega⟩ ?_
    rw [edge_eq_botPt hN ⟨2 * N + 1 + m, by omega⟩ (show 2 * N + 1 ≤ 2 * N + 1 + m by omega)]
    change z ∈ segment ℝ (botPt N (2 * N + 1 + m - (2 * N + 1))) (botPt N (2 * N + 1 + m - (2 * N + 1) + 1))
    rw [show 2 * N + 1 + m - (2 * N + 1) = m by omega]
    have hp1 : botPt N m = pt (ax k) (fl N k) := by
      unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + m = 2 * N + 5 + 4 * q by omega, vertRaw_bot_r3 (by omega),
        show N - 1 - q = k by omega]
    have hp2 : botPt N (m + 1) = pt (bx N (k - 1)) (fl N k) := by
      unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + (m + 1) = 2 * N + 2 + 4 * (q + 1) by omega, vertRaw_bot_r0 (by omega),
        show N - 1 - (q + 1) = k - 1 by omega, show k - 1 + 1 = k by omega]
    rw [hp1, hp2, mem_segment_pt_horz]
    have hlt : bx N (k - 1) < ax k := by
      have h1 := bx_lt_dx hN (k - 1); have h2 := dx_lt_ax_succ (k - 1)
      rw [show k - 1 + 1 = k by omega] at h2; linarith
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    refine ⟨hy, ?_, hx1⟩
    have h1 := bx_lt_dx hN (k - 1); rw [dx_eq_three_succ, show k - 1 + 1 = k by omega] at h1
    linarith

private lemma bot_right_in_boundary {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {z : ℂ}
    (hx0 : bx N k ≤ z.re) (hx1 : z.re ≤ dx k) (hy : z.im = fl N (k + 1)) :
    z ∈ boundary (vert N) := by
  by_cases hlast : k + 1 = N
  · refine mem_boundary_of_edge ⟨2 * N + 1, by omega⟩ ?_
    rw [edge_eq_botPt hN ⟨2 * N + 1, by omega⟩ (show 2 * N + 1 ≤ 2 * N + 1 by omega)]
    change z ∈ segment ℝ (botPt N (2 * N + 1 - (2 * N + 1))) (botPt N (2 * N + 1 - (2 * N + 1) + 1))
    rw [show 2 * N + 1 - (2 * N + 1) = 0 by omega]
    have hp0 : botPt N 0 = pt (dx k) (fl N (k + 1)) := by
      rw [botPt_zero hN, show N - 1 = k by omega, hlast]
    have hp1 : botPt N 1 = pt (bx N k) (fl N (k + 1)) := by
      unfold botPt; simp only [show 1 ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + 1 = 2 * N + 2 + 4 * 0 by omega, vertRaw_bot_r0 (by omega),
        show N - 1 - 0 = k by omega]
    rw [hp0, hp1, mem_segment_pt_horz]
    have hlt := bx_lt_dx hN k
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    exact ⟨hy, hx0, hx1⟩
  · let q := N - 1 - (k + 1)
    let m := 4 * (q + 1)
    refine mem_boundary_of_edge ⟨2 * N + 1 + m, by omega⟩ ?_
    rw [edge_eq_botPt hN ⟨2 * N + 1 + m, by omega⟩ (show 2 * N + 1 ≤ 2 * N + 1 + m by omega)]
    change z ∈ segment ℝ (botPt N (2 * N + 1 + m - (2 * N + 1))) (botPt N (2 * N + 1 + m - (2 * N + 1) + 1))
    rw [show 2 * N + 1 + m - (2 * N + 1) = m by omega]
    have hp1 : botPt N m = pt (ax (k + 1)) (fl N (k + 1)) := by
      unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + m = 2 * N + 5 + 4 * q by omega, vertRaw_bot_r3 (by omega),
        show N - 1 - q = k + 1 by omega]
    have hp2 : botPt N (m + 1) = pt (bx N k) (fl N (k + 1)) := by
      unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + (m + 1) = 2 * N + 2 + 4 * (q + 1) by omega, vertRaw_bot_r0 (by omega),
        show N - 1 - (q + 1) = k by omega]
    rw [hp1, hp2, mem_segment_pt_horz]
    have hlt : bx N k < ax (k + 1) := lt_trans (bx_lt_dx hN k) (dx_lt_ax_succ k)
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    exact ⟨hy, hx0, le_trans hx1 (le_of_lt (dx_lt_ax_succ k))⟩

private lemma tooth_walls_in_boundary {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) :
    (∀ z : ℂ, z.re = ax k → fl N k - te N k ≤ z.im → z.im ≤ fl N k → z ∈ boundary (vert N)) ∧
    (∀ z : ℂ, ax k ≤ z.re → z.re ≤ bx N k → z.im = fl N k - te N k → z ∈ boundary (vert N)) ∧
    (∀ z : ℂ, z.re = bx N k → fl N k - te N k ≤ z.im → z.im ≤ fl N (k + 1) → z ∈ boundary (vert N)) := by
  let q := N - 1 - k
  have hq : q < N := by omega
  have hkq : N - 1 - q = k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro z hx hy0 hy1
    let m := 4 * q + 3
    refine mem_boundary_of_edge ⟨2 * N + 1 + m, by omega⟩ ?_
    rw [edge_eq_botPt hN ⟨2 * N + 1 + m, by omega⟩ (show 2 * N + 1 ≤ 2 * N + 1 + m by omega)]
    change z ∈ segment ℝ (botPt N (2 * N + 1 + m - (2 * N + 1))) (botPt N (2 * N + 1 + m - (2 * N + 1) + 1))
    rw [show 2 * N + 1 + m - (2 * N + 1) = m by omega]
    have hp1 : botPt N m = pt (ax k) (fl N k - te N k) := by
      unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + m = 2 * N + 4 + 4 * q by omega, vertRaw_bot_r2 hq, hkq]
    have hp2 : botPt N (m + 1) = pt (ax k) (fl N k) := by
      unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + (m + 1) = 2 * N + 5 + 4 * q by omega, vertRaw_bot_r3 hq, hkq]
    rw [hp1, hp2, mem_segment_pt_vert]
    have hlt : fl N k - te N k < fl N k := by linarith [te_pos hN k]
    rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    exact ⟨hx, hy0, hy1⟩
  · intro z hx0 hx1 hy
    let m := 4 * q + 2
    refine mem_boundary_of_edge ⟨2 * N + 1 + m, by omega⟩ ?_
    rw [edge_eq_botPt hN ⟨2 * N + 1 + m, by omega⟩ (show 2 * N + 1 ≤ 2 * N + 1 + m by omega)]
    change z ∈ segment ℝ (botPt N (2 * N + 1 + m - (2 * N + 1))) (botPt N (2 * N + 1 + m - (2 * N + 1) + 1))
    rw [show 2 * N + 1 + m - (2 * N + 1) = m by omega]
    have hp1 : botPt N m = pt (bx N k) (fl N k - te N k) := by
      unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + m = 2 * N + 3 + 4 * q by omega, vertRaw_bot_r1 hq, hkq]
    have hp2 : botPt N (m + 1) = pt (ax k) (fl N k - te N k) := by
      unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + (m + 1) = 2 * N + 4 + 4 * q by omega, vertRaw_bot_r2 hq, hkq]
    rw [hp1, hp2, mem_segment_pt_horz]
    have hlt := bx_gt_ax hN k
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    exact ⟨hy, hx0, hx1⟩
  · intro z hx hy0 hy1
    let m := 4 * q + 1
    refine mem_boundary_of_edge ⟨2 * N + 1 + m, by omega⟩ ?_
    rw [edge_eq_botPt hN ⟨2 * N + 1 + m, by omega⟩ (show 2 * N + 1 ≤ 2 * N + 1 + m by omega)]
    change z ∈ segment ℝ (botPt N (2 * N + 1 + m - (2 * N + 1))) (botPt N (2 * N + 1 + m - (2 * N + 1) + 1))
    rw [show 2 * N + 1 + m - (2 * N + 1) = m by omega]
    have hp1 : botPt N m = pt (bx N k) (fl N (k + 1)) := by
      unfold botPt; simp only [show m ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + m = 2 * N + 2 + 4 * q by omega, vertRaw_bot_r0 hq, hkq]
    have hp2 : botPt N (m + 1) = pt (bx N k) (fl N k - te N k) := by
      unfold botPt; simp only [show m + 1 ≤ 4 * N by omega, ↓reduceIte]
      rw [show 2 * N + 1 + (m + 1) = 2 * N + 3 + 4 * q by omega, vertRaw_bot_r1 hq, hkq]
    rw [hp1, hp2, mem_segment_pt_vert]
    have hlt : fl N k - te N k < fl N (k + 1) := by
      linarith [fl_strictMono hN (show k < k + 1 by omega), te_pos hN k]
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    exact ⟨hx, hy0, hy1⟩

private lemma isOpen_R_diff_boundary (N : ℕ) (hN : 1 ≤ N) :
    IsOpen (R N \ boundary (vert N)) := by
  have hsub : R N \ boundary (vert N) ⊆ interior (R N) := by
    intro z ⟨hzR, hzB⟩
    rw [mem_interior_iff_mem_nhds]
    unfold R at hzR
    rw [Set.mem_iUnion] at hzR
    rcases hzR with ⟨⟨k, hk⟩, (h0 | h1) | h2⟩
    · -- z in strip0 N k
      rcases h0 with ⟨hx0, hx1, hy0, hy1⟩
      have hy0_lt : fl N k < z.im := lt_of_le_of_ne hy0 (fun heq =>
        hzB (bot_left_in_boundary hN hk hx0 hx1 heq.symm))
      have hy1_lt : z.im < ce N k := lt_of_le_of_ne hy1 (fun heq =>
        hzB (top_horz_in_boundary hN hk hx0
          (le_trans hx1 (le_of_lt (lt_trans (bx_gt_ax hN k) (bx_lt_dx hN k)))) heq))
      by_cases hxl : z.re = 3 * (k : ℝ)
      · by_cases hk0 : k = 0
        · subst hk0
          exfalso; apply hzB
          refine mem_boundary_of_edge ⟨0, by omega⟩ ?_
          rw [edge_eq_top hN ⟨0, by omega⟩ (show 0 < 2 * N + 1 by omega)]
          change z ∈ segment ℝ (vertRaw N 0) (vertRaw N 1)
          rw [vertRaw_zero, vertRaw_one, mem_segment_pt_vert]
          have hlt : fl N 0 < ce N 0 := by
            linarith [fl_le_neg_one hN (Nat.zero_le N), ce_ge_twelve hN 0]
          rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
          exact ⟨by simpa using hxl, hy0, hy1⟩
        · have hy_lt_prev : z.im < ce N (k - 1) := by
            by_contra hge
            apply hzB
            exact top_vert_in_boundary hN (show k - 1 + 1 < N by omega)
              (by rw [dx_eq_three_succ, show k - 1 + 1 = k by omega]; exact hxl)
              (by linarith) (by rw [show k - 1 + 1 = k by omega]; exact hy1)
          have hbx_lt : bx N (k - 1) < 3 * (k : ℝ) := by
            have := bx_lt_dx hN (k - 1)
            rw [dx_eq_three_succ, show k - 1 + 1 = k by omega] at this
            exact this
          refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := bx N (k - 1)) (x₁ := ax k)
            (y₀ := fl N k) (y₁ := ce N (k - 1)) (by linarith) (by unfold ax; linarith)
            hy0_lt hy_lt_prev) (fun w hw => ?_)
          by_cases hwx : w.re ≤ 3 * (k : ℝ)
          · refine mem_R_of_strip2 (show k - 1 < N by omega) ⟨le_of_lt hw.1, ?_, ?_, le_of_lt hw.2.2.2⟩
            · rw [dx_eq_three_succ, show k - 1 + 1 = k by omega]; exact hwx
            · rw [show k - 1 + 1 = k by omega]; exact le_of_lt hw.2.2.1
          · exact mem_R_of_strip0 hk ⟨by linarith, le_of_lt hw.2.1, le_of_lt hw.2.2.1,
              le_of_lt (lt_trans hw.2.2.2 (ce_strictMono hN (by omega)))⟩
      · by_cases hxr : z.re = ax k
        · refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := 3 * (k : ℝ)) (x₁ := bx N k)
            (y₀ := fl N k) (y₁ := ce N k) (by unfold ax at *; linarith)
            (by linarith [bx_gt_ax hN k]) hy0_lt hy1_lt) (fun w hw => ?_)
          by_cases hwx : w.re ≤ ax k
          · exact mem_R_of_strip0 hk ⟨le_of_lt hw.1, hwx, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
          · exact mem_R_of_strip1 hk ⟨by linarith, le_of_lt hw.2.1,
              by linarith [hw.2.2.1, te_pos hN k], le_of_lt hw.2.2.2⟩
        · refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := 3 * (k : ℝ)) (x₁ := ax k)
            (y₀ := fl N k) (y₁ := ce N k) (lt_of_le_of_ne hx0 (Ne.symm hxl))
            (lt_of_le_of_ne hx1 hxr) hy0_lt hy1_lt) (fun w hw => ?_)
          exact mem_R_of_strip0 hk ⟨le_of_lt hw.1, le_of_lt hw.2.1, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
    · -- z in strip1 N k
      rcases h1 with ⟨hx0, hx1, hy0, hy1⟩
      have htwall := tooth_walls_in_boundary hN hk
      have hy0_lt : fl N k - te N k < z.im := lt_of_le_of_ne hy0 (fun heq =>
        hzB (htwall.2.1 z hx0 hx1 heq.symm))
      have hy1_lt : z.im < ce N k := lt_of_le_of_ne hy1 (fun heq =>
        hzB (top_horz_in_boundary hN hk (by unfold ax at *; linarith)
          (le_trans hx1 (le_of_lt (bx_lt_dx hN k))) heq))
      by_cases hxl : z.re = ax k
      · have hy_gt_fl : fl N k < z.im := by
          by_contra hle; exact hzB (htwall.1 z hxl hy0 (by linarith))
        refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := 3 * (k : ℝ)) (x₁ := bx N k)
          (y₀ := fl N k) (y₁ := ce N k) (by unfold ax at *; linarith)
          (by linarith [bx_gt_ax hN k]) hy_gt_fl hy1_lt) (fun w hw => ?_)
        by_cases hwx : w.re ≤ ax k
        · exact mem_R_of_strip0 hk ⟨le_of_lt hw.1, hwx, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
        · exact mem_R_of_strip1 hk ⟨by linarith, le_of_lt hw.2.1,
            by linarith [hw.2.2.1, te_pos hN k], le_of_lt hw.2.2.2⟩
      · by_cases hxr : z.re = bx N k
        · have hy_gt_fl1 : fl N (k + 1) < z.im := by
            by_contra hle; exact hzB (htwall.2.2 z hxr hy0 (by linarith))
          refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := ax k) (x₁ := dx k)
            (y₀ := fl N (k + 1)) (y₁ := ce N k) (by linarith [bx_gt_ax hN k])
            (by linarith [bx_lt_dx hN k]) hy_gt_fl1 hy1_lt) (fun w hw => ?_)
          by_cases hwx : w.re ≤ bx N k
          · exact mem_R_of_strip1 hk ⟨le_of_lt hw.1, hwx,
              by linarith [hw.2.2.1, fl_strictMono hN (show k < k + 1 by omega), te_pos hN k],
              le_of_lt hw.2.2.2⟩
          · exact mem_R_of_strip2 hk ⟨by linarith, le_of_lt hw.2.1, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
        · refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := ax k) (x₁ := bx N k)
            (y₀ := fl N k - te N k) (y₁ := ce N k) (lt_of_le_of_ne hx0 (Ne.symm hxl))
            (lt_of_le_of_ne hx1 hxr) hy0_lt hy1_lt) (fun w hw => ?_)
          exact mem_R_of_strip1 hk ⟨le_of_lt hw.1, le_of_lt hw.2.1, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
    · -- z in strip2 N k
      rcases h2 with ⟨hx0, hx1, hy0, hy1⟩
      have hy0_lt : fl N (k + 1) < z.im := lt_of_le_of_ne hy0 (fun heq =>
        hzB (bot_right_in_boundary hN hk hx0 hx1 heq.symm))
      have hy1_lt : z.im < ce N k := lt_of_le_of_ne hy1 (fun heq =>
        hzB (top_horz_in_boundary hN hk
          (le_trans (by unfold ax; linarith) (le_trans (le_of_lt (bx_gt_ax hN k)) hx0)) hx1 heq))
      by_cases hxl : z.re = bx N k
      · refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := ax k) (x₁ := dx k)
          (y₀ := fl N (k + 1)) (y₁ := ce N k) (by linarith [bx_gt_ax hN k])
          (by linarith [bx_lt_dx hN k]) hy0_lt hy1_lt) (fun w hw => ?_)
        by_cases hwx : w.re ≤ bx N k
        · exact mem_R_of_strip1 hk ⟨le_of_lt hw.1, hwx,
            by linarith [hw.2.2.1, fl_strictMono hN (show k < k + 1 by omega), te_pos hN k],
            le_of_lt hw.2.2.2⟩
        · exact mem_R_of_strip2 hk ⟨by linarith, le_of_lt hw.2.1, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
      · by_cases hxr : z.re = dx k
        · by_cases hlast : k + 1 = N
          · exfalso; apply hzB
            refine mem_boundary_of_edge ⟨2 * N, by omega⟩ ?_
            rw [edge_eq_top hN ⟨2 * N, by omega⟩ (show 2 * N < 2 * N + 1 by omega)]
            change z ∈ segment ℝ (vertRaw N (2 * N)) (vertRaw N (2 * N + 1))
            have h1 : vertRaw N (2 * N) = pt (dx k) (ce N k) := by
              rw [vertRaw_twoN hN, show N - 1 = k by omega]
            have h2 : vertRaw N (2 * N + 1) = pt (dx k) (fl N (k + 1)) := by
              rw [vertRaw_twoN_succ hN, show N - 1 = k by omega, hlast]
            rw [h1, h2, mem_segment_pt_vert]
            have hlt : fl N (k + 1) < ce N k := by
              linarith [fl_le_neg_one hN (by omega : k + 1 ≤ N), ce_ge_twelve hN k]
            rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
            exact ⟨hxr, hy0, hy1⟩
          · refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := bx N k) (x₁ := ax (k + 1))
              (y₀ := fl N (k + 1)) (y₁ := ce N k) (by linarith [bx_lt_dx hN k])
              (by linarith [dx_lt_ax_succ k]) hy0_lt hy1_lt) (fun w hw => ?_)
            by_cases hwx : w.re ≤ dx k
            · exact mem_R_of_strip2 hk ⟨le_of_lt hw.1, hwx, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
            · exact mem_R_of_strip0 (show k + 1 < N by omega)
                ⟨by rw [← dx_eq_three_succ k]; linarith, le_of_lt hw.2.1, le_of_lt hw.2.2.1,
                  le_of_lt (lt_trans hw.2.2.2 (ce_strictMono hN (by omega)))⟩
        · refine Filter.mem_of_superset (open_rect_mem_nhds (x₀ := bx N k) (x₁ := dx k)
            (y₀ := fl N (k + 1)) (y₁ := ce N k) (lt_of_le_of_ne hx0 (Ne.symm hxl))
            (lt_of_le_of_ne hx1 hxr) hy0_lt hy1_lt) (fun w hw => ?_)
          exact mem_R_of_strip2 hk ⟨le_of_lt hw.1, le_of_lt hw.2.1, le_of_lt hw.2.2.1, le_of_lt hw.2.2.2⟩
  have hclosedB : IsClosed (boundary (vert N)) :=
    isClosed_iUnion_of_finite (fun i => isClosed_segment' _ _)
  have heq : R N \ boundary (vert N) = interior (R N) ∩ (boundary (vert N))ᶜ := by
    ext z
    constructor
    · intro hz; exact ⟨hsub hz, hz.2⟩
    · intro hz; exact ⟨interior_subset hz.1, hz.2⟩
  rw [heq]
  exact isOpen_interior.inter hclosedB.isOpen_compl

private lemma not_mem_R_up {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∉ R N)
    (hy0 : 0 ≤ z.im) {y : ℝ} (hy : z.im ≤ y) : pt z.re y ∉ R N := by
  intro hmem
  apply hz
  unfold R at hmem
  rw [Set.mem_iUnion] at hmem
  rcases hmem with ⟨⟨k, hk⟩, (h0 | h1) | h2⟩
  · rcases h0 with ⟨ha, hb, hc, hd⟩; simp only [pt_re, pt_im] at ha hb hc hd
    exact mem_R_of_strip0 hk ⟨ha, hb,
      by linarith [fl_le_neg_one hN (by omega : k ≤ N)], by linarith⟩
  · rcases h1 with ⟨ha, hb, hc, hd⟩; simp only [pt_re, pt_im] at ha hb hc hd
    exact mem_R_of_strip1 hk ⟨ha, hb,
      by linarith [fl_le_neg_one hN (by omega : k ≤ N), te_pos hN k], by linarith⟩
  · rcases h2 with ⟨ha, hb, hc, hd⟩; simp only [pt_re, pt_im] at ha hb hc hd
    exact mem_R_of_strip2 hk ⟨ha, hb,
      by linarith [fl_le_neg_one hN (by omega : k + 1 ≤ N)], by linarith⟩

private lemma not_mem_R_down {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∉ R N)
    (hy0 : z.im ≤ 0) {y : ℝ} (hy : y ≤ z.im) : pt z.re y ∉ R N := by
  intro hmem
  apply hz
  unfold R at hmem
  rw [Set.mem_iUnion] at hmem
  rcases hmem with ⟨⟨k, hk⟩, (h0 | h1) | h2⟩
  · rcases h0 with ⟨ha, hb, hc, hd⟩; simp only [pt_re, pt_im] at ha hb hc hd
    exact mem_R_of_strip0 hk ⟨ha, hb, by linarith, by linarith [ce_ge_twelve hN k]⟩
  · rcases h1 with ⟨ha, hb, hc, hd⟩; simp only [pt_re, pt_im] at ha hb hc hd
    exact mem_R_of_strip1 hk ⟨ha, hb, by linarith, by linarith [ce_ge_twelve hN k]⟩
  · rcases h2 with ⟨ha, hb, hc, hd⟩; simp only [pt_re, pt_im] at ha hb hc hd
    exact mem_R_of_strip2 hk ⟨ha, hb, by linarith, by linarith [ce_ge_twelve hN k]⟩

private lemma seg_in_compl_connects {F : Set ℂ} {a b c : ℂ}
    (hseg : segment ℝ a b ⊆ F) (hb : b ∈ connectedComponentIn F c) :
    a ∈ connectedComponentIn F c := by
  have hsub := (convex_segment a b).isPreconnected.subset_connectedComponentIn
    (right_mem_segment ℝ a b) hseg
  rw [connectedComponentIn_eq hb]
  exact hsub (left_mem_segment ℝ a b)

private lemma isPreconnected_compl_R (N : ℕ) (hN : 1 ≤ N) : IsPreconnected (R N)ᶜ := by
  let base := pt (-1) 0
  have hbase : base ∈ (R N)ᶜ := fun h => by
    have h0 := (mem_R_bounds hN h).1
    simp only [base, pt_re] at h0
    linarith
  have hbase_mem : base ∈ connectedComponentIn (R N)ᶜ base :=
    mem_connectedComponentIn hbase
  let Yhi := ce N (N - 1) + 10
  let Ylo : ℝ := -10
  have hseg_left : ∀ y : ℝ, pt (-1) y ∈ connectedComponentIn (R N)ᶜ base := by
    intro y
    refine seg_in_compl_connects (b := base) (fun w hw => ?_) hbase_mem
    rw [mem_segment_pt_vert] at hw
    intro hR; linarith [(mem_R_bounds hN hR).1, hw.1]
  have hseg_top : ∀ x : ℝ, pt x Yhi ∈ connectedComponentIn (R N)ᶜ base := by
    intro x
    refine seg_in_compl_connects (b := pt (-1) Yhi) (fun w hw => ?_) (hseg_left Yhi)
    rw [mem_segment_pt_horz] at hw
    intro hR; linarith [(mem_R_bounds hN hR).2.2.2, hw.1]
  have hseg_bot : ∀ x : ℝ, pt x Ylo ∈ connectedComponentIn (R N)ᶜ base := by
    intro x
    refine seg_in_compl_connects (b := pt (-1) Ylo) (fun w hw => ?_) (hseg_left Ylo)
    rw [mem_segment_pt_horz] at hw
    intro hR; linarith [(mem_R_bounds hN hR).2.2.1, hw.1]
  have hall : (R N)ᶜ ⊆ connectedComponentIn (R N)ᶜ base := by
    intro z hz
    by_cases hxl : z.re < 0
    · have h1 : pt z.re 0 ∈ connectedComponentIn (R N)ᶜ base := by
        refine seg_in_compl_connects (b := base) (fun w hw => ?_) hbase_mem
        rw [mem_segment_pt_horz] at hw
        intro hR; have := (mem_R_bounds hN hR).1
        have hmax : max z.re (-1) < 0 := max_lt hxl (by norm_num)
        linarith [hw.2.2]
      refine seg_in_compl_connects (b := pt z.re 0) (fun w hw => ?_) h1
      rw [mem_segment_iff_vert (p := z) (q := pt z.re 0) rfl] at hw
      intro hR; linarith [(mem_R_bounds hN hR).1, hw.1]
    · by_cases hxr : dx (N - 1) < z.re
      · refine seg_in_compl_connects (b := pt z.re Yhi) (fun w hw => ?_) (hseg_top z.re)
        rw [mem_segment_iff_vert (p := z) (q := pt z.re Yhi) rfl] at hw
        intro hR; linarith [(mem_R_bounds hN hR).2.1, hw.1]
      · by_cases hy : 0 ≤ z.im
        · by_cases hbig : z.im ≤ Yhi
          · refine seg_in_compl_connects (b := pt z.re Yhi) (fun w hw => ?_) (hseg_top z.re)
            rw [mem_segment_iff_vert (p := z) (q := pt z.re Yhi) rfl, pt_im, min_eq_left hbig] at hw
            have heq : w = pt z.re w.im := Complex.ext hw.1 rfl
            rw [heq]; exact not_mem_R_up hN hz hy hw.2.1
          · refine seg_in_compl_connects (b := pt z.re Yhi) (fun w hw => ?_) (hseg_top z.re)
            rw [mem_segment_iff_vert (p := z) (q := pt z.re Yhi) rfl, pt_im, min_eq_right (le_of_not_ge hbig)] at hw
            intro hR; linarith [(mem_R_bounds hN hR).2.2.2, hw.2.1]
        · by_cases hlow : Ylo ≤ z.im
          · refine seg_in_compl_connects (b := pt z.re Ylo) (fun w hw => ?_) (hseg_bot z.re)
            rw [mem_segment_iff_vert (p := z) (q := pt z.re Ylo) rfl, pt_im, max_eq_left hlow] at hw
            have heq : w = pt z.re w.im := Complex.ext hw.1 rfl
            rw [heq]; exact not_mem_R_down hN hz (le_of_not_ge hy) hw.2.2
          · refine seg_in_compl_connects (b := pt z.re Ylo) (fun w hw => ?_) (hseg_bot z.re)
            rw [mem_segment_iff_vert (p := z) (q := pt z.re Ylo) rfl, pt_im, max_eq_right (le_of_not_ge hlow)] at hw
            intro hR; linarith [(mem_R_bounds hN hR).2.2.1, hw.2.2]
  have heq : (R N)ᶜ = connectedComponentIn (R N)ᶜ base :=
    Set.Subset.antisymm hall (connectedComponentIn_subset _ _)
  rw [heq]
  exact ((isConnected_connectedComponentIn_iff.mpr hbase).isPreconnected)

private lemma not_isBounded_compl_R (N : ℕ) (hN : 1 ≤ N) : ¬ Bornology.IsBounded (R N)ᶜ := by
  intro hbc
  have huniv : Bornology.IsBounded (Set.univ : Set ℂ) := by
    have : (Set.univ : Set ℂ) = R N ∪ (R N)ᶜ := (Set.union_compl_self (R N)).symm
    rw [this]
    exact (isBounded_R N hN).union hbc
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp huniv
  have h1 := hC (Set.mem_univ (0 : ℂ)) (Set.mem_univ (pt (|C| + 1) 0))
  have hdist : dist (0 : ℂ) (pt (|C| + 1) 0) = |C| + 1 := by
    rw [dist_zero_left]
    have hpos : 0 ≤ |C| + 1 := by positivity
    have hnorm : ‖pt (|C| + 1) 0‖ = |C| + 1 := by
      have : pt (|C| + 1) 0 = ((|C| + 1 : ℝ) : ℂ) := Complex.ext rfl rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
    exact hnorm
  linarith [le_abs_self C]

private lemma region_eq_R (N : ℕ) (hN : 1 ≤ N) : region (vert N) = R N := by
  ext z
  constructor
  · rintro (hzB | ⟨hznotB, hbdd⟩)
    · exact boundary_subset_R N hN hzB
    · by_contra hznotR
      have hsub : (R N)ᶜ ⊆ (boundary (vert N))ᶜ :=
        Set.compl_subset_compl.mpr (boundary_subset_R N hN)
      have hcc := (isPreconnected_compl_R N hN).subset_connectedComponentIn hznotR hsub
      exact not_isBounded_compl_R N hN (hbdd.subset hcc)
  · intro hzR
    by_cases hzB : z ∈ boundary (vert N)
    · exact Or.inl hzB
    · refine Or.inr ⟨hzB, ?_⟩
      have hC_conn := (isConnected_connectedComponentIn_iff.mpr (show z ∈ (boundary (vert N))ᶜ from hzB)).isPreconnected
      have hU_open := isOpen_R_diff_boundary N hN
      have hV_open := (isClosed_R N).isOpen_compl
      have hdisj : Disjoint (R N \ boundary (vert N)) (R N)ᶜ :=
        Set.disjoint_left.mpr (fun _ ha hb => hb ha.1)
      have hcov : connectedComponentIn (boundary (vert N))ᶜ z ⊆
          (R N \ boundary (vert N)) ∪ (R N)ᶜ := by
        intro w hw
        by_cases hwR : w ∈ R N
        · exact Or.inl ⟨hwR, connectedComponentIn_subset _ _ hw⟩
        · exact Or.inr hwR
      have hne : (connectedComponentIn (boundary (vert N))ᶜ z ∩ (R N \ boundary (vert N))).Nonempty :=
        ⟨z, mem_connectedComponentIn hzB, hzR, hzB⟩
      have hsub := hC_conn.subset_left_of_subset_union hU_open hV_open hdisj hcov hne
      exact (isBounded_R N hN).subset (hsub.trans Set.sdiff_subset)

end RegionCharacterization

section WitnessBound

private lemma sees_of_segment_R {N : ℕ} (hN : 1 ≤ N) {p q : ℂ}
    (h : segment ℝ p q ⊆ R N) : Sees (vert N) p q := by
  unfold Sees
  rw [region_eq_R N hN]
  exact h

private lemma mem_R_of_re_im_nonneg_le_ce {N kz : ℕ} (hN : 1 ≤ N) (hkz : kz < N) {w : ℂ}
    (hx0 : 3 * (kz : ℝ) ≤ w.re) (hx1 : w.re ≤ dx (N - 1))
    (hy0 : 0 ≤ w.im) (hy1 : w.im ≤ ce N kz) : w ∈ R N := by
  by_cases hseam : w.re = 3 * (kz : ℝ)
  · exact mem_R_of_strip0 hkz ⟨le_of_eq hseam.symm, by unfold ax; linarith,
      by linarith [fl_le_neg_one hN (by omega : kz ≤ N)], hy1⟩
  · have hstrict : 3 * (kz : ℝ) < w.re := lt_of_le_of_ne hx0 (Ne.symm hseam)
    obtain ⟨⟨k, hk⟩, hstrip⟩ :=
      strip_of_re hN (by linarith [show (0 : ℝ) ≤ 3 * (kz : ℝ) by positivity]) hx1
    have hw_le_dx : w.re ≤ dx k := by
      rcases hstrip with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact le_trans h (le_of_lt (lt_trans (bx_gt_ax hN k) (bx_lt_dx hN k)))
      · exact le_trans h (le_of_lt (bx_lt_dx hN k))
      · exact h
    have hkz_le_k : kz ≤ k := by
      by_contra hlt
      have hdx_le : dx k ≤ 3 * (kz : ℝ) := by
        rw [dx_eq_three_succ]
        have : ((k + 1 : ℕ) : ℝ) ≤ (kz : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ kz)
        linarith
      linarith
    have hce_le : ce N kz ≤ ce N k := ce_mono hN hkz_le_k
    rcases hstrip with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mem_R_of_strip0 hk ⟨ha, hb, by linarith [fl_le_neg_one hN (by omega : k ≤ N)], by linarith⟩
    · exact mem_R_of_strip1 hk ⟨ha, hb,
        by linarith [fl_le_neg_one hN (by omega : k ≤ N), te_pos hN k], by linarith⟩
    · exact mem_R_of_strip2 hk ⟨ha, hb,
        by linarith [fl_le_neg_one hN (by omega : k + 1 ≤ N)], by linarith⟩

private lemma sees_g1_of_im_nonneg {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ R N) (hy : 0 ≤ z.im) : Sees (vert N) (pt (dx (N - 1)) 0) z := by
  refine sees_of_segment_R hN (fun w hw => ?_)
  obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hw
  simp only [pt_re, pt_im] at hre him
  have hzbd := mem_R_bounds hN hz
  unfold R at hz
  rw [Set.mem_iUnion] at hz
  rcases hz with ⟨⟨kz, hkz⟩, hstripz⟩
  have hzim_le : z.im ≤ ce N kz := by
    rcases hstripz with (h0 | h1) | h2
    · exact h0.2.2.2
    · exact h1.2.2.2
    · exact h2.2.2.2
  have hzre_ge : 3 * (kz : ℝ) ≤ z.re := by
    rcases hstripz with (h0 | h1) | h2
    · exact h0.1
    · have ha := h1.1; unfold ax at ha; linarith
    · have ha := h2.1; have hbx := bx_gt_ax hN kz; unfold ax at hbx; linarith
  have hdx_ge : 3 * (kz : ℝ) ≤ dx (N - 1) := by linarith [hzbd.2.1]
  exact mem_R_of_re_im_nonneg_le_ce hN hkz
    (by nlinarith only [ht0, ht1, hre, hzre_ge, hdx_ge])
    (by nlinarith only [ht0, ht1, hre, hzbd.2.1])
    (by nlinarith only [ht0, ht1, him, hy])
    (by nlinarith only [ht0, ht1, him, hy, hzim_le])

private lemma mem_R_of_re_le_bx_im_ge_fl {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {w : ℂ}
    (hx0 : 0 ≤ w.re) (hx1 : w.re ≤ bx N k) (hy0 : fl N k ≤ w.im) (hy1 : w.im ≤ 0) :
    w ∈ R N := by
  by_cases hax : ax k ≤ w.re
  · exact mem_R_of_strip1 hk ⟨hax, hx1, by linarith [te_pos hN k],
      by linarith [ce_ge_twelve hN k]⟩
  · have hlt_ax : w.re < ax k := lt_of_not_ge hax
    have hdx_le : bx N k ≤ dx (N - 1) := by
      have h1 := bx_lt_dx hN k
      have h2 : dx k ≤ dx (N - 1) := by
        unfold dx; have : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ N - 1)
        linarith
      linarith
    obtain ⟨⟨r, hr⟩, hstrip⟩ := strip_of_re hN hx0 (le_trans hx1 hdx_le)
    have hr_le_k : r ≤ k := by
      by_contra hgt
      have h3r : ax k < 3 * (r : ℝ) := by
        unfold ax
        have : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ r)
        push_cast at this; linarith
      have hw_ge_3r : 3 * (r : ℝ) ≤ w.re := by
        rcases hstrip with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · unfold ax at *; linarith
        · have := bx_gt_ax hN r; unfold ax at *; linarith
      linarith
    by_cases hrk : r = k
    · subst hrk
      rcases hstrip with ⟨ha, hb⟩ | ⟨ha, _⟩ | ⟨ha, _⟩
      · exact mem_R_of_strip0 hr ⟨ha, hb, hy0, by linarith [ce_ge_twelve hN r]⟩
      · linarith
      · linarith [bx_gt_ax hN r]
    · have hr1_le : r + 1 ≤ k := by omega
      have hfl_r1 : fl N (r + 1) ≤ fl N k := fl_mono hN hr1_le
      have hfl_r : fl N r ≤ fl N k := fl_mono hN (by omega)
      rcases hstrip with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact mem_R_of_strip0 hr ⟨ha, hb, by linarith, by linarith [ce_ge_twelve hN r]⟩
      · exact mem_R_of_strip1 hr ⟨ha, hb, by linarith [te_pos hN r], by linarith [ce_ge_twelve hN r]⟩
      · exact mem_R_of_strip2 hr ⟨ha, hb, by linarith, by linarith [ce_ge_twelve hN r]⟩

private lemma mem_R_of_re_le_dx_im_ge_fl1 {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {w : ℂ}
    (hx0 : 0 ≤ w.re) (hx1 : w.re ≤ dx k) (hy0 : fl N (k + 1) ≤ w.im) (hy1 : w.im ≤ 0) :
    w ∈ R N := by
  by_cases hbx : bx N k ≤ w.re
  · exact mem_R_of_strip2 hk ⟨hbx, hx1, hy0, by linarith [ce_ge_twelve hN k]⟩
  · exact mem_R_of_re_le_bx_im_ge_fl hN hk hx0 (le_of_not_ge hbx)
      (le_trans (le_of_lt (fl_strictMono hN (by omega))) hy0) hy1

private lemma sees_g2_of_not_sliver {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ R N) (hy : z.im < 0) (hnot : ∀ k : Fin N, ¬ InSliver N k.val z) :
    Sees (vert N) (pt 0 0) z := by
  refine sees_of_segment_R hN (fun w hw => ?_)
  obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hw
  simp only [pt_re, pt_im] at hre him
  have hwre : w.re = t * z.re := by linarith
  have hwim : w.im = t * z.im := by linarith
  have hzbd := mem_R_bounds hN hz
  have hwre0 : 0 ≤ w.re := by rw [hwre]; exact mul_nonneg ht0 hzbd.1
  have hwre_le : w.re ≤ z.re := by rw [hwre]; nlinarith only [ht1, hzbd.1]
  have hwim_le : w.im ≤ 0 := by rw [hwim]; exact mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_lt hy)
  have hwim_ge : z.im ≤ w.im := by rw [hwim]; nlinarith only [ht1, hy]
  unfold R at hz
  rw [Set.mem_iUnion] at hz
  rcases hz with ⟨⟨k, hk⟩, (h0 | h1) | h2⟩
  · exact mem_R_of_re_le_bx_im_ge_fl hN hk hwre0
      (le_trans hwre_le (le_trans h0.2.1 (le_of_lt (bx_gt_ax hN k))))
      (le_trans h0.2.2.1 hwim_ge) hwim_le
  · by_cases hfl : fl N k ≤ z.im
    · exact mem_R_of_re_le_bx_im_ge_fl hN hk hwre0 (le_trans hwre_le h1.2.1)
        (le_trans hfl hwim_ge) hwim_le
    · have hlt_fl : z.im < fl N k := lt_of_not_ge hfl
      have hns := hnot ⟨k, hk⟩
      unfold InSliver at hns
      have hineq : ax k * (fl N k - z.im) ≤ (-fl N k) * (z.re - ax k) := by
        by_contra hlt
        exact hns ⟨h1.1, h1.2.1, h1.2.2.1, hlt_fl, lt_of_not_ge hlt⟩
      by_cases hw_ax : ax k ≤ w.re
      · exact mem_R_of_strip1 hk ⟨hw_ax, le_trans hwre_le h1.2.1,
          le_trans h1.2.2.1 hwim_ge, by linarith [ce_ge_twelve hN k]⟩
      · have hprod : (-fl N k) * z.re ≥ ax k * (-z.im) := by linarith
        have hfl_neg : fl N k < 0 := by linarith [fl_le_neg_one hN (by omega : k ≤ N)]
        have hzre_pos : 0 < z.re := by
          have ha := h1.1; unfold ax at ha
          have : (0 : ℝ) ≤ (k : ℝ) := by positivity
          linarith
        have hax_pos : 0 < ax k := by unfold ax; positivity
        have hwim_ge_fl : fl N k ≤ w.im := by
          have ht_le : t * z.re ≤ ax k := by linarith
          have h1' : (-z.im) * (t * z.re) ≤ (-z.im) * ax k :=
            mul_le_mul_of_nonneg_left ht_le (by linarith)
          have h2' : (-z.im) * ax k ≤ (-fl N k) * z.re := by linarith
          have h3' : t * (-z.im) * z.re ≤ (-fl N k) * z.re := by linarith
          have h4' : t * (-z.im) ≤ -fl N k := by nlinarith only [h3', hzre_pos]
          linarith
        exact mem_R_of_re_le_bx_im_ge_fl hN hk hwre0 (le_trans hwre_le h1.2.1) hwim_ge_fl hwim_le
  · exact mem_R_of_re_le_dx_im_ge_fl1 hN hk hwre0 (le_trans hwre_le h2.2.1)
      (le_trans h2.2.2.1 hwim_ge) hwim_le

private lemma sliver_re_close {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {z : ℂ}
    (hz : InSliver N k z) : z.re - ax k < tw N k / 4 := by
  have h1 := hz.2.2.2.2
  have hfl_le : fl N k ≤ -1 := fl_le_neg_one hN (by omega)
  have hneg : 1 ≤ -fl N k := by linarith
  have hdiff_le : fl N k - z.im ≤ te N k := by linarith [hz.2.2.1]
  have hax_pos : 0 < ax k := by unfold ax; positivity
  have hax_le : ax k ≤ 3 * (N : ℝ) := by
    unfold ax
    have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    push_cast at this; linarith
  have hte_pos := te_pos hN k
  have h3 : z.re - ax k ≤ (-fl N k) * (z.re - ax k) := by nlinarith only [hneg, hz.1]
  have h4 : ax k * (fl N k - z.im) ≤ 3 * (N : ℝ) * te N k := by
    nlinarith only [hax_pos, hax_le, hdiff_le, hte_pos, hz.2.2.2.1]
  have h5 : 3 * (N : ℝ) * te N k = tw N k / 4 := by
    unfold te
    have hNr : (N : ℝ) ≠ 0 := (N_pos_real hN).ne'
    field_simp
    ring
  linarith

private lemma sliver_ray_at_bx {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {z : ℂ}
    (hz : InSliver N k z) :
    fl N (k + 1) ≤ z.im + sl N k * (bx N k - z.re) ∧
      z.im + sl N k * (bx N k - z.re) < 0 := by
  have hclose := sliver_re_close hN hk hz
  have hmul := tw_mul_sl hN k
  have hsl := sl_pos hN k
  have hNr := N_pos_real hN
  have hNr1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hte_bound : te N k ≤ 1 / (8 * (N : ℝ)) := by
    have h1 : te N k = 3 / (24 * (N : ℝ) * (N : ℝ) * sl N k) := by
      unfold te tw; field_simp; ring
    rw [h1]
    have hsl4 := sl_ge_four hN k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hN2 : (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith only [hNr1]
    nlinarith only [hNr, hNr1, hN2, hsl4]
  have hbx_sub : bx N k - z.re > 3 / 4 * tw N k := by unfold bx; linarith
  have hstep := fl_step hN k
  constructor
  · have hmul1 : sl N k * (bx N k - z.re) ≥ sl N k * (3 / 4 * tw N k) :=
      mul_le_mul_of_nonneg_left (le_of_lt hbx_sub) (le_of_lt hsl)
    have hval : sl N k * (3 / 4 * tw N k) = 9 / (8 * (N : ℝ)) := by
      have : sl N k * (3 / 4 * tw N k) = 3 / 4 * (tw N k * sl N k) := by ring
      rw [this, hmul]; field_simp; ring
    have hfl_add : fl N (k + 1) = fl N k + 1 / (N : ℝ) := by linarith
    have hfrac : 1 / (N : ℝ) = 8 / (8 * (N : ℝ)) := by field_simp
    have hdiff : 9 / (8 * (N : ℝ)) - 1 / (8 * (N : ℝ)) = 8 / (8 * (N : ℝ)) := by ring
    linarith [hz.2.2.1]
  · have hbx_le : bx N k - z.re ≤ tw N k := by unfold bx; linarith [hz.1]
    have hmul2 : sl N k * (bx N k - z.re) ≤ sl N k * tw N k :=
      mul_le_mul_of_nonneg_left hbx_le (le_of_lt hsl)
    have hfl_k : fl N k ≤ -1 - 1 / (N : ℝ) := by
      unfold fl
      have hkr : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      push_cast at hkr
      have hdiv : ((k : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hNr).mpr hkr
      have : (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) = ((k : ℝ) + 1) / (N : ℝ) := by ring
      linarith
    have hhalf : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; linarith
    have h32 : 3 / (2 * (N : ℝ)) - 1 / (N : ℝ) = 1 / (2 * (N : ℝ)) := by field_simp; ring
    linarith [hz.2.2.2.1]

private lemma sliver_ray_at_dx {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {z : ℂ}
    (hz : InSliver N k z) :
    0 < z.im + sl N k * (dx k - z.re) ∧ z.im + sl N k * (dx k - z.re) < ce N k := by
  have hdx_sub_lo : 3 / 2 < dx k - z.re := by
    have htw := tw_lt_half hN k
    have hbx : bx N k = ax k + tw N k := rfl
    have hda : dx k - ax k = 2 := by unfold dx ax; ring
    linarith [hz.2.1]
  have hdx_sub_hi : dx k - z.re ≤ 2 := by
    have hda : dx k - ax k = 2 := by unfold dx ax; ring
    linarith [hz.1]
  have hsl4 := sl_ge_four hN k
  have hzim_lo : -3 < z.im := by linarith [hz.2.2.1, fl_ge_neg_two (N := N) k, te_lt_one_div_24 hN k]
  have hzim_hi : z.im < 0 := by linarith [hz.2.2.2.1, fl_le_neg_one hN (by omega : k ≤ N)]
  constructor
  · nlinarith only [hdx_sub_lo, hsl4, hzim_lo]
  · unfold ce; nlinarith only [hdx_sub_hi, hsl4, hzim_hi]

private lemma sliver_ray_upper_later {N i r : ℕ} (hN : 1 ≤ N) (hir : i < r) (hr : r < N)
    {z : ℂ} (hz : InSliver N i z) :
    z.im + sl N i * (dx r - z.re) < sl N r / 2 := by
  have hzim_hi : z.im < 0 := by linarith [hz.2.2.2.1, fl_le_neg_one hN (by omega : i ≤ N)]
  have hdx_le : dx r - z.re ≤ 3 * (N : ℝ) := by
    have h1 : 1 ≤ ax i := by
      unfold ax; have : (0 : ℝ) ≤ (i : ℝ) := by positivity
      linarith
    have h2 : dx r ≤ 3 * (N : ℝ) := by
      unfold dx
      have : ((r + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr
      push_cast at this; linarith
    linarith [hz.1]
  have hsl_i := sl_pos hN i
  have hsl_r := sl_mul_le hN hir
  unfold M at hsl_r
  nlinarith only [hzim_hi, hdx_le, hsl_i, hsl_r]

private lemma sliver_ray_in_R {N i j : ℕ} (hN : 1 ≤ N) (hij : i ≤ j) (hj : j < N)
    {z : ℂ} (hz : InSliver N i z) {x_end : ℝ} (hlo : z.re ≤ x_end) (hhi : x_end ≤ dx j) :
    segment ℝ z (pt x_end (z.im + sl N i * (x_end - z.re))) ⊆ R N := by
  intro w hw
  obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hw
  simp only [pt_re, pt_im] at hre him
  have hw_on_line : w.im = z.im + sl N i * (w.re - z.re) := by rw [hre, him]; ring
  have hw_ge_z : z.re ≤ w.re := by nlinarith only [ht0, ht1, hre, hlo]
  have hw_le_end : w.re ≤ x_end := by nlinarith only [ht0, ht1, hre, hlo]
  have hsl := sl_pos hN i
  have hbx := sliver_ray_at_bx hN (by omega : i < N) hz
  have hdx := sliver_ray_at_dx hN (by omega : i < N) hz
  by_cases h1 : w.re ≤ bx N i
  · exact mem_R_of_strip1 (by omega : i < N)
      ⟨le_trans hz.1 hw_ge_z, h1,
        by linarith [hz.2.2.1, mul_nonneg (le_of_lt hsl) (sub_nonneg.mpr hw_ge_z)],
        by linarith [hbx.2, ce_ge_twelve hN i, mul_le_mul_of_nonneg_left (sub_le_sub_right h1 z.re) (le_of_lt hsl)]⟩
  · by_cases h2 : w.re ≤ dx i
    · have hge_bx : bx N i ≤ w.re := le_of_not_ge h1
      exact mem_R_of_strip2 (by omega : i < N)
        ⟨hge_bx, h2,
          by linarith [hbx.1, mul_le_mul_of_nonneg_left (sub_le_sub_right hge_bx z.re) (le_of_lt hsl)],
          by linarith [hdx.2, mul_le_mul_of_nonneg_left (sub_le_sub_right h2 z.re) (le_of_lt hsl)]⟩
    · have hgt_di : dx i < w.re := lt_of_not_ge h2
      have hw_pos_im : 0 ≤ w.im := by
        linarith [hdx.1, mul_le_mul_of_nonneg_left (sub_le_sub_right (le_of_lt hgt_di) z.re) (le_of_lt hsl)]
      have hw_le_dxN : w.re ≤ dx (N - 1) := by
        have hdj : dx j ≤ dx (N - 1) := by
          unfold dx; have : (j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ N - 1)
          linarith
        linarith
      obtain ⟨⟨r, hr⟩, hstrip⟩ := strip_of_re hN (by
        have ha := hz.1; unfold ax at ha
        have : (0 : ℝ) ≤ (i : ℝ) := by positivity
        linarith) hw_le_dxN
      have hw_le_dr : w.re ≤ dx r := by
        rcases hstrip with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact le_trans h (le_of_lt (lt_trans (bx_gt_ax hN r) (bx_lt_dx hN r)))
        · exact le_trans h (le_of_lt (bx_lt_dx hN r))
        · exact h
      have hir : i < r := by
        by_contra hle
        have hle' : r ≤ i := by omega
        have hdr_le : dx r ≤ dx i := by
          unfold dx; have : (r : ℝ) ≤ (i : ℝ) := by exact_mod_cast hle'
          linarith
        linarith
      have hupper := sliver_ray_upper_later hN hir hr hz
      have hw_le_cer : w.im ≤ ce N r := by
        have hline : w.im ≤ z.im + sl N i * (dx r - z.re) := by
          rw [hw_on_line]
          linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hw_le_dr z.re) (le_of_lt hsl)]
        unfold ce; linarith [sl_pos hN r]
      rcases hstrip with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact mem_R_of_strip0 hr ⟨ha, hb, by linarith [fl_le_neg_one hN (by omega : r ≤ N)], hw_le_cer⟩
      · exact mem_R_of_strip1 hr ⟨ha, hb,
          by linarith [fl_le_neg_one hN (by omega : r ≤ N), te_pos hN r], hw_le_cer⟩
      · exact mem_R_of_strip2 hr ⟨ha, hb,
          by linarith [fl_le_neg_one hN (by omega : r + 1 ≤ N)], hw_le_cer⟩

private lemma sliver_pair_common_view {N i j : ℕ} (hN : 1 ≤ N) (hi : i < N) (hj : j < N)
    {z₁ z₂ : ℂ} (h1 : InSliver N i z₁) (h2 : InSliver N j z₂) :
    ∃ w : ℂ, Sees (vert N) z₁ w ∧ Sees (vert N) z₂ w := by
  wlog hij : i ≤ j generalizing i j z₁ z₂
  · obtain ⟨w, hw2, hw1⟩ := this hj hi h2 h1 (by omega)
    exact ⟨w, hw1, hw2⟩
  by_cases heq : i = j
  · subst heq
    refine ⟨z₂, sees_of_segment_R hN ?_, sees_of_segment_R hN ?_⟩
    · have hz1 : z₁ ∈ strip1 N i := ⟨h1.1, h1.2.1, h1.2.2.1,
        by linarith [h1.2.2.2.1, fl_le_neg_one hN (by omega : i ≤ N), ce_ge_twelve hN i]⟩
      have hz2 : z₂ ∈ strip1 N i := ⟨h2.1, h2.2.1, h2.2.2.1,
        by linarith [h2.2.2.2.1, fl_le_neg_one hN (by omega : i ≤ N), ce_ge_twelve hN i]⟩
      exact ((convex_rect _ _ _ _).segment_subset hz1 hz2).trans (fun _ hw => mem_R_of_strip1 hi hw)
    · rw [segment_same]
      intro _ hw; rw [Set.mem_singleton_iff] at hw; subst hw
      exact mem_R_of_strip1 hi ⟨h2.1, h2.2.1, h2.2.2.1,
        by linarith [h2.2.2.2.1, fl_le_neg_one hN (by omega : i ≤ N), ce_ge_twelve hN i]⟩
  · have hilt : i < j := lt_of_le_of_ne hij heq
    have hsl_lt := sl_strictMono hN hilt
    have hden : 0 < sl N j - sl N i := by linarith
    let xstar := ((sl N j * z₂.re - z₂.im) - (sl N i * z₁.re - z₁.im)) / (sl N j - sl N i)
    let ystar := z₁.im + sl N i * (xstar - z₁.re)
    have hyeq : ystar = z₂.im + sl N j * (xstar - z₂.re) := by
      dsimp only [ystar, xstar]
      have hne : sl N j - sl N i ≠ 0 := hden.ne'
      field_simp
      ring
    -- Show bx N j < xstar < dx j
    have hL1_bx : 0 < z₁.im + sl N i * (bx N j - z₁.re) := by
      have hdx_i := (sliver_ray_at_dx hN hi h1).1
      have hdi_lt_bj : dx i < bx N j := by
        have hdi_le : dx i < ax j := by
          unfold dx ax
          have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hilt
          push_cast at this; linarith
        linarith [bx_gt_ax hN j]
      have hsl_i := sl_pos hN i
      nlinarith only [hdx_i, hdi_lt_bj, hsl_i]
    have hL2_bx : z₂.im + sl N j * (bx N j - z₂.re) < 0 := (sliver_ray_at_bx hN hj h2).2
    have hbx_lt_x : bx N j < xstar := by
      dsimp only [xstar]
      rw [lt_div_iff₀ hden]
      linarith
    have hL1_dx : z₁.im + sl N i * (dx j - z₁.re) < sl N j / 2 :=
      sliver_ray_upper_later hN hilt hj h1
    have hL2_dx : sl N j / 2 < z₂.im + sl N j * (dx j - z₂.re) := by
      have hdx_sub : 3 / 2 < dx j - z₂.re := by
        have htw := tw_lt_half hN j
        have hda : dx j - ax j = 2 := by unfold dx ax; ring
        have hbx : bx N j = ax j + tw N j := rfl
        linarith [h2.2.1]
      have hzim_lo : -3 < z₂.im := by linarith [h2.2.2.1, fl_ge_neg_two (N := N) j, te_lt_one_div_24 hN j]
      have hsl_j : 80 ≤ sl N j := by
        have h1' := sl_mul_le hN (show 0 < j by omega)
        have h2' := sl_ge_four hN 0
        have h3' := M_ge hN
        nlinarith only [h1', h2', h3']
      nlinarith only [hdx_sub, hzim_lo, hsl_j]
    have hx_lt_dx : xstar < dx j := by
      dsimp only [xstar]
      rw [div_lt_iff₀ hden]
      linarith
    refine ⟨pt xstar ystar, sees_of_segment_R hN ?_, sees_of_segment_R hN ?_⟩
    · have hz1_le : z₁.re ≤ xstar := by
        have h1' : z₁.re ≤ bx N i := h1.2.1
        have h2' : bx N i < dx i := bx_lt_dx hN i
        have h3' : dx i < ax j := by
          unfold dx ax
          have : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hilt
          push_cast at this; linarith
        linarith [bx_gt_ax hN j]
      exact sliver_ray_in_R hN hij hj h1 hz1_le (le_of_lt hx_lt_dx)
    · rw [hyeq]
      exact sliver_ray_in_R hN (le_refl j) hj h2 (le_trans h2.2.1 (le_of_lt hbx_lt_x)) (le_of_lt hx_lt_dx)

private lemma witness_card_le_three (N : ℕ) (hN : 1 ≤ N) {W : Finset ℂ}
    (hW : IsWitnessSet (vert N) W) : W.card ≤ 3 := by
  classical
  let W1 := W.filter (fun z => 0 ≤ z.im)
  let W2 := W.filter (fun z => z.im < 0 ∧ ∀ k : Fin N, ¬ InSliver N k.val z)
  let W3 := W.filter (fun z => ∃ k : Fin N, InSliver N k.val z)
  have hcov : W ⊆ W1 ∪ (W2 ∪ W3) := by
    intro z hz
    simp only [W1, W2, W3, Finset.mem_union, Finset.mem_filter]
    by_cases hy : 0 ≤ z.im
    · exact Or.inl ⟨hz, hy⟩
    · by_cases hsl : ∃ k : Fin N, InSliver N k.val z
      · exact Or.inr (Or.inr ⟨hz, hsl⟩)
      · exact Or.inr (Or.inl ⟨hz, lt_of_not_ge hy, fun k => fun hk => hsl ⟨k, hk⟩⟩)
  have hc1 : W1.card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    by_contra hne
    simp only [W1, Finset.mem_filter] at ha hb
    have haR : a ∈ R N := region_eq_R N hN ▸ hW.1 ha.1
    have hbR : b ∈ R N := region_eq_R N hN ▸ hW.1 hb.1
    have hsa := sees_g1_of_im_nonneg hN haR ha.2
    have hsb := sees_g1_of_im_nonneg hN hbR hb.2
    rw [Sees, segment_symm] at hsa hsb
    exact hW.2 a ha.1 b hb.1 hne (pt (dx (N - 1)) 0) ⟨hsa, hsb⟩
  have hc2 : W2.card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    by_contra hne
    simp only [W2, Finset.mem_filter] at ha hb
    have haR : a ∈ R N := region_eq_R N hN ▸ hW.1 ha.1
    have hbR : b ∈ R N := region_eq_R N hN ▸ hW.1 hb.1
    have hsa := sees_g2_of_not_sliver hN haR ha.2.1 ha.2.2
    have hsb := sees_g2_of_not_sliver hN hbR hb.2.1 hb.2.2
    rw [Sees, segment_symm] at hsa hsb
    exact hW.2 a ha.1 b hb.1 hne (pt 0 0) ⟨hsa, hsb⟩
  have hc3 : W3.card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    by_contra hne
    simp only [W3, Finset.mem_filter] at ha hb
    rcases ha.2 with ⟨⟨i, hi⟩, hsi⟩
    rcases hb.2 with ⟨⟨j, hj⟩, hsj⟩
    obtain ⟨w, hwa, hwb⟩ := sliver_pair_common_view hN hi hj hsi hsj
    exact hW.2 a ha.1 b hb.1 hne w ⟨hwa, hwb⟩
  have hle1 := Finset.card_le_card hcov
  have hle2 := Finset.card_union_le W1 (W2 ∪ W3)
  have hle3 := Finset.card_union_le W2 W3
  omega

end WitnessBound

section GuardBound

private lemma only_strip0_of_open_re {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {w : ℂ}
    (hw : w ∈ R N) (hx0 : 3 * (k : ℝ) < w.re) (hx1 : w.re < ax k) :
    fl N k ≤ w.im := by
  unfold R at hw
  rw [Set.mem_iUnion] at hw
  rcases hw with ⟨⟨r, hr⟩, hstrip⟩
  have hrk : r = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdr : dx r ≤ 3 * (k : ℝ) := by
        rw [dx_eq_three_succ]
        have : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith
      have hwle : w.re ≤ dx r := by
        rcases hstrip with (h0 | h1) | h2
        · exact le_trans h0.2.1 (le_of_lt (lt_trans (bx_gt_ax hN r) (bx_lt_dx hN r)))
        · exact le_trans h1.2.1 (le_of_lt (bx_lt_dx hN r))
        · exact h2.2.1
      linarith
    · have h3r : ax k < 3 * (r : ℝ) := by
        unfold ax
        have : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hgt
        push_cast at this; linarith
      have hwge : 3 * (r : ℝ) ≤ w.re := by
        rcases hstrip with (h0 | h1) | h2
        · exact h0.1
        · have ha := h1.1; unfold ax at ha; linarith
        · have ha := h2.1; have hbx := bx_gt_ax hN r; unfold ax at hbx; linarith
      linarith
  subst hrk
  rcases hstrip with (h0 | h1) | h2
  · exact h0.2.2.1
  · linarith [h1.1]
  · linarith [h2.1, bx_gt_ax hN r]

private lemma only_strip2_of_open_re {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {w : ℂ}
    (hw : w ∈ R N) (hx0 : bx N k < w.re) (hx1 : w.re < dx k) :
    fl N (k + 1) ≤ w.im ∧ w.im ≤ ce N k := by
  unfold R at hw
  rw [Set.mem_iUnion] at hw
  rcases hw with ⟨⟨r, hr⟩, hstrip⟩
  have hrk : r = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdr : dx r < bx N k := by
        have h1 : dx r < ax k := by
          unfold dx ax
          have : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
          push_cast at this; linarith
        linarith [bx_gt_ax hN k]
      have hwle : w.re ≤ dx r := by
        rcases hstrip with (h0 | h1) | h2
        · exact le_trans h0.2.1 (le_of_lt (lt_trans (bx_gt_ax hN r) (bx_lt_dx hN r)))
        · exact le_trans h1.2.1 (le_of_lt (bx_lt_dx hN r))
        · exact h2.2.1
      linarith
    · have h3r : dx k ≤ 3 * (r : ℝ) := by
        rw [dx_eq_three_succ]
        have : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hgt
        linarith
      have hwge : 3 * (r : ℝ) ≤ w.re := by
        rcases hstrip with (h0 | h1) | h2
        · exact h0.1
        · have ha := h1.1; unfold ax at ha; linarith
        · have ha := h2.1; have hbx := bx_gt_ax hN r; unfold ax at hbx; linarith
      linarith
  subst hrk
  rcases hstrip with (h0 | h1) | h2
  · linarith [h0.2.1, bx_gt_ax hN r]
  · linarith [h1.2.1]
  · exact ⟨h2.2.2.1, h2.2.2.2⟩

private lemma guard_re_ge {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {g : ℂ}
    (hsee : Sees (vert N) g (corner N k)) : ax k ≤ g.re := by
  by_contra hlt
  have hglt : g.re < ax k := lt_of_not_ge hlt
  have hseg : segment ℝ (corner N k) g ⊆ R N := by
    rw [segment_symm, ← region_eq_R N hN]; exact hsee
  have hte := te_pos hN k
  have hdx_pos : 0 < ax k - g.re := by linarith
  let t := min (1 / 2) (min (1 / (2 * (ax k - g.re))) (te N k / (2 * (|g.im - (fl N k - te N k)| + 1))))
  have ht_pos : 0 < t := by
    dsimp only [t]
    refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let w := pt ((1 - t) * ax k + t * g.re) ((1 - t) * (fl N k - te N k) + t * g.im)
  have hw_mem : w ∈ R N := hseg (mem_segment_of_param (le_of_lt ht_pos) ht_le1)
  have hw_lt : w.re < ax k := by simp only [w, pt_re]; linarith [mul_pos ht_pos hdx_pos]
  have hw_gt : 3 * (k : ℝ) < w.re := by
    have ht1 : t ≤ 1 / (2 * (ax k - g.re)) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmul : t * (ax k - g.re) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right ht1 (le_of_lt hdx_pos)
      have hne : ax k - g.re ≠ 0 := hdx_pos.ne'
      have heq : 1 / (2 * (ax k - g.re)) * (ax k - g.re) = 1 / 2 := by field_simp
      linarith
    simp only [w, pt_re]; unfold ax at *; linarith
  have hw_im_lt : w.im < fl N k := by
    have ht2 : t ≤ te N k / (2 * (|g.im - (fl N k - te N k)| + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hden_pos : 0 < |g.im - (fl N k - te N k)| + 1 := by positivity
    have hmul : t * (|g.im - (fl N k - te N k)| + 1) ≤ te N k / 2 := by
      have := mul_le_mul_of_nonneg_right ht2 (le_of_lt hden_pos)
      have hne : |g.im - (fl N k - te N k)| + 1 ≠ 0 := hden_pos.ne'
      have heq : te N k / (2 * (|g.im - (fl N k - te N k)| + 1)) * (|g.im - (fl N k - te N k)| + 1) =
          te N k / 2 := by field_simp
      linarith
    have hdiff : t * (g.im - (fl N k - te N k)) ≤ t * (|g.im - (fl N k - te N k)| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (g.im - (fl N k - te N k))]) (le_of_lt ht_pos)
    simp only [w, pt_im]; linarith
  linarith [only_strip0_of_open_re hN hk hw_mem hw_gt hw_lt]

private lemma guard_lower_slope {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {g : ℂ}
    (hsee : Sees (vert N) g (corner N k)) (hgt : bx N k < g.re) :
    2 / 3 * sl N k * (g.re - ax k) ≤ g.im - (fl N k - te N k) := by
  have hseg : segment ℝ (corner N k) g ⊆ R N := by
    rw [segment_symm, ← region_eq_R N hN]; exact hsee
  have hax_lt_bx := bx_gt_ax hN k
  have hgx : 0 < g.re - ax k := by linarith
  let t0 := (bx N k - ax k) / (g.re - ax k)
  let y0 := (1 - t0) * (fl N k - te N k) + t0 * g.im
  have hy0_ge : fl N (k + 1) ≤ y0 := by
    by_contra hlt
    have hgap : 0 < fl N (k + 1) - y0 := by linarith
    have ht0_lt1 : t0 < 1 := (div_lt_one hgx).mpr (by linarith)
    have hbx_lt_dx := bx_lt_dx hN k
    let δ := min ((1 - t0) / 2)
      (min ((dx k - bx N k) / (2 * (g.re - ax k)))
        ((fl N (k + 1) - y0) / (2 * (|g.im - (fl N k - te N k)| + 1))))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; refine lt_min (by linarith) (lt_min (by positivity) (by positivity))
    have ht0_pos : 0 < t0 := by dsimp only [t0]; positivity
    have ht_le1 : t0 + δ ≤ 1 := by
      have : δ ≤ (1 - t0) / 2 := min_le_left _ _
      linarith
    let w := pt ((1 - (t0 + δ)) * ax k + (t0 + δ) * g.re)
      ((1 - (t0 + δ)) * (fl N k - te N k) + (t0 + δ) * g.im)
    have hw_mem : w ∈ R N := hseg (mem_segment_of_param (by linarith) ht_le1)
    have ht0_re : (1 - t0) * ax k + t0 * g.re = bx N k := by
      dsimp only [t0]; have hne : g.re - ax k ≠ 0 := hgx.ne'; field_simp; ring
    have hw_re : w.re = bx N k + δ * (g.re - ax k) := by
      simp only [w, pt_re]; linarith
    have hw_gt_bx : bx N k < w.re := by rw [hw_re]; linarith [mul_pos hδ_pos hgx]
    have hw_lt_dx : w.re < dx k := by
      have hδ1 : δ ≤ (dx k - bx N k) / (2 * (g.re - ax k)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul : δ * (g.re - ax k) ≤ (dx k - bx N k) / 2 := by
        have := mul_le_mul_of_nonneg_right hδ1 (le_of_lt hgx)
        have hne : g.re - ax k ≠ 0 := hgx.ne'
        have heq : (dx k - bx N k) / (2 * (g.re - ax k)) * (g.re - ax k) = (dx k - bx N k) / 2 := by
          field_simp
        linarith
      linarith
    have hw_im_lt : w.im < fl N (k + 1) := by
      have hδ2 : δ ≤ (fl N (k + 1) - y0) / (2 * (|g.im - (fl N k - te N k)| + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hden_pos : 0 < |g.im - (fl N k - te N k)| + 1 := by positivity
      have hmul : δ * (|g.im - (fl N k - te N k)| + 1) ≤ (fl N (k + 1) - y0) / 2 := by
        have := mul_le_mul_of_nonneg_right hδ2 (le_of_lt hden_pos)
        have hne : |g.im - (fl N k - te N k)| + 1 ≠ 0 := hden_pos.ne'
        have heq : (fl N (k + 1) - y0) / (2 * (|g.im - (fl N k - te N k)| + 1)) *
            (|g.im - (fl N k - te N k)| + 1) = (fl N (k + 1) - y0) / 2 := by field_simp
        linarith
      have hwi : w.im = y0 + δ * (g.im - (fl N k - te N k)) := by
        simp only [w, pt_im, y0]; ring
      have hdiff : δ * (g.im - (fl N k - te N k)) ≤ δ * (|g.im - (fl N k - te N k)| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (g.im - (fl N k - te N k))]) (le_of_lt hδ_pos)
      linarith
    linarith [(only_strip2_of_open_re hN hk hw_mem hw_gt_bx hw_lt_dx).1]
  have hy0_eq : y0 - (fl N k - te N k) = (g.im - (fl N k - te N k)) * tw N k / (g.re - ax k) := by
    dsimp only [y0, t0]
    have hba : bx N k - ax k = tw N k := by unfold bx; ring
    rw [hba]
    have hne : g.re - ax k ≠ 0 := hgx.ne'
    field_simp
    ring
  have h1 : fl N (k + 1) - (fl N k - te N k) ≤ (g.im - (fl N k - te N k)) * tw N k / (g.re - ax k) := by
    linarith
  have h2 : 1 / (N : ℝ) ≤ (g.im - (fl N k - te N k)) * tw N k / (g.re - ax k) := by
    linarith [fl_step hN k, te_pos hN k]
  have h3 : 1 / (N : ℝ) * (g.re - ax k) ≤ (g.im - (fl N k - te N k)) * tw N k := by
    exact (le_div_iff₀ hgx).mp h2
  have h4 : 2 / 3 * sl N k * tw N k = 1 / (N : ℝ) := by
    have := tw_mul_sl hN k
    have hNr : (N : ℝ) ≠ 0 := (N_pos_real hN).ne'
    calc 2 / 3 * sl N k * tw N k = 2 / 3 * (tw N k * sl N k) := by ring
      _ = 2 / 3 * (3 / (2 * (N : ℝ))) := by rw [this]
      _ = 1 / (N : ℝ) := by field_simp
  have h5 : (2 / 3 * sl N k * (g.re - ax k)) * tw N k ≤ (g.im - (fl N k - te N k)) * tw N k := by
    have : (2 / 3 * sl N k * (g.re - ax k)) * tw N k = (2 / 3 * sl N k * tw N k) * (g.re - ax k) := by ring
    rw [this, h4]; exact h3
  exact le_of_mul_le_mul_right h5 (tw_pos hN k)

private lemma guard_upper_slope {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {g : ℂ}
    (hsee : Sees (vert N) g (corner N k)) (hgt : dx k < g.re) :
    g.im ≤ 2 * sl N k * (g.re - ax k) := by
  have hseg : segment ℝ (corner N k) g ⊆ R N := by
    rw [segment_symm, ← region_eq_R N hN]; exact hsee
  have hda : dx k - ax k = 2 := by unfold dx ax; ring
  have hgx : 0 < g.re - ax k := by linarith
  let t0 := 2 / (g.re - ax k)
  let y0 := (1 - t0) * (fl N k - te N k) + t0 * g.im
  have hy0_le : y0 ≤ ce N k := by
    by_contra hgt_ce
    have hgap : 0 < y0 - ce N k := by linarith
    have ht0_pos : 0 < t0 := by dsimp only [t0]; positivity
    have ht0_lt1 : t0 < 1 := (div_lt_one hgx).mpr (by linarith)
    have hbx_lt_dx := bx_lt_dx hN k
    let δ := min (t0 / 2)
      (min ((dx k - bx N k) / (2 * (g.re - ax k)))
        ((y0 - ce N k) / (2 * (|g.im - (fl N k - te N k)| + 1))))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; refine lt_min (by linarith) (lt_min (by positivity) (by positivity))
    have ht_nonneg : 0 ≤ t0 - δ := by have : δ ≤ t0 / 2 := min_le_left _ _; linarith
    have ht_le1 : t0 - δ ≤ 1 := by linarith
    let w := pt ((1 - (t0 - δ)) * ax k + (t0 - δ) * g.re)
      ((1 - (t0 - δ)) * (fl N k - te N k) + (t0 - δ) * g.im)
    have hw_mem : w ∈ R N := hseg (mem_segment_of_param ht_nonneg ht_le1)
    have ht0_re : (1 - t0) * ax k + t0 * g.re = dx k := by
      dsimp only [t0]; have hne : g.re - ax k ≠ 0 := hgx.ne'
      field_simp; rw [show dx k = ax k + 2 by linarith]; ring
    have hw_re : w.re = dx k - δ * (g.re - ax k) := by
      simp only [w, pt_re]; linarith
    have hw_lt_dx : w.re < dx k := by rw [hw_re]; linarith [mul_pos hδ_pos hgx]
    have hw_gt_bx : bx N k < w.re := by
      have hδ1 : δ ≤ (dx k - bx N k) / (2 * (g.re - ax k)) :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hmul : δ * (g.re - ax k) ≤ (dx k - bx N k) / 2 := by
        have := mul_le_mul_of_nonneg_right hδ1 (le_of_lt hgx)
        have hne : g.re - ax k ≠ 0 := hgx.ne'
        have heq : (dx k - bx N k) / (2 * (g.re - ax k)) * (g.re - ax k) = (dx k - bx N k) / 2 := by
          field_simp
        linarith
      linarith
    have hw_im_gt : ce N k < w.im := by
      have hδ2 : δ ≤ (y0 - ce N k) / (2 * (|g.im - (fl N k - te N k)| + 1)) :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hden_pos : 0 < |g.im - (fl N k - te N k)| + 1 := by positivity
      have hmul : δ * (|g.im - (fl N k - te N k)| + 1) ≤ (y0 - ce N k) / 2 := by
        have := mul_le_mul_of_nonneg_right hδ2 (le_of_lt hden_pos)
        have hne : |g.im - (fl N k - te N k)| + 1 ≠ 0 := hden_pos.ne'
        have heq : (y0 - ce N k) / (2 * (|g.im - (fl N k - te N k)| + 1)) *
            (|g.im - (fl N k - te N k)| + 1) = (y0 - ce N k) / 2 := by field_simp
        linarith
      have hwi : w.im = y0 - δ * (g.im - (fl N k - te N k)) := by
        simp only [w, pt_im, y0]; ring
      have hdiff : δ * (g.im - (fl N k - te N k)) ≤ δ * (|g.im - (fl N k - te N k)| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (g.im - (fl N k - te N k))]) (le_of_lt hδ_pos)
      linarith
    linarith [(only_strip2_of_open_re hN hk hw_mem hw_gt_bx hw_lt_dx).2]
  have hy0_eq : (y0 - (fl N k - te N k)) * (g.re - ax k) = 2 * (g.im - (fl N k - te N k)) := by
    dsimp only [y0, t0]
    have hne : g.re - ax k ≠ 0 := hgx.ne'
    field_simp
    ring
  have hce_bound : ce N k - (fl N k - te N k) ≤ 4 * sl N k := by
    unfold ce
    linarith [fl_ge_neg_two (N := N) k, te_lt_one_div_24 hN k, sl_ge_four hN k]
  have hfl_neg : fl N k - te N k < 0 := by
    linarith [fl_le_neg_one hN (by omega : k ≤ N), te_pos hN k]
  nlinarith only [hy0_le, hy0_eq, hce_bound, hfl_neg, hgx]

private lemma no_three_corners {N : ℕ} (hN : 1 ≤ N) {g : ℂ} {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < N)
    (hsi : Sees (vert N) g (corner N i)) (hsj : Sees (vert N) g (corner N j))
    (hsk : Sees (vert N) g (corner N k)) : False := by
  have hgk : ax k ≤ g.re := guard_re_ge hN hk hsk
  have hdi_lt : dx i < g.re := by
    have : dx i < ax k := by
      unfold dx ax
      have : ((i + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ k)
      push_cast at this; linarith
    linarith
  have hbj_lt : bx N j < g.re := by
    have h1 := bx_lt_dx hN j
    have h2 : dx j < ax k := by
      unfold dx ax
      have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      push_cast at this; linarith
    linarith
  have hup := guard_upper_slope hN (by omega) hsi hdi_lt
  have hlo := guard_lower_slope hN (by omega) hsj hbj_lt
  have hgj_ge3 : 3 ≤ g.re - ax j := by
    have : ax j + 3 ≤ ax k := by
      unfold ax
      have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      push_cast at this; linarith
    linarith
  have hji_le : ax j - ax i ≤ 3 * (N : ℝ) := by
    unfold ax
    have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j ≤ N)
    have : (0 : ℝ) ≤ (i : ℝ) := by positivity
    linarith
  have hgi_le : g.re - ax i ≤ ((N : ℝ) + 1) * (g.re - ax j) := by nlinarith only [hgj_ge3, hji_le]
  have hsl_j : M N * sl N i ≤ sl N j := sl_mul_le hN hij
  have hsl_i := sl_ge_four hN i
  have hfl_j : -3 ≤ fl N j - te N j := by
    linarith [fl_ge_neg_two (N := N) j, te_lt_one_div_24 hN j]
  unfold M at hsl_j
  let P := ((N : ℝ) + 1) * sl N i * (g.re - ax j)
  have h1 : g.im ≤ 2 * P := by
    have hmul : 2 * sl N i * (g.re - ax i) ≤ 2 * P := by
      dsimp only [P]; nlinarith only [hgi_le, hsl_i]
    linarith
  have h2 : 20 / 3 * P ≤ g.im - (fl N j - te N j) := by
    have hmul : 20 / 3 * P ≤ 2 / 3 * sl N j * (g.re - ax j) := by
      dsimp only [P]; nlinarith only [hsl_j, hgj_ge3]
    linarith
  have hP : 12 ≤ P := by
    have hNr : (0 : ℝ) ≤ (N : ℝ) := by positivity
    have hNsl : 4 ≤ ((N : ℝ) + 1) * sl N i := by nlinarith only [hNr, hsl_i]
    dsimp only [P]; nlinarith only [hNsl, hgj_ge3]
  linarith

open scoped Classical in
private lemma guard_sees_at_most_two {N : ℕ} (hN : 1 ≤ N) (g : ℂ) :
    (Finset.univ.filter (fun k : Fin N => Sees (vert N) g (corner N k.val))).card ≤ 2 := by
  set F := Finset.univ.filter (fun k : Fin N => Sees (vert N) g (corner N k.val))
  by_contra hgt
  have h3 : 3 ≤ F.card := by omega
  obtain ⟨a, ha, b, hb, hab, c, hc, hac, hbc⟩ :
      ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ ∃ c ∈ F, a ≠ c ∧ b ≠ c := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
    have h2 : 2 ≤ (F.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase a).card)
    have h1 : 1 ≤ ((F.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase a).erase b).card)
    rw [Finset.mem_erase] at hb hc
    rw [Finset.mem_erase] at hc
    exact ⟨a, ha, b, hb.2, hb.1.symm, c, hc.2.2, hc.2.1.symm, hc.1.symm⟩
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  have hne1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hne2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have hne3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  rcases lt_or_gt_of_ne hne1 with h1 | h1
  · rcases lt_or_gt_of_ne hne3 with h2 | h2
    · exact no_three_corners hN h1 h2 c.isLt ha hb hc
    · rcases lt_or_gt_of_ne hne2 with h3' | h3'
      · exact no_three_corners hN h3' h2 b.isLt ha hc hb
      · exact no_three_corners hN h3' h1 b.isLt hc ha hb
  · rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exact no_three_corners hN h1 h2 c.isLt hb ha hc
    · rcases lt_or_gt_of_ne hne3 with h3' | h3'
      · exact no_three_corners hN h3' h2 a.isLt hb hc ha
      · exact no_three_corners hN h3' h1 a.isLt hc hb ha

open scoped Classical in
private lemma two_mul_guard_ge (N : ℕ) (hN : 1 ≤ N) {S : Finset ℂ}
    (hS : IsGuardSet (vert N) S) : N ≤ 2 * S.card := by
  have hcov : (Finset.univ : Finset (Fin N)) ⊆
      S.biUnion (fun g => Finset.univ.filter (fun k : Fin N => Sees (vert N) g (corner N k.val))) := by
    intro k _
    have hck : corner N k.val ∈ region (vert N) := by
      rw [region_eq_R N hN]
      exact mem_R_of_strip1 k.isLt ⟨le_rfl, le_of_lt (bx_gt_ax hN k.val), le_rfl,
        by unfold corner; simp only [pt_im]; linarith [fl_le_neg_one hN (by omega : k.val ≤ N), te_pos hN k.val, ce_ge_twelve hN k.val]⟩
    obtain ⟨g, hgS, hsee⟩ := hS.2 (corner N k.val) hck
    exact Finset.mem_biUnion.mpr ⟨g, hgS, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsee⟩⟩
  calc N = (Finset.univ : Finset (Fin N)).card := by simp
    _ ≤ (S.biUnion (fun g => Finset.univ.filter (fun k : Fin N => Sees (vert N) g (corner N k.val)))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ g ∈ S, (Finset.univ.filter (fun k : Fin N => Sees (vert N) g (corner N k.val))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ S, 2 := Finset.sum_le_sum (fun g _ => guard_sees_at_most_two hN g)
    _ = 2 * S.card := by simp [mul_comm]

end GuardBound

end OMA.Mo134753Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134753.main) := by
  rintro ⟨C, hC⟩
  let N := 6 * C + 1
  have hN : 1 ≤ N := by omega
  obtain ⟨S, W, hS, hW, hcard⟩ := hC (6 * N + 2) (OMA.Mo134753Disproof.vert N)
    (OMA.Mo134753Disproof.isSimplePolygon_vert N hN)
    (OMA.Mo134753Disproof.isOrthogonal_vert N hN)
  have hG : N ≤ 2 * S.card := OMA.Mo134753Disproof.two_mul_guard_ge N hN hS
  have hW3 : W.card ≤ 3 := OMA.Mo134753Disproof.witness_card_le_three N hN hW
  have hCW : C * W.card ≤ C * 3 := Nat.mul_le_mul_left C hW3
  omega


