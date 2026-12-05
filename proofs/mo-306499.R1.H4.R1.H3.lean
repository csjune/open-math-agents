import OMAReductions.R_mo_306499_R1_H4_R1

namespace ExpDivisorLyapunov

open scoped Classical

private def weight (g : ℕ) : ℝ :=
  if g % 2 = 1 then 20
  else if g = 6 ∨ g = 12 then 28
  else 27

private noncomputable def lyapC : ℝ :=
  max (28 * Real.log ((1728 : ℝ) * (16 : ℝ) ^ 16)) (28 * (8 * (1600 : ℝ) ^ 3))

private lemma weight_ge_20 (g : ℕ) : 20 ≤ weight g := by
  unfold weight
  split_ifs <;> norm_num

private lemma weight_le_28 (g : ℕ) : weight g ≤ 28 := by
  unfold weight
  split_ifs <;> norm_num

private lemma weight_le_27_of_ne {g : ℕ} (h6 : g ≠ 6) (h12 : g ≠ 12) : weight g ≤ 27 := by
  unfold weight
  split_ifs with h1 h2
  · norm_num
  · rcases h2 with rfl | rfl
    · exact absurd rfl h6
    · exact absurd rfl h12
  · norm_num

private lemma f_one_eq_one {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) :
    f 1 = 1 := by
  have h2 : ∀ b k : ℕ, b ^ k = 2 → k = 1 := by
    intro b k hbk
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero] at hbk; omega
    · by_cases hk1 : k = 1
      · exact hk1
      · have hk2 : 2 ≤ k := by omega
        by_cases hb : b ≤ 1
        · interval_cases b
          · rw [zero_pow hk0] at hbk; omega
          · rw [one_pow] at hbk; omega
        · have hge : 2 ^ 2 ≤ b ^ k :=
            (Nat.pow_le_pow_left (by omega : 2 ≤ b) 2).trans (Nat.pow_le_pow_right (by omega) hk2)
          omega
  simpa using hf 2 0 h2

private lemma two_le_of_not_pow {a : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) : 2 ≤ a := by
  by_contra hlt
  have h01 : a = 0 ∨ a = 1 := by omega
  rcases h01 with rfl | rfl
  · exact absurd (ha 0 2 (by decide)) (by decide)
  · exact absurd (ha 1 2 (by decide)) (by decide)

private lemma step_le_prod_mul_pow {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {a g : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) :
    f (a ^ g) ≤ (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have ha2 : 2 ≤ a := two_le_of_not_pow ha
  rw [hf a g ha]
  set A := g.divisors
  set B := g.properDivisors.image (fun e => a ^ e)
  have hB1 : ∀ x ∈ B, 1 ≤ x := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.one_le_pow e a (by omega)
  have hunion : A ∪ B = A ∪ (B \ A) := (Finset.union_sdiff_self_eq_union).symm
  rw [hunion, Finset.prod_union Finset.disjoint_sdiff]
  have hsdiff : ∏ x ∈ B \ A, x ≤ ∏ x ∈ B, x :=
    Finset.prod_le_prod_of_subset_of_one_le' Finset.sdiff_subset fun x hx _ => hB1 x hx
  have hinj : Set.InjOn (fun e : ℕ => a ^ e) g.properDivisors := by
    intro e₁ _ e₂ _ heq
    exact Nat.pow_right_injective ha2 heq
  have hB_eq : ∏ x ∈ B, x = a ^ (∑ e ∈ g.properDivisors, e) := by
    dsimp only [B]
    rw [Finset.prod_image hinj, Finset.prod_pow_eq_pow_sum]
  rw [← hB_eq]
  exact Nat.mul_le_mul_left _ hsdiff

private lemma step_formula_of_gt {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {a g : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) (hg : 0 < g) (hga : g < a) :
    f (a ^ g) = (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have ha2 : 2 ≤ a := two_le_of_not_pow ha
  rw [hf a g ha]
  have hdisj : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hxd hxi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxi
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp he).1 hg
    have hae_ge : a ≤ a ^ e := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ e := Nat.pow_le_pow_right (by omega) he_pos
    have hle : a ^ e ≤ g := Nat.le_of_dvd hg (Nat.mem_divisors.mp hxd).1
    omega
  rw [Finset.prod_union hdisj]
  congr 1
  have hinj : Set.InjOn (fun e : ℕ => a ^ e) g.properDivisors := by
    intro e₁ _ e₂ _ heq
    exact Nat.pow_right_injective ha2 heq
  rw [Finset.prod_image hinj, Finset.prod_pow_eq_pow_sum]

private lemma small_proper_sum (g : ℕ) (hg1 : 1 ≤ g) (hg17 : g ≤ 17) :
    (g % 2 = 1 ∧ 5 * ∑ e ∈ g.properDivisors, e ≤ 3 * g) ∨
    (g % 2 = 0 ∧ g ≠ 6 ∧ g ≠ 12 ∧ g ≠ 16 ∧ 10 * ∑ e ∈ g.properDivisors, e ≤ 9 * g) ∨
    g = 6 ∨ g = 12 ∨ g = 16 := by
  interval_cases g <;> decide

private lemma divisors_card_le_two_sqrt {g : ℕ} (hg : 0 < g) :
    g.divisors.card ≤ 2 * Nat.sqrt g := by
  let s₁ := g.divisors.filter (fun d => d ≤ Nat.sqrt g)
  let s₂ := g.divisors.filter (fun d => ¬ d ≤ Nat.sqrt g)
  have hcard : g.divisors.card = s₁.card + s₂.card := by
    have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : s₁ ∪ s₂ = g.divisors := by
      ext d
      simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hs₁ : s₁.card ≤ Nat.sqrt g := by
    have hsub : s₁ ⊆ Finset.Icc 1 (Nat.sqrt g) := by
      intro d hd
      obtain ⟨hdg, hle⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdg).1 hg, hle⟩
    calc s₁.card ≤ (Finset.Icc 1 (Nat.sqrt g)).card := Finset.card_le_card hsub
      _ = Nat.sqrt g := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hs₂ : s₂.card ≤ Nat.sqrt g := by
    have hcard_le : s₂.card ≤ (Finset.Icc 1 (Nat.sqrt g)).card := by
      refine Finset.card_le_card_of_injOn (fun d => g / d) ?_ ?_
      · intro d hd
        obtain ⟨hdg, hgt⟩ := Finset.mem_filter.mp hd
        have hdvd : d ∣ g := (Nat.mem_divisors.mp hdg).1
        have hmul : d * (g / d) = g := Nat.mul_div_cancel' hdvd
        have hq_pos : 1 ≤ g / d := by
          rcases Nat.eq_zero_or_pos (g / d) with h0 | hp
          · rw [h0, mul_zero] at hmul; omega
          · exact hp
        have hlt_sq : g < (Nat.sqrt g + 1) * (Nat.sqrt g + 1) := Nat.lt_succ_sqrt g
        have hd_ge : Nat.sqrt g + 1 ≤ d := by omega
        have hmul_lt : d * (g / d) < d * (Nat.sqrt g + 1) := by
          calc d * (g / d) = g := hmul
            _ < (Nat.sqrt g + 1) * (Nat.sqrt g + 1) := hlt_sq
            _ ≤ d * (Nat.sqrt g + 1) := Nat.mul_le_mul_right _ hd_ge
        have hq_lt : g / d < Nat.sqrt g + 1 := Nat.lt_of_mul_lt_mul_left hmul_lt
        dsimp only
        exact Finset.mem_Icc.mpr ⟨hq_pos, Nat.le_of_lt_succ hq_lt⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        dsimp only at heq
        have hdvd1 : d₁ ∣ g := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
        have hdvd2 : d₂ ∣ g := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
        have hmul1 : d₁ * (g / d₁) = g := Nat.mul_div_cancel' hdvd1
        have hmul2 : d₂ * (g / d₂) = g := Nat.mul_div_cancel' hdvd2
        have hq_pos : 0 < g / d₁ := by
          rcases Nat.eq_zero_or_pos (g / d₁) with h0 | hp
          · rw [h0, mul_zero] at hmul1; omega
          · exact hp
        rw [← heq] at hmul2
        exact Nat.eq_of_mul_eq_mul_right hq_pos (hmul1.trans hmul2.symm)
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcard_le
  omega

private lemma log_prod_divisors_le {g : ℕ} (hg : 0 < g) :
    Real.log ((∏ d ∈ g.divisors, d : ℕ) : ℝ) ≤ (g : ℝ) / 200 + 8 * (1600 : ℝ) ^ 3 := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have hprod_pos : 0 < ∏ d ∈ g.divisors, d :=
    Finset.prod_pos fun d hd => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg
  have hprod_le : ∏ d ∈ g.divisors, d ≤ g ^ g.divisors.card := by
    calc ∏ d ∈ g.divisors, d ≤ ∏ _d ∈ g.divisors, g :=
          Finset.prod_le_prod' fun d hd => Nat.le_of_dvd hg (Nat.mem_divisors.mp hd).1
      _ = g ^ g.divisors.card := Finset.prod_const g
  have hlog_le : Real.log ((∏ d ∈ g.divisors, d : ℕ) : ℝ) ≤
      (g.divisors.card : ℝ) * Real.log (g : ℝ) := by
    have h1 : Real.log ((∏ d ∈ g.divisors, d : ℕ) : ℝ) ≤ Real.log ((g : ℝ) ^ g.divisors.card) := by
      apply Real.log_le_log (Nat.cast_pos.mpr hprod_pos)
      exact_mod_cast hprod_le
    rwa [Real.log_pow] at h1
  let u : ℝ := Real.sqrt (Real.sqrt (g : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hg_pos)
  have hu2 : u ^ 2 = Real.sqrt (g : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (g : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (g : ℝ)) ^ 2 := by rw [hu2]
      _ = (g : ℝ) := Real.sq_sqrt hg_pos.le
  have hsqrt_le : (Nat.sqrt g : ℝ) ≤ u ^ 2 := by
    rw [hu2]
    have h1 : ((Nat.sqrt g : ℝ) ^ 2) ≤ (g : ℝ) := by
      rw [sq]
      exact_mod_cast Nat.sqrt_le g
    rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt g))]
    exact Real.sqrt_le_sqrt h1
  have hcard_le : (g.divisors.card : ℝ) ≤ 2 * u ^ 2 := by
    have h1 : (g.divisors.card : ℝ) ≤ 2 * (Nat.sqrt g : ℝ) := by
      exact_mod_cast divisors_card_le_two_sqrt hg
    linarith
  have hlog_g : Real.log (g : ℝ) ≤ 4 * u := by
    have hlog4 : Real.log (g : ℝ) = 4 * Real.log u := by
      rw [← hu4, Real.log_pow]
      norm_num
    have hlu : Real.log u ≤ u := by
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast hg)
  have hprod_bound : (g.divisors.card : ℝ) * Real.log (g : ℝ) ≤ 8 * u ^ 3 := by
    calc (g.divisors.card : ℝ) * Real.log (g : ℝ)
        ≤ (2 * u ^ 2) * Real.log (g : ℝ) := mul_le_mul_of_nonneg_right hcard_le hlog_nonneg
      _ ≤ (2 * u ^ 2) * (4 * u) := mul_le_mul_of_nonneg_left hlog_g (by positivity)
      _ = 8 * u ^ 3 := by ring
  have hu3_bound : 8 * u ^ 3 ≤ u ^ 4 / 200 + 8 * (1600 : ℝ) ^ 3 := by
    by_cases h1600 : u ≤ 1600
    · have hpow : u ^ 3 ≤ (1600 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le h1600 3
      have h4nn : 0 ≤ u ^ 4 / 200 := by positivity
      linarith
    · have h1600 : 1600 < u := lt_of_not_ge h1600
      have h1 : 8 * u ^ 3 ≤ u ^ 4 / 200 := by
        have h3nn : 0 ≤ u ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h1600.le h3nn]
      linarith [show (0 : ℝ) ≤ 8 * (1600 : ℝ) ^ 3 by positivity]
  linarith [hlog_le, hprod_bound, hu3_bound, hu4]

private lemma next_weight_after_6 {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {a a' g' : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) (ha6 : 6 < a)
    (heq : a' ^ g' = f (a ^ 6)) : weight g' ≤ 27 := by
  have hform := step_formula_of_gt hf ha (by decide : 0 < 6) ha6
  have hprod6 : ∏ d ∈ (6 : ℕ).divisors, d = 36 := by decide
  have hsum6 : ∑ e ∈ (6 : ℕ).properDivisors, e = 6 := by decide
  rw [hprod6, hsum6] at hform
  rw [hform] at heq
  have hfac := congrArg (fun m : ℕ => m.factorization 2) heq
  have ha_pos : 0 < a := by omega
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (by decide : (36 : ℕ) ≠ 0) (pow_pos ha_pos 6).ne',
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  have h36 : (36 : ℕ).factorization 2 = 2 := by
    rw [show (36 : ℕ) = 2 ^ 2 * 3 ^ 2 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  rw [h36] at hfac
  have h6 : g' ≠ 6 := by
    intro hg6
    rw [hg6] at hfac
    omega
  have h12 : g' ≠ 12 := by
    intro hg12
    rw [hg12] at hfac
    omega
  exact weight_le_27_of_ne h6 h12

private lemma next_weight_after_12 {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {a a' g' : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) (ha12 : 12 < a)
    (heq : a' ^ g' = f (a ^ 12)) : weight g' = 20 := by
  have hform := step_formula_of_gt hf ha (by decide : 0 < 12) ha12
  have hprod12 : ∏ d ∈ (12 : ℕ).divisors, d = 1728 := by decide
  have hsum12 : ∑ e ∈ (12 : ℕ).properDivisors, e = 16 := by decide
  rw [hprod12, hsum12] at hform
  rw [hform] at heq
  have hfac := congrArg (fun m : ℕ => m.factorization 3) heq
  have ha_pos : 0 < a := by omega
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (by decide : (1728 : ℕ) ≠ 0) (pow_pos ha_pos 16).ne',
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  have h1728 : (1728 : ℕ).factorization 3 = 3 := by
    rw [show (1728 : ℕ) = 2 ^ 6 * 3 ^ 3 by decide,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp
  rw [h1728] at hfac
  have hodd : g' % 2 = 1 := by
    by_contra heven
    have h2 : 2 ∣ g' := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨m, rfl⟩ := h2
    have h2lhs : 2 ∣ (2 * m) * a'.factorization 3 := ⟨m * a'.factorization 3, by ring⟩
    rw [hfac] at h2lhs
    obtain ⟨k, hk⟩ := h2lhs
    omega
  unfold weight
  rw [if_pos hodd]

private lemma next_weight_after_16 {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {a a' g' : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) (ha16 : 16 < a)
    (heq : a' ^ g' = f (a ^ 16)) : weight g' ≤ 27 := by
  have hform := step_formula_of_gt hf ha (by decide : 0 < 16) ha16
  have hprod16 : ∏ d ∈ (16 : ℕ).divisors, d = 1024 := by decide
  have hsum16 : ∑ e ∈ (16 : ℕ).properDivisors, e = 15 := by decide
  rw [hprod16, hsum16] at hform
  rw [hform] at heq
  have hfac := congrArg (fun m : ℕ => m.factorization 2) heq
  have ha_pos : 0 < a := by omega
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (by decide : (1024 : ℕ) ≠ 0) (pow_pos ha_pos 15).ne',
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
  have h1024 : (1024 : ℕ).factorization 2 = 10 := by
    rw [show (1024 : ℕ) = 2 ^ 10 by decide, Nat.prime_two.factorization_pow]
    simp
  rw [h1024] at hfac
  have h6 : g' ≠ 6 := by
    intro hg6
    rw [hg6] at hfac
    omega
  have h12 : g' ≠ 12 := by
    intro hg12
    rw [hg12] at hfac
    omega
  exact weight_le_27_of_ne h6 h12

private lemma contractive_seq_bounded {Φ : ℕ → ℝ} {C : ℝ}
    (hstep : ∀ m : ℕ, Φ (m + 1) ≤ (55 / 56 : ℝ) * Φ m + C) :
    ∀ m : ℕ, Φ m ≤ max (Φ 0) (56 * C) := by
  intro m
  induction m with
  | zero => exact le_max_left _ _
  | succ m ih =>
    have h1 := hstep m
    have hmax : 56 * C ≤ max (Φ 0) (56 * C) := le_max_right _ _
    linarith

private lemma lyapunov_small_step {gk' y : ℕ} {Φm : ℝ}
    (hΦm_nn : 0 ≤ Φm) (hy_pos : 0 < y) (hy_le : y ≤ 1728 * 16 ^ 16) :
    weight gk' * Real.log (y : ℝ) ≤ (55 / 56 : ℝ) * Φm + lyapC := by
  have hlog_le : Real.log (y : ℝ) ≤ Real.log ((1728 : ℝ) * (16 : ℝ) ^ 16) := by
    apply Real.log_le_log (Nat.cast_pos.mpr hy_pos)
    exact_mod_cast hy_le
  have hw'_le : weight gk' ≤ 28 := weight_le_28 gk'
  have hlog_nn : 0 ≤ Real.log (y : ℝ) := Real.log_nonneg (by exact_mod_cast hy_pos)
  have hC1 : 28 * Real.log ((1728 : ℝ) * (16 : ℝ) ^ 16) ≤ lyapC := le_max_left _ _
  have h1 : weight gk' * Real.log (y : ℝ) ≤ lyapC :=
    (mul_le_mul hw'_le hlog_le hlog_nn (by norm_num)).trans hC1
  linarith

private lemma lyapunov_from_ratio {ak gk gk' y : ℕ}
    (hak2 : 2 ≤ ak) (hgk_pos : 0 < gk) (hy_pos : 0 < y)
    (hupper : y ≤ (∏ d ∈ gk.divisors, d) * ak ^ (∑ e ∈ gk.properDivisors, e))
    (hrat : weight gk' * ((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ) ≤
      (27 / 28 : ℝ) * weight gk * (gk : ℝ)) :
    weight gk' * Real.log (y : ℝ) ≤
      (55 / 56 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) + lyapC := by
  have hprod_pos : 0 < ∏ d ∈ gk.divisors, d :=
    Finset.prod_pos fun d hd => Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hgk_pos
  have hlog_step : Real.log (y : ℝ) ≤
      Real.log ((∏ d ∈ gk.divisors, d : ℕ) : ℝ) +
        ((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ) * Real.log (ak : ℝ) := by
    have h1 : Real.log (y : ℝ) ≤
        Real.log (((∏ d ∈ gk.divisors, d : ℕ) : ℝ) * ((ak : ℝ) ^ (∑ e ∈ gk.properDivisors, e))) := by
      apply Real.log_le_log (Nat.cast_pos.mpr hy_pos)
      exact_mod_cast hupper
    rw [Real.log_mul (Nat.cast_pos.mpr hprod_pos).ne' (pow_pos (by positivity : (0 : ℝ) < (ak : ℝ)) _).ne',
      Real.log_pow] at h1
    exact h1
  have hlog_ak : (1 / 2 : ℝ) ≤ Real.log (ak : ℝ) := by
    have hle : Real.log (2 : ℝ) ≤ Real.log (ak : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hak2)
    linarith [Real.log_two_gt_d9]
  have hw'_nn : 0 ≤ weight gk' := by linarith [weight_ge_20 gk']
  have hw'_le : weight gk' ≤ 28 := weight_le_28 gk'
  have hP_nn : 0 ≤ Real.log ((∏ d ∈ gk.divisors, d : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hprod_pos)
  have hP_le : Real.log ((∏ d ∈ gk.divisors, d : ℕ) : ℝ) ≤
      (gk : ℝ) / 200 + 8 * (1600 : ℝ) ^ 3 := log_prod_divisors_le hgk_pos
  have hgk_nn : (0 : ℝ) ≤ (gk : ℝ) := Nat.cast_nonneg gk
  have hΦ_ge_g : (5 / 28 : ℝ) * (gk : ℝ) ≤
      (1 / 56 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) := by
    have hw20 : (20 : ℝ) ≤ weight gk := weight_ge_20 gk
    have h1 : (10 : ℝ) ≤ weight gk * Real.log (ak : ℝ) := by nlinarith
    have h2 : (10 : ℝ) * (gk : ℝ) ≤ (weight gk * Real.log (ak : ℝ)) * (gk : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hgk_nn
    linarith
  have hC2 : 28 * (8 * (1600 : ℝ) ^ 3) ≤ lyapC := le_max_right _ _
  have hterm1 : weight gk' * Real.log ((∏ d ∈ gk.divisors, d : ℕ) : ℝ) ≤
      (1 / 56 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) + lyapC := by
    calc weight gk' * Real.log ((∏ d ∈ gk.divisors, d : ℕ) : ℝ)
        ≤ 28 * ((gk : ℝ) / 200 + 8 * (1600 : ℝ) ^ 3) :=
          mul_le_mul hw'_le hP_le hP_nn (by norm_num)
      _ = (7 / 50 : ℝ) * (gk : ℝ) + 28 * (8 * (1600 : ℝ) ^ 3) := by ring
      _ ≤ (5 / 28 : ℝ) * (gk : ℝ) + lyapC := by linarith
      _ ≤ (1 / 56 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) + lyapC := by linarith
  have hterm2 : weight gk' * (((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ) * Real.log (ak : ℝ)) ≤
      (27 / 28 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) := by
    have hlog_nn : 0 ≤ Real.log (ak : ℝ) := by linarith
    calc weight gk' * (((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ) * Real.log (ak : ℝ))
        = (weight gk' * ((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ)) * Real.log (ak : ℝ) := by ring
      _ ≤ ((27 / 28 : ℝ) * weight gk * (gk : ℝ)) * Real.log (ak : ℝ) :=
          mul_le_mul_of_nonneg_right hrat hlog_nn
      _ = (27 / 28 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) := by ring
  calc weight gk' * Real.log (y : ℝ)
      ≤ weight gk' * (Real.log ((∏ d ∈ gk.divisors, d : ℕ) : ℝ) +
          ((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ) * Real.log (ak : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_step hw'_nn
    _ = weight gk' * Real.log ((∏ d ∈ gk.divisors, d : ℕ) : ℝ) +
          weight gk' * (((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ) * Real.log (ak : ℝ)) := by ring
    _ ≤ ((1 / 56 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) + lyapC) +
          (27 / 28 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) := add_le_add hterm1 hterm2
    _ = (55 / 56 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) + lyapC := by ring

private lemma lyapunov_step {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {ak gk ak' gk' : ℕ}
    (ha : ∀ b j : ℕ, b ^ j = ak → j = 1)
    (ha' : ∀ b j : ℕ, b ^ j = ak' → j = 1)
    (hgk_pos : 0 < gk)
    (hcond : gk ≤ 17 ∨
      (gk % 2 = 1 ∧ 5 * ∑ e ∈ gk.properDivisors, e ≤ 3 * gk) ∨
      (gk % 2 = 0 ∧ 10 * ∑ e ∈ gk.properDivisors, e ≤ 9 * gk))
    (hnext_eq : ak' ^ gk' = f (ak ^ gk)) :
    weight gk' * Real.log ((f (ak ^ gk) : ℕ) : ℝ) ≤
      (55 / 56 : ℝ) * (weight gk * ((gk : ℝ) * Real.log (ak : ℝ))) + lyapC := by
  have hak2 : 2 ≤ ak := two_le_of_not_pow ha
  have hak'_2 : 2 ≤ ak' := two_le_of_not_pow ha'
  have hf_pos : 0 < f (ak ^ gk) := by
    rw [← hnext_eq]
    exact pow_pos (by omega) gk'
  have hΦm_nn : 0 ≤ weight gk * ((gk : ℝ) * Real.log (ak : ℝ)) := by
    have h1 : 0 ≤ Real.log (ak : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ ak by omega))
    have hw : 0 ≤ weight gk := by linarith [weight_ge_20 gk]
    positivity
  have hupper_nat := step_le_prod_mul_pow hf (g := gk) ha
  have hclass :
      (gk % 2 = 1 ∧ 5 * ∑ e ∈ gk.properDivisors, e ≤ 3 * gk) ∨
      (gk % 2 = 0 ∧ gk ≠ 6 ∧ gk ≠ 12 ∧ gk ≠ 16 ∧ 10 * ∑ e ∈ gk.properDivisors, e ≤ 9 * gk) ∨
      gk = 6 ∨ gk = 12 ∨ gk = 16 := by
    rcases hcond with h17 | hodd | heven
    · exact small_proper_sum gk hgk_pos h17
    · exact Or.inl hodd
    · by_cases h6 : gk = 6
      · exact Or.inr (Or.inr (Or.inl h6))
      · by_cases h12 : gk = 12
        · exact Or.inr (Or.inr (Or.inr (Or.inl h12)))
        · by_cases h16 : gk = 16
          · exact Or.inr (Or.inr (Or.inr (Or.inr h16)))
          · exact Or.inr (Or.inl ⟨heven.1, h6, h12, h16, heven.2⟩)
  rcases hclass with ⟨hodd, h5s⟩ | ⟨heven, h6, h12, _, h10s⟩ | h6 | h12 | h16
  · apply lyapunov_from_ratio hak2 hgk_pos hf_pos hupper_nat
    have hw : weight gk = 20 := by unfold weight; rw [if_pos hodd]
    have hw' : weight gk' ≤ 28 := weight_le_28 gk'
    have hsR : 5 * ((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ) ≤ 3 * (gk : ℝ) := by exact_mod_cast h5s
    rw [hw]
    nlinarith [Nat.cast_nonneg (α := ℝ) (∑ e ∈ gk.properDivisors, e)]
  · apply lyapunov_from_ratio hak2 hgk_pos hf_pos hupper_nat
    have hw : weight gk = 27 := by
      unfold weight
      rw [if_neg (by omega), if_neg (by tauto)]
    have hw' : weight gk' ≤ 28 := weight_le_28 gk'
    have hsR : 10 * ((∑ e ∈ gk.properDivisors, e : ℕ) : ℝ) ≤ 9 * (gk : ℝ) := by exact_mod_cast h10s
    rw [hw]
    nlinarith [Nat.cast_nonneg (α := ℝ) (∑ e ∈ gk.properDivisors, e)]
  · by_cases ha16 : ak ≤ 16
    · apply lyapunov_small_step hΦm_nn hf_pos
      have hP6 : ∏ d ∈ (6 : ℕ).divisors, d = 36 := by decide
      have hS6 : ∑ e ∈ (6 : ℕ).properDivisors, e = 6 := by decide
      rw [h6, hP6, hS6] at hupper_nat
      rw [h6]
      calc f (ak ^ 6) ≤ 36 * ak ^ 6 := hupper_nat
        _ ≤ 1728 * 16 ^ 16 :=
          Nat.mul_le_mul (by decide) ((Nat.pow_le_pow_left ha16 6).trans
            (Nat.pow_le_pow_right (by decide) (by decide)))
    · apply lyapunov_from_ratio hak2 hgk_pos hf_pos hupper_nat
      have hw' : weight gk' ≤ 27 := next_weight_after_6 hf ha (by omega) (h6 ▸ hnext_eq)
      have hw : weight gk = 28 := by rw [h6]; unfold weight; norm_num
      have hS6 : ∑ e ∈ gk.properDivisors, e = 6 := by rw [h6]; decide
      rw [hw, hS6, h6]
      norm_num
      linarith
  · by_cases ha16 : ak ≤ 16
    · apply lyapunov_small_step hΦm_nn hf_pos
      have hP12 : ∏ d ∈ (12 : ℕ).divisors, d = 1728 := by decide
      have hS12 : ∑ e ∈ (12 : ℕ).properDivisors, e = 16 := by decide
      rw [h12, hP12, hS12] at hupper_nat
      rw [h12]
      calc f (ak ^ 12) ≤ 1728 * ak ^ 16 := hupper_nat
        _ ≤ 1728 * 16 ^ 16 := Nat.mul_le_mul_left 1728 (Nat.pow_le_pow_left ha16 16)
    · apply lyapunov_from_ratio hak2 hgk_pos hf_pos hupper_nat
      have hw' : weight gk' = 20 := next_weight_after_12 hf ha (by omega) (h12 ▸ hnext_eq)
      have hw : weight gk = 28 := by rw [h12]; unfold weight; norm_num
      have hS12 : ∑ e ∈ gk.properDivisors, e = 16 := by rw [h12]; decide
      rw [hw', hw, hS12, h12]
      norm_num
  · by_cases ha16 : ak ≤ 16
    · apply lyapunov_small_step hΦm_nn hf_pos
      have hP16 : ∏ d ∈ (16 : ℕ).divisors, d = 1024 := by decide
      have hS16 : ∑ e ∈ (16 : ℕ).properDivisors, e = 15 := by decide
      rw [h16, hP16, hS16] at hupper_nat
      rw [h16]
      calc f (ak ^ 16) ≤ 1024 * ak ^ 15 := hupper_nat
        _ ≤ 1728 * 16 ^ 16 :=
          Nat.mul_le_mul (by decide) ((Nat.pow_le_pow_left ha16 15).trans
            (Nat.pow_le_pow_right (by decide) (by decide)))
    · apply lyapunov_from_ratio hak2 hgk_pos hf_pos hupper_nat
      have hw' : weight gk' ≤ 27 := next_weight_after_16 hf ha (by omega) (h16 ▸ hnext_eq)
      have hw : weight gk = 27 := by rw [h16]; unfold weight; norm_num
      have hS16 : ∑ e ∈ gk.properDivisors, e = 15 := by rw [h16]; decide
      rw [hw, hS16, h16]
      norm_num
      linarith

private theorem deficient_eventually_periodic : OMA.R_mo_306499_R1_H4_R1.H3 := by
  intro f hf n _ hK
  obtain ⟨K, hK⟩ := hK
  by_cases h1 : ∃ k : ℕ, K ≤ k ∧ f^[k] n = 1
  · obtain ⟨k, _, hk1⟩ := h1
    refine ⟨k, 1, Nat.one_pos, ?_⟩
    rw [Function.iterate_succ_apply', hk1, f_one_eq_one hf]
  · have hne1 : ∀ k : ℕ, K ≤ k → f^[k] n ≠ 1 := fun k hk eq1 => h1 ⟨k, hk, eq1⟩
    choose a g hcond ha hpow using hK
    have hg_pos : ∀ k : ℕ, ∀ hk : K ≤ k, 0 < g k hk := by
      intro k hk
      by_contra hg0
      have h0 : g k hk = 0 := by omega
      have h1k := hpow k hk
      rw [h0, pow_zero] at h1k
      exact hne1 k hk h1k
    let Φ : ℕ → ℝ := fun m =>
      weight (g (K + m) (Nat.le_add_right K m)) * Real.log (f^[K + m] n : ℝ)
    have hstep : ∀ m : ℕ, Φ (m + 1) ≤ (55 / 56 : ℝ) * Φ m + lyapC := by
      intro m
      let hk : K ≤ K + m := Nat.le_add_right K m
      let hk1 : K ≤ K + (m + 1) := Nat.le_add_right K (m + 1)
      have hnext_eq : a (K + (m + 1)) hk1 ^ g (K + (m + 1)) hk1 = f (a (K + m) hk ^ g (K + m) hk) := by
        calc a (K + (m + 1)) hk1 ^ g (K + (m + 1)) hk1
            = f^[K + (m + 1)] n := (hpow (K + (m + 1)) hk1).symm
          _ = f^[K + m + 1] n := by rw [Nat.add_assoc]
          _ = f (f^[K + m] n) := Function.iterate_succ_apply' f (K + m) n
          _ = f (a (K + m) hk ^ g (K + m) hk) := by rw [hpow (K + m) hk]
      have hΦm : Φ m = weight (g (K + m) hk) * ((g (K + m) hk : ℝ) * Real.log (a (K + m) hk : ℝ)) := by
        dsimp only [Φ]
        rw [hpow (K + m) hk, Nat.cast_pow, Real.log_pow]
      have hΦm1 : Φ (m + 1) = weight (g (K + (m + 1)) hk1) * Real.log ((f (a (K + m) hk ^ g (K + m) hk) : ℕ) : ℝ) := by
        dsimp only [Φ]
        rw [hpow (K + (m + 1)) hk1, hnext_eq]
      rw [hΦm, hΦm1]
      exact lyapunov_step hf (ha (K + m) hk) (ha (K + (m + 1)) hk1) (hg_pos (K + m) hk) (hcond (K + m) hk) hnext_eq
    have hΦ_bdd := contractive_seq_bounded hstep
    let B : ℕ := Nat.ceil (Real.exp (max (Φ 0) (56 * lyapC)))
    have hval_le : ∀ m : ℕ, f^[K + m] n ≤ B := by
      intro m
      have hfm_pos : 1 ≤ f^[K + m] n := by
        rw [hpow (K + m) (Nat.le_add_right K m)]
        have ha2 := two_le_of_not_pow (ha (K + m) (Nat.le_add_right K m))
        exact Nat.one_le_pow _ _ (by omega)
      have hlog_nn : 0 ≤ Real.log (f^[K + m] n : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hfm_pos)
      have hw1 : (1 : ℝ) ≤ weight (g (K + m) (Nat.le_add_right K m)) := by
        linarith [weight_ge_20 (g (K + m) (Nat.le_add_right K m))]
      have hlog_le : Real.log (f^[K + m] n : ℝ) ≤ max (Φ 0) (56 * lyapC) := by
        calc Real.log (f^[K + m] n : ℝ)
            = 1 * Real.log (f^[K + m] n : ℝ) := (one_mul _).symm
          _ ≤ weight (g (K + m) (Nat.le_add_right K m)) * Real.log (f^[K + m] n : ℝ) :=
              mul_le_mul_of_nonneg_right hw1 hlog_nn
          _ = Φ m := rfl
          _ ≤ max (Φ 0) (56 * lyapC) := hΦ_bdd m
      have hexp_le : (f^[K + m] n : ℝ) ≤ Real.exp (max (Φ 0) (56 * lyapC)) := by
        rw [← Real.exp_log (by exact_mod_cast hfm_pos : (0 : ℝ) < (f^[K + m] n : ℝ))]
        exact Real.exp_le_exp.mpr hlog_le
      have hR : (f^[K + m] n : ℝ) ≤ (B : ℝ) := hexp_le.trans (Nat.le_ceil _)
      exact_mod_cast hR
    let φ : ℕ → Fin (B + 1) := fun m => ⟨f^[K + m] n, Nat.lt_succ_of_le (hval_le m)⟩
    obtain ⟨m₁, m₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite φ
    have hval_eq : f^[K + m₁] n = f^[K + m₂] n := congrArg Fin.val heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨K + m₁, m₂ - m₁, by omega, ?_⟩
      rw [show K + m₁ + (m₂ - m₁) = K + m₂ by omega]
      exact hval_eq.symm
    · refine ⟨K + m₂, m₁ - m₂, by omega, ?_⟩
      rw [show K + m₂ + (m₁ - m₂) = K + m₁ by omega]
      exact hval_eq

end ExpDivisorLyapunov

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H3 :=
  ExpDivisorLyapunov.deficient_eventually_periodic
