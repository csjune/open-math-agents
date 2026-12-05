import OMAReductions.R_mo_306499_R1_H4_R1

namespace ExpDivisorPeriodic

open scoped Classical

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

private lemma periodic_add_mul {α : Type*} {r : ℕ} {h : ℕ → α} (hper : ∀ k, h (k + r) = h k) :
    ∀ q k : ℕ, h (k + q * r) = h k := by
  intro q
  induction q with
  | zero => intro k; simp
  | succ q ih =>
    intro k
    rw [Nat.succ_mul, ← add_assoc, hper, ih]

private lemma periodic_mod {α : Type*} {r : ℕ} {h : ℕ → α}
    (hper : ∀ k, h (k + r) = h k) (n : ℕ) : h n = h (n % r) := by
  have hdiv : n % r + n / r * r = n := by
    rw [mul_comm]
    exact Nat.mod_add_div n r
  conv_lhs => rw [← hdiv]
  exact periodic_add_mul hper (n / r) (n % r)

private lemma mod_eq_of_lt_two_mul {a r : ℕ} (ha : a < 2 * r) :
    a % r = if a < r then a else a - r := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma prod_periodic_shift {r : ℕ} (hr : 0 < r) {h : ℕ → ℤ}
    (hper : ∀ k, h (k + r) = h k) (k : ℕ) :
    ∏ i ∈ Finset.range r, h (k + i) = ∏ i ∈ Finset.range r, h i := by
  refine Finset.prod_bij (fun i _ => (k + i) % r) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hr)
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ < r := Finset.mem_range.mp hi₁
    have h2 : i₂ < r := Finset.mem_range.mp hi₂
    have hk : k % r < r := Nat.mod_lt k hr
    have hmod1 : (k + i₁) % r = (k % r + i₁) % r := by simp only [Nat.add_mod, Nat.mod_mod]
    have hmod2 : (k + i₂) % r = (k % r + i₂) % r := by simp only [Nat.add_mod, Nat.mod_mod]
    rw [hmod1, hmod2, mod_eq_of_lt_two_mul (a := k % r + i₁) (by omega),
      mod_eq_of_lt_two_mul (a := k % r + i₂) (by omega)] at heq
    split_ifs at heq <;> omega
  · intro j hj
    have hjr : j < r := Finset.mem_range.mp hj
    have hk : k % r < r := Nat.mod_lt k hr
    let i := (r - k % r + j) % r
    refine ⟨i, Finset.mem_range.mpr (Nat.mod_lt _ hr), ?_⟩
    have hsum : k % r + (r - k % r + j) = r + j := by omega
    calc (k + i) % r
        = (k % r + (r - k % r + j)) % r := by
          dsimp only [i]
          simp only [Nat.add_mod, Nat.mod_mod]
      _ = (r + j) % r := by rw [hsum]
      _ = j := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hjr]
  · intro i _
    exact periodic_mod hper (k + i)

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
    exact Nat.pow_right_injective (by omega : 2 ≤ a) heq
  rw [Finset.prod_image hinj, Finset.prod_pow_eq_pow_sum]

private lemma prod_divisors_ne_zero {g : ℕ} (hg : 0 < g) : ∏ d ∈ g.divisors, d ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun d hd => ?_
  exact (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hg).ne'

private lemma linear_recurrence_iter {g s w : ℕ → ℤ} {K : ℕ}
    (hstep : ∀ k : ℕ, K ≤ k → g (k + 1) * w (k + 1) = s k * w k) :
    ∀ j : ℕ, ∀ k : ℕ, K ≤ k →
      (∏ i ∈ Finset.range j, g (k + 1 + i)) * w (k + j) =
        (∏ i ∈ Finset.range j, s (k + i)) * w k := by
  intro j
  induction j with
  | zero =>
    intro k _
    simp
  | succ j ih =>
    intro k hk
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hk' : K ≤ k + j := by omega
    have h1 := hstep (k + j) hk'
    have h2 := ih k hk
    calc ((∏ i ∈ Finset.range j, g (k + 1 + i)) * g (k + 1 + j)) * w (k + (j + 1))
        = (∏ i ∈ Finset.range j, g (k + 1 + i)) * (g (k + j + 1) * w (k + j + 1)) := by
          rw [show k + 1 + j = k + j + 1 by omega, show k + (j + 1) = k + j + 1 by omega]
          ring
      _ = (∏ i ∈ Finset.range j, g (k + 1 + i)) * (s (k + j) * w (k + j)) := by rw [h1]
      _ = s (k + j) * ((∏ i ∈ Finset.range j, g (k + 1 + i)) * w (k + j)) := by ring
      _ = s (k + j) * ((∏ i ∈ Finset.range j, s (k + i)) * w k) := by rw [h2]
      _ = (∏ i ∈ Finset.range j, s (k + i)) * s (k + j) * w k := by ring

private lemma period_power_recurrence {G S : ℤ} {r K : ℕ} {w : ℕ → ℤ}
    (hper : ∀ k : ℕ, K ≤ k → G * w (k + r) = S * w k) :
    ∀ m : ℕ, G ^ m * w (K + m * r) = S ^ m * w K := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := hper (K + m * r) (by omega)
    rw [show K + (m + 1) * r = K + m * r + r by ring, pow_succ, pow_succ]
    calc G ^ m * G * w (K + m * r + r)
        = G ^ m * (G * w (K + m * r + r)) := by ring
      _ = G ^ m * (S * w (K + m * r)) := by rw [h1]
      _ = S * (G ^ m * w (K + m * r)) := by ring
      _ = S * (S ^ m * w K) := by rw [ih]
      _ = S ^ m * S * w K := by ring

private lemma zero_of_pow_dvd_all {G₀ : ℕ} (hG₀ : 2 ≤ G₀) {z : ℤ}
    (hdvd : ∀ m : ℕ, ((G₀ : ℤ) ^ m) ∣ z) : z = 0 := by
  by_contra hz
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  let m := z.natAbs + 1
  obtain ⟨q, hq⟩ := hdvd m
  have habs : G₀ ^ m ∣ z.natAbs := by
    have h1 : (G₀ ^ m : ℕ) * q.natAbs = z.natAbs := by
      have := congrArg Int.natAbs hq
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this.symm
    exact ⟨q.natAbs, h1.symm⟩
  have hle : G₀ ^ m ≤ z.natAbs := Nat.le_of_dvd hpos habs
  have hlt : z.natAbs < G₀ ^ m := by
    calc z.natAbs < m := Nat.lt_succ_self _
      _ < 2 ^ m := Nat.lt_two_pow_self
      _ ≤ G₀ ^ m := Nat.pow_le_pow_left hG₀ m
  omega

private theorem periodic_eventually_periodic : OMA.R_mo_306499_R1_H4_R1.H1 := by
  intro f hf n _ hpat
  obtain ⟨K, r, g, hr, hg_per, hK, hndvd⟩ := hpat
  by_contra hnot_per
  have hinj : Function.Injective (fun k : ℕ => f^[k] n) := by
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnot_per ⟨k₁, k₂ - k₁, by omega, by rw [Nat.add_sub_cancel' hlt.le]; exact heq.symm⟩
    · exact hnot_per ⟨k₂, k₁ - k₂, by omega, by rw [Nat.add_sub_cancel' hgt.le]; exact heq⟩
  have hne1 : ∀ k : ℕ, f^[k] n ≠ 1 := by
    intro k hk1
    have hstep : f^[k + 1] n = f^[k] n := by
      rw [Function.iterate_succ_apply', hk1, f_one_eq_one hf]
    exact hnot_per ⟨k, 1, Nat.one_pos, hstep⟩
  choose a ha hpow using hK
  have hg_pos : ∀ k : ℕ, 0 < g k := by
    intro k
    have hk' : K ≤ k + K * r := by
      have : K ≤ K * r := Nat.le_mul_of_pos_right K hr
      omega
    have hgk : g (k + K * r) = g k := periodic_add_mul hg_per K k
    by_contra hg0
    have hzero : g (k + K * r) = 0 := by omega
    have h1k := hpow (k + K * r) hk'
    rw [hzero, pow_zero] at h1k
    exact hne1 (k + K * r) h1k
  let M : ℕ := (Finset.range r).sup g
  have hg_le_M : ∀ k : ℕ, g k ≤ M := by
    intro k
    rw [periodic_mod hg_per k]
    exact Finset.le_sup (f := g) (Finset.mem_range.mpr (Nat.mod_lt k hr))
  have hM_pos : 1 ≤ M := (hg_pos 0).trans_le (hg_le_M 0)
  let T : Set ℕ := {k : ℕ | f^[k] n ≤ M ^ M}
  have hT_fin : T.Finite :=
    (Set.finite_le_nat (M ^ M)).preimage hinj.injOn
  let K' : ℕ := max K (hT_fin.toFinset.sup id + 1)
  have hKK' : K ≤ K' := le_max_left _ _
  have ha_gt_M : ∀ k : ℕ, ∀ hk : K' ≤ k, M < a k (hKK'.trans hk) := by
    intro k hk
    have hnotMem : k ∉ hT_fin.toFinset := by
      intro hmem
      have hle : k ≤ hT_fin.toFinset.sup id := Finset.le_sup (f := id) hmem
      have : hT_fin.toFinset.sup id + 1 ≤ k := (le_max_right K _).trans hk
      omega
    have hgt : M ^ M < f^[k] n := by
      have hnotT : ¬ f^[k] n ≤ M ^ M := fun h => hnotMem (hT_fin.mem_toFinset.mpr h)
      exact lt_of_not_ge hnotT
    by_contra hle
    have ha_le : a k (hKK'.trans hk) ≤ M := by omega
    have hpow_le : a k (hKK'.trans hk) ^ g k ≤ M ^ M := by
      calc a k (hKK'.trans hk) ^ g k ≤ M ^ g k := Nat.pow_le_pow_left ha_le _
        _ ≤ M ^ M := Nat.pow_le_pow_right hM_pos (hg_le_M k)
    rw [← hpow k (hKK'.trans hk)] at hpow_le
    omega
  let s : ℕ → ℕ := fun k => ∑ e ∈ (g k).properDivisors, e
  have hs_per : ∀ k : ℕ, s (k + r) = s k := by
    intro k
    dsimp only [s]
    rw [hg_per k]
  let G : ℕ := ∏ i ∈ Finset.range r, g i
  let S : ℕ := ∏ i ∈ Finset.range r, s i
  have hG_pos : 0 < G := Finset.prod_pos fun i _ => hg_pos i
  let d : ℕ := G.gcd S
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left S hG_pos
  let G₀ : ℕ := G / d
  let S₀ : ℕ := S / d
  have hG_eq : d * G₀ = G := Nat.mul_div_cancel' (Nat.gcd_dvd_left G S)
  have hS_eq : d * S₀ = S := Nat.mul_div_cancel' (Nat.gcd_dvd_right G S)
  have hcop : Nat.Coprime G₀ S₀ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hG₀_ge2 : 2 ≤ G₀ := by
    rcases Nat.eq_zero_or_pos G₀ with h0 | hpos
    · rw [h0, mul_zero] at hG_eq
      exact absurd hG_eq.symm hG_pos.ne'
    · by_cases h1 : G₀ = 1
      · have hdiv : G ∣ S := by
          rw [← hG_eq, h1, mul_one]
          exact Nat.gcd_dvd_right G S
        exact absurd hdiv hndvd
      · omega
  have hfac_eq : ∀ p : ℕ,
      (a (K' + r) (by omega)).factorization p = (a K' hKK').factorization p := by
    intro p
    let v : ℕ → ℤ := fun k =>
      if hk : K ≤ k then ((a k hk).factorization p : ℤ) else 0
    have hv_step : ∀ k : ℕ, K' ≤ k →
        (g (k + 1) : ℤ) * v (k + 1) =
          (s k : ℤ) * v k + (((∏ x ∈ (g k).divisors, x).factorization p : ℕ) : ℤ) := by
      intro k hk
      have hkK : K ≤ k := hKK'.trans hk
      have hk1K : K ≤ k + 1 := Nat.le_succ_of_le hkK
      have hnext : a (k + 1) hk1K ^ g (k + 1) = f (a k hkK ^ g k) := by
        rw [← hpow k hkK, ← Function.iterate_succ_apply' f k n, hpow (k + 1) hk1K]
      have hga : g k < a k hkK := (hg_le_M k).trans_lt (ha_gt_M k hk)
      have hform := step_formula_of_gt hf (ha k hkK) (hg_pos k) hga
      rw [hform] at hnext
      have ha_pos : 0 < a k hkK := by have := two_le_of_not_pow (ha k hkK); omega
      have hfac := congrArg (fun m : ℕ => m.factorization p) hnext
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_mul (prod_divisors_ne_zero (hg_pos k)) (pow_pos ha_pos _).ne',
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
      dsimp only [v]
      rw [dif_pos hk1K, dif_pos hkK]
      have hcast : ((g (k + 1) * (a (k + 1) hk1K).factorization p : ℕ) : ℤ) =
          (((∏ x ∈ (g k).divisors, x).factorization p + s k * (a k hkK).factorization p : ℕ) : ℤ) := by
        exact_mod_cast hfac
      push_cast at hcast
      linarith
    let w : ℕ → ℤ := fun k => v (k + r) - v k
    have hw_step : ∀ k : ℕ, K' ≤ k → (g (k + 1) : ℤ) * w (k + 1) = (s k : ℤ) * w k := by
      intro k hk
      have h1 := hv_step k hk
      have h2 := hv_step (k + r) (by omega)
      rw [show k + r + 1 = k + 1 + r by omega, hg_per (k + 1), hs_per k, hg_per k] at h2
      dsimp only [w]
      linarith
    have hw_per : ∀ k : ℕ, K' ≤ k → (G : ℤ) * w (k + r) = (S : ℤ) * w k := by
      intro k hk
      have hiter := linear_recurrence_iter (g := fun i => (g i : ℤ)) (s := fun i => (s i : ℤ))
        hw_step r k hk
      have hprodG : ∏ i ∈ Finset.range r, (g (k + 1 + i) : ℤ) = (G : ℤ) := by
        rw [prod_periodic_shift hr (h := fun t => (g t : ℤ))
          (fun t => congrArg Nat.cast (hg_per t)) (k + 1)]
        dsimp only [G]
        rw [Nat.cast_prod]
      have hprodS : ∏ i ∈ Finset.range r, (s (k + i) : ℤ) = (S : ℤ) := by
        rw [prod_periodic_shift hr (h := fun t => (s t : ℤ))
          (fun t => congrArg Nat.cast (hs_per t)) k]
        dsimp only [S]
        rw [Nat.cast_prod]
      rw [hprodG, hprodS] at hiter
      exact hiter
    have hpow_dvd : ∀ m : ℕ, ((G₀ : ℤ) ^ m) ∣ w K' := by
      intro m
      have hm := period_power_recurrence hw_per m
      have hG_cast : (G : ℤ) = (d : ℤ) * (G₀ : ℤ) := by exact_mod_cast hG_eq.symm
      have hS_cast : (S : ℤ) = (d : ℤ) * (S₀ : ℤ) := by exact_mod_cast hS_eq.symm
      rw [hG_cast, hS_cast, mul_pow, mul_pow] at hm
      have hdm_ne : ((d : ℤ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hd_pos.ne')
      have hcancel : (G₀ : ℤ) ^ m * w (K' + m * r) = (S₀ : ℤ) ^ m * w K' := by
        apply mul_left_cancel₀ hdm_ne
        linarith
      have hcop_pow : IsCoprime ((G₀ : ℤ) ^ m) ((S₀ : ℤ) ^ m) := by
        exact ((Nat.isCoprime_iff_coprime.mpr hcop).pow_left).pow_right
      exact hcop_pow.dvd_of_dvd_mul_left ⟨w (K' + m * r), by linarith⟩
    have hw0 : w K' = 0 := zero_of_pow_dvd_all hG₀_ge2 hpow_dvd
    dsimp only [w, v] at hw0
    rw [dif_pos (show K ≤ K' + r by omega), dif_pos hKK'] at hw0
    omega
  have ha_eq : a (K' + r) (by omega) = a K' hKK' := by
    have h1 : a (K' + r) (by omega) ≠ 0 := by
      have := two_le_of_not_pow (ha (K' + r) (by omega)); omega
    have h2 : a K' hKK' ≠ 0 := by
      have := two_le_of_not_pow (ha K' hKK'); omega
    exact Nat.eq_of_factorization_eq h1 h2 hfac_eq
  have hper_hit : f^[K' + r] n = f^[K'] n := by
    rw [hpow (K' + r) (by omega), hpow K' hKK', ha_eq, hg_per K']
  exact hnot_per ⟨K', r, hr, hper_hit⟩

end ExpDivisorPeriodic

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H1 :=
  ExpDivisorPeriodic.periodic_eventually_periodic
