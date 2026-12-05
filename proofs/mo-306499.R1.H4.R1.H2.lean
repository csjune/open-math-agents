import OMAReductions.R_mo_306499_R1_H4_R1

namespace ExpDivisorDescent

open scoped Classical

private lemma mul_succ_lt_two_mul_two_pow {e : ℕ} (he : 1 ≤ e) :
    e * (e + 1) < 2 * 2 ^ e := by
  match e with
  | 1 => decide
  | 2 => decide
  | n + 3 =>
    have ih := mul_succ_lt_two_mul_two_pow (e := n + 2) (by omega)
    have hstep : (n + 3) * (n + 4) ≤ 2 * ((n + 2) * (n + 3)) := by
      calc (n + 3) * (n + 4) = (n + 3) * (n + 4) := rfl
        _ ≤ (n + 3) * (2 * (n + 2)) := Nat.mul_le_mul_left (n + 3) (by omega)
        _ = 2 * ((n + 2) * (n + 3)) := by ring
    calc (n + 3) * (n + 4) ≤ 2 * ((n + 2) * (n + 3)) := hstep
      _ < 2 * (2 * 2 ^ (n + 2)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 * 2 ^ (n + 3) := by rw [pow_succ]; ring

private lemma sum_range_lt_pow {q e : ℕ} (hq : 2 ≤ q) (he : 1 ≤ e) :
    ∑ i ∈ Finset.range (e + 1), i < q ^ e := by
  have h2 : (∑ i ∈ Finset.range (e + 1), i) * 2 = (e + 1) * e :=
    Finset.sum_range_id_mul_two (e + 1)
  have hlt : e * (e + 1) < 2 * 2 ^ e := mul_succ_lt_two_mul_two_pow he
  have hpow : 2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq e
  have hmul : (∑ i ∈ Finset.range (e + 1), i) * 2 < 2 ^ e * 2 := by
    rw [h2, mul_comm (e + 1) e, mul_comm (2 ^ e) 2]
    exact hlt
  exact (Nat.lt_of_mul_lt_mul_right hmul).trans_le hpow

private lemma divisors_card_le (m : ℕ) : m.divisors.card ≤ m := by
  have hsub : m.divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    obtain ⟨hdvd, hm0⟩ := Nat.mem_divisors.mp hd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hm_pos, Nat.le_of_dvd hm_pos hdvd⟩
  calc m.divisors.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
    _ = m := by rw [Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_factorization_divisors_lt {q g : ℕ} (hq : q.Prime) (hg : 0 < g) (hqg : q ∣ g) :
    ∑ d ∈ g.divisors, d.factorization q < g := by
  set e := g.factorization q
  have he_pos : 1 ≤ e := (hq.dvd_iff_one_le_factorization hg.ne').mp hqg
  have hqe_dvd : q ^ e ∣ g := Nat.ordProj_dvd g q
  set m := g / q ^ e
  have hgm : q ^ e * m = g := Nat.mul_div_cancel' hqe_dvd
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0, mul_zero] at hgm
      omega
    · exact hm_pos
  have hqm_not_dvd : ¬ q ∣ m := by
    intro hdiv
    have hpow : q ^ (e + 1) ∣ g := by
      rw [pow_succ, ← hgm]
      exact Nat.mul_dvd_mul_left (q ^ e) hdiv
    have hle : e + 1 ≤ e := (hq.pow_dvd_iff_le_factorization hg.ne').mp hpow
    omega
  have hcop : Nat.Coprime (q ^ e) m :=
    (hq.coprime_iff_not_dvd.mpr hqm_not_dvd).pow_left e
  have hsum_eq : ∑ d ∈ g.divisors, d.factorization q =
      ∑ x ∈ Finset.range (e + 1) ×ˢ m.divisors, x.1 := by
    refine Finset.sum_bij (fun d _ => (d.factorization q, d / q ^ (d.factorization q)))
      ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdg, _⟩ := Nat.mem_divisors.mp hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg hg
      set ed := d.factorization q
      have hde : ed ≤ e :=
        (Nat.factorization_le_iff_dvd hd_pos.ne' hg.ne').mpr hdg q
      have hdw_dvd : d / q ^ ed ∣ m := by
        have hqde : q ^ ed ∣ d := Nat.ordProj_dvd d q
        have h1 : d / q ^ ed ∣ g :=
          (Nat.div_dvd_of_dvd hqde).trans hdg
        have hnot : ¬ q ∣ d / q ^ ed := by
          intro hqdiv
          have hpow : q ^ (ed + 1) ∣ d := by
            rw [pow_succ, ← Nat.mul_div_cancel' hqde]
            exact Nat.mul_dvd_mul_left (q ^ ed) hqdiv
          have hle := (hq.pow_dvd_iff_le_factorization hd_pos.ne').mp hpow
          omega
        have hcop_w : Nat.Coprime (d / q ^ ed) (q ^ e) :=
          ((hq.coprime_iff_not_dvd.mpr hnot).pow_left e).symm
        rw [← hgm] at h1
        exact hcop_w.dvd_of_dvd_mul_left h1
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Nat.mem_divisors.mpr ⟨hdw_dvd, hm_pos.ne'⟩⟩
    · intro d₁ _ d₂ _ heq
      have h1 : d₁.factorization q = d₂.factorization q := congrArg Prod.fst heq
      have h2 : d₁ / q ^ (d₁.factorization q) = d₂ / q ^ (d₂.factorization q) :=
        congrArg Prod.snd heq
      have hmul1 : q ^ (d₁.factorization q) * (d₁ / q ^ (d₁.factorization q)) = d₁ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd d₁ q)
      have hmul2 : q ^ (d₂.factorization q) * (d₂ / q ^ (d₂.factorization q)) = d₂ :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd d₂ q)
      rw [← hmul1, ← hmul2, h2, h1]
    · intro x hx
      obtain ⟨hi, hw⟩ := Finset.mem_product.mp hx
      have hi_le : x.1 ≤ e := by
        have := Finset.mem_range.mp hi
        omega
      obtain ⟨hwm, _⟩ := Nat.mem_divisors.mp hw
      have hw_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hwm hm_pos
      have hq_not_w : ¬ q ∣ x.2 := fun h => hqm_not_dvd (h.trans hwm)
      have hfac : (q ^ x.1 * x.2).factorization q = x.1 := by
        rw [Nat.factorization_mul (pow_pos hq.pos x.1).ne' hw_pos.ne', Finsupp.add_apply,
          hq.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hq_not_w, add_zero]
      have hdvd : q ^ x.1 * x.2 ∣ g := by
        rw [← hgm]
        exact Nat.mul_dvd_mul (Nat.pow_dvd_pow q hi_le) hwm
      refine ⟨q ^ x.1 * x.2, Nat.mem_divisors.mpr ⟨hdvd, hg.ne'⟩, ?_⟩
      ext
      · exact hfac
      · dsimp only
        rw [hfac, Nat.mul_div_cancel_left _ (pow_pos hq.pos x.1)]
    · intro d _
      rfl
  rw [hsum_eq, Finset.sum_product_right]
  dsimp only
  rw [Finset.sum_const, smul_eq_mul]
  have hlt : ∑ i ∈ Finset.range (e + 1), i < q ^ e := sum_range_lt_pow hq.two_le he_pos
  calc m.divisors.card * ∑ i ∈ Finset.range (e + 1), i
      ≤ m * ∑ i ∈ Finset.range (e + 1), i := Nat.mul_le_mul_right _ (divisors_card_le m)
    _ < m * q ^ e := Nat.mul_lt_mul_of_pos_left hlt hm_pos
    _ = g := by rw [mul_comm, hgm]

private lemma factorization_step_bounds {f : ℕ → ℕ}
    (hf : ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x)
    {a g q : ℕ} (ha : ∀ b j : ℕ, b ^ j = a → j = 1) (hg : 0 < g)
    (hq : q.Prime) (hqg : q ∣ g) (hqa : ¬ q ∣ a) :
    0 < (f (a ^ g)).factorization q ∧ (f (a ^ g)).factorization q < g := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at hqa
    exact hqa (dvd_zero q)
  rw [hf a g ha]
  set S := g.divisors ∪ g.properDivisors.image (fun e => a ^ e)
  have hS_ne : ∀ x ∈ S, x ≠ 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hx1).1 hg)
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx2
      exact pow_ne_zero e ha0
  have hfac_prod : (∏ x ∈ S, x).factorization q = ∑ x ∈ S, x.factorization q := by
    rw [Nat.factorization_prod hS_ne, Finsupp.finsetSum_apply]
  have hfac_sub : ∑ x ∈ S, x.factorization q = ∑ d ∈ g.divisors, d.factorization q := by
    symm
    refine Finset.sum_subset Finset.subset_union_left fun x hxS hxn => ?_
    have hx_img : x ∈ g.properDivisors.image (fun e => a ^ e) := by
      rcases Finset.mem_union.mp hxS with h1 | h2
      · exact absurd h1 hxn
      · exact h2
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx_img
    have hnot : ¬ q ∣ a ^ e := fun h => hqa (hq.dvd_of_dvd_pow h)
    exact Nat.factorization_eq_zero_of_not_dvd hnot
  rw [hfac_prod, hfac_sub]
  refine ⟨?_, sum_factorization_divisors_lt hq hg hqg⟩
  have h1 : 1 ≤ g.factorization q := (hq.dvd_iff_one_le_factorization hg.ne').mp hqg
  have hle : g.factorization q ≤ ∑ d ∈ g.divisors, d.factorization q :=
    Finset.single_le_sum (f := fun d => d.factorization q) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self g hg.ne')
  omega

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
  have h := hf 2 0 h2
  simpa using h

private theorem descent_eventually_periodic : OMA.R_mo_306499_R1_H4_R1.H2 := by
  intro f hf n _ hK
  obtain ⟨K, hK⟩ := hK
  by_cases h1 : ∃ k : ℕ, K ≤ k ∧ f^[k] n = 1
  · obtain ⟨k, _, hk1⟩ := h1
    refine ⟨k, 1, Nat.one_pos, ?_⟩
    rw [Function.iterate_succ_apply', hk1, f_one_eq_one hf]
  · exfalso
    have hne1 : ∀ k : ℕ, K ≤ k → f^[k] n ≠ 1 := fun k hk eq1 => h1 ⟨k, hk, eq1⟩
    choose a g q ha hpow hq hqg hqa using hK
    let P : ℕ → Prop := fun m => ∃ k : ℕ, ∃ hk : K ≤ k, g k hk = m
    have hPne : ∃ m, P m := ⟨g K le_rfl, K, le_rfl, rfl⟩
    obtain ⟨k, hk, hgk⟩ := Nat.find_spec hPne
    have hg_pos : 0 < g k hk := by
      by_contra hg0
      have hg_zero : g k hk = 0 := by omega
      have h1k := hpow k hk
      rw [hg_zero, pow_zero] at h1k
      exact hne1 k hk h1k
    have hstep := factorization_step_bounds hf (ha k hk) hg_pos (hq k hk) (hqg k hk) (hqa k hk)
    have hk1 : K ≤ k + 1 := Nat.le_succ_of_le hk
    have hnext_eq : a (k + 1) hk1 ^ g (k + 1) hk1 = f (a k hk ^ g k hk) := by
      rw [← hpow k hk, ← Function.iterate_succ_apply' f k n, hpow (k + 1) hk1]
    have hfac_eq :
        g (k + 1) hk1 * (a (k + 1) hk1).factorization (q k hk) =
          (f (a k hk ^ g k hk)).factorization (q k hk) := by
      rw [← hnext_eq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hmul_pos : 0 < g (k + 1) hk1 * (a (k + 1) hk1).factorization (q k hk) := by
      rw [hfac_eq]
      exact hstep.1
    have ha_fac_pos : 0 < (a (k + 1) hk1).factorization (q k hk) := Nat.pos_of_mul_pos_left hmul_pos
    have hg_lt : g (k + 1) hk1 < g k hk := by
      calc g (k + 1) hk1
          ≤ g (k + 1) hk1 * (a (k + 1) hk1).factorization (q k hk) :=
            Nat.le_mul_of_pos_right _ ha_fac_pos
        _ = (f (a k hk ^ g k hk)).factorization (q k hk) := hfac_eq
        _ < g k hk := hstep.2
    exact Nat.find_min hPne (hgk ▸ hg_lt) ⟨k + 1, hk1, rfl⟩

end ExpDivisorDescent

theorem OMA.solution : OMA.R_mo_306499_R1_H4_R1.H2 :=
  ExpDivisorDescent.descent_eventually_periodic
