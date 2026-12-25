import OMAStatements.S_oeis_a287116

-- Reduction oeis-a287116.R2 of A287116: Nonsquare integers that cannot be represented in the form 4M-d.
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a287116_R2

open OMA.S_oeis_a287116

/-- Hard class 1: nonsquare multiples of 4 surviving the explicit witnesses and all linear/quadratic shift families. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 0 → n % 16 ≠ 12 → n % 12 ≠ 8 → n % 28 ≠ 20 →
    ¬ IsSquare n → n ≠ 288 → n ≠ 336 →
    (∀ r q : ℕ, 0 < r → 0 < q → q ∣ n + r → (q + 1) % (4 * r) ≠ 0) →
    (∀ c a q : ℕ, 0 < c → 0 < a → 0 < q → q ∣ n + 4 * c * a ^ 2 → (q + 1) % (4 * c * a) ≠ 0) →
    Rep n

/-- Hard class 2: nonsquare composite integers with `n % 8 = 1` surviving all linear/quadratic shift families. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 8 = 1 → ¬ n.Prime → ¬ IsSquare n → n ≠ 4545 →
    (∀ r q : ℕ, 0 < r → 0 < q → q ∣ n + r → (q + 1) % (4 * r) ≠ 0) →
    (∀ c a q : ℕ, 0 < c → 0 < a → 0 < q → q ∣ n + 4 * c * a ^ 2 → (q + 1) % (4 * c * a) ≠ 0) →
    Rep n

/-- Hard class 3: prime Erdős–Straus core in the Mordell classes `p % 168 ∈ {1, 25, 121}` surviving all linear/quadratic shift families. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121) →
    (∀ r q : ℕ, 0 < r → 0 < q → q ∣ p + r → (q + 1) % (4 * r) ≠ 0) →
    (∀ c a q : ℕ, 0 < c → 0 < a → 0 < q → q ∣ p + 4 * c * a ^ 2 → (q + 1) % (4 * c * a) ≠ 0) →
    Rep p

section

private lemma forall_lt_of_rec (f : ℕ → Bool) :
    ∀ N : ℕ, (Nat.rec true (fun i ih => if f i then ih else false) N : Bool) = true →
      ∀ i < N, f i = true := by
  intro N
  induction N with
  | zero => intro _ i hi; omega
  | succ N ih =>
    intro h i hi
    change (if f N then (Nat.rec true (fun i ih => if f i then ih else false) N : Bool) else false) = true at h
    cases hfN : f N with
    | false => rw [hfN] at h; cases h
    | true =>
      rw [hfN] at h
      simp only [ite_true] at h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih h i hlt
      · rw [heq]; exact hfN

private lemma no_rep_of_check {n dOff dCount aMax : ℕ}
    (hdOff : n % 4 + dOff = 4)
    (hdMax : (n + 4) / 3 < 4 * dCount + dOff)
    (haMax : (n + (4 * dCount + dOff)) / 4 < aMax * aMax)
    (hchk : (Nat.rec true (fun k ih =>
      if (Nat.rec true (fun i ihA =>
            if (if Nat.beq (((n + (4 * k + dOff)) / 4) % (i + 1)) 0 then
                  (Nat.rec true (fun j ihT =>
                    if (if Nat.beq ((((n + (4 * k + dOff)) / 4) / (i + 1)) % (j + 1)) 0 then
                          !(Nat.beq (((i + 1) + (j + 1)) % (4 * k + dOff)) 0) &&
                          !(Nat.beq (((i + 1) + (((n + (4 * k + dOff)) / 4) / (i + 1)) / (j + 1)) %
                            (4 * k + dOff)) 0)
                        else true) then ihT else false) aMax : Bool)
                else true) then ihA else false) aMax : Bool)
      then ih else false) dCount : Bool) = true) : ¬ Rep n := by
  rintro ⟨a, b, M, d, ha, hb, hM, hd, heq, habM, hdab⟩
  have hsym : ∃ a' b' : ℕ, 0 < a' ∧ 0 < b' ∧ a' ≤ b' ∧ a' * b' ∣ M ∧ d ∣ a' + b' := by
    rcases le_total a b with h | h
    · exact ⟨a, b, ha, hb, h, habM, hdab⟩
    · exact ⟨b, a, hb, ha, h, by simpa [mul_comm] using habM, by simpa [add_comm] using hdab⟩
  obtain ⟨a', b', ha', hb', hale, habM', hdab'⟩ := hsym
  have hd_le_ab : d ≤ a' + b' := Nat.le_of_dvd (by omega) hdab'
  have hab_le_mul : a' + b' ≤ a' * b' + 1 := by nlinarith only [ha', hb']
  have hmul_le_M : a' * b' ≤ M := Nat.le_of_dvd hM habM'
  have hd_bound : d ≤ (n + 4) / 3 := by omega
  have hd_mod : d % 4 = dOff % 4 := by omega
  have hd_ge : dOff ≤ d := by omega
  let k := (d - dOff) / 4
  have hk_eq : 4 * k + dOff = d := by omega
  have hk_lt : k < dCount := by omega
  have hM_eq : (n + d) / 4 = M := by omega
  have hk_ok := forall_lt_of_rec _ dCount hchk k hk_lt
  rw [hk_eq, hM_eq] at hk_ok
  have ha_sq : a' * a' ≤ M := le_trans (Nat.mul_le_mul_left a' hale) hmul_le_M
  have hM_lt : M < aMax * aMax := by omega
  have ha_lt : a' < aMax := by nlinarith only [ha_sq, hM_lt]
  have hi_lt : a' - 1 < aMax := by omega
  have hi_eq : (a' - 1) + 1 = a' := by omega
  obtain ⟨c, hc⟩ := habM'
  have hc_pos : 0 < c := by
    by_contra h0
    have : c = 0 := by omega
    subst this
    simp at hc
    omega
  have ha_dvd_M : M % a' = 0 := by
    have : a' ∣ M := ⟨b' * c, by rw [hc]; ring⟩
    exact Nat.mod_eq_zero_of_dvd this
  have hq_eq : M / a' = b' * c := by
    have : M = a' * (b' * c) := by rw [hc]; ring
    rw [this, Nat.mul_div_cancel_left _ ha']
  have ha_ok := forall_lt_of_rec _ aMax hk_ok (a' - 1) hi_lt
  rw [hi_eq, ha_dvd_M] at ha_ok
  simp only [Nat.beq_refl, ite_true] at ha_ok
  let t := min b' c
  have ht_pos : 0 < t := lt_min hb' hc_pos
  have ht_sq : t * t ≤ M / a' := by
    rw [hq_eq]
    exact Nat.mul_le_mul (min_le_left b' c) (min_le_right b' c)
  have hq_le_M : M / a' ≤ M := Nat.div_le_self M a'
  have ht_lt : t < aMax := by nlinarith only [ht_sq, hq_le_M, hM_lt]
  have hj_lt : t - 1 < aMax := by omega
  have hj_eq : (t - 1) + 1 = t := by omega
  have ht_ok := forall_lt_of_rec _ aMax ha_ok (t - 1) hj_lt
  rw [hj_eq] at ht_ok
  have hd_mod0 : (a' + b') % d = 0 := Nat.mod_eq_zero_of_dvd hdab'
  rcases le_total b' c with hbc | hcb
  · have ht_b : t = b' := min_eq_left hbc
    rw [ht_b] at ht_ok
    have hq_mod : (M / a') % b' = 0 := by rw [hq_eq]; exact Nat.mul_mod_right b' c
    rw [hq_mod, hd_mod0] at ht_ok
    simp at ht_ok
  · have ht_c : t = c := min_eq_right hcb
    rw [ht_c] at ht_ok
    have hq_mod : (M / a') % c = 0 := by rw [hq_eq]; exact Nat.mul_mod_left b' c
    have hq_div : (M / a') / c = b' := by rw [hq_eq, Nat.mul_div_cancel _ hc_pos]
    rw [hq_mod, hq_div, hd_mod0] at ht_ok
    simp at ht_ok

private lemma not_rep_288 : ¬ Rep 288 :=
  no_rep_of_check (dOff := 4) (dCount := 24) (aMax := 10)
    (by decide) (by decide) (by decide) (by decide +kernel)

private lemma not_rep_336 : ¬ Rep 336 :=
  no_rep_of_check (dOff := 4) (dCount := 28) (aMax := 11)
    (by decide) (by decide) (by decide) (by decide +kernel)

private lemma not_rep_4545 : ¬ Rep 4545 :=
  no_rep_of_check (dOff := 3) (dCount := 379) (aMax := 39)
    (by decide) (by decide) (by decide) (by decide +kernel)

private lemma rep_of_linear_shift {n r q : ℕ} (hr : 0 < r)
    (hdvd : q ∣ n + r) (hmod : (q + 1) % (4 * r) = 0) : Rep n := by
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    subst this
    simp at hm
    omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hk0 : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    simp at hk
  refine ⟨r, m, r * m * k, r + m, hr, hm0, by positivity, by omega, ?_, ⟨k, by ring⟩, dvd_rfl⟩
  have h1 : n + (r + m) = m * (q + 1) := by
    have : n + r = q * m := hm
    linarith only [this]
  rw [h1, hk]
  ring

private lemma rep_of_quad_shift {n c a q : ℕ} (hn : 0 < n) (hc : 0 < c) (ha : 0 < a)
    (hdvd : q ∣ n + 4 * c * a ^ 2) (hmod : (q + 1) % (4 * c * a) = 0) : Rep n := by
  obtain ⟨d, hd⟩ := hdvd
  have hd0 : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this
    simp at hd
    omega
  obtain ⟨e, he⟩ := Nat.dvd_of_mod_eq_zero hmod
  have he0 : 0 < e := by
    by_contra h0
    have : e = 0 := by omega
    subst this
    simp at he
  have hca_pos : 0 < 4 * c * a := by positivity
  have hde_gt_a : a < d * e := by
    have hmul : 4 * c * a * a < 4 * c * a * (d * e) := by
      have h1 : 4 * c * a * (d * e) = d * (q + 1) := by rw [he]; ring
      have h2 : d * (q + 1) = n + 4 * c * a ^ 2 + d := by
        have : n + 4 * c * a ^ 2 = q * d := hd
        linarith only [this]
      have h3 : 4 * c * a * a = 4 * c * a ^ 2 := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  let b := d * e - a
  have hb0 : 0 < b := by omega
  have hab : a + b = d * e := by omega
  refine ⟨a, b, c * a * b, d, ha, hb0, by positivity, hd0, ?_, ⟨c, by ring⟩, ⟨e, hab⟩⟩
  have h1 : n + 4 * c * a ^ 2 + d = 4 * c * a * (a + b) := by
    rw [hab]
    have h2 : 4 * c * a * (d * e) = d * (q + 1) := by rw [he]; ring
    rw [h2, mul_add, mul_one, mul_comm d q, ← hd]
  have h3 : 4 * c * a * (a + b) = 4 * c * a ^ 2 + 4 * (c * a * b) := by ring
  omega

private lemma rep_of_mod_four (n : ℕ) (h : n % 4 = 3) : Rep n :=
  ⟨1, 1, (n + 1) / 4, 1, one_pos, one_pos, by omega, one_pos, by omega, by simp, by simp⟩

private lemma rep_of_mod_eight (n : ℕ) (h : n % 8 = 5) : Rep n :=
  ⟨1, 2, (n + 3) / 4, 3, one_pos, two_pos, by omega, by decide, by omega,
    ⟨(n + 3) / 8, by omega⟩, by decide⟩

private lemma rep_of_mod_sixteen (n : ℕ) (h : n % 16 = 12) : Rep n :=
  ⟨2, 2, (n + 4) / 4, 4, two_pos, two_pos, by omega, by decide, by omega,
    ⟨(n + 4) / 16, by omega⟩, by decide⟩

private lemma rep_of_mod_twelve (n : ℕ) (h : n % 12 = 8) : Rep n :=
  ⟨1, 3, (n + 4) / 4, 4, one_pos, by decide, by omega, by decide, by omega,
    ⟨(n + 4) / 12, by omega⟩, by decide⟩

private lemma rep_of_mod_twentyeight (n : ℕ) (h : n % 28 = 20) : Rep n :=
  ⟨1, 7, (n + 8) / 4, 8, one_pos, by decide, by omega, by decide, by omega,
    ⟨(n + 8) / 28, by omega⟩, by decide⟩

private lemma not_isSquare_of_lt {n r : ℕ} (h1 : r * r < n) (h2 : n < (r + 1) * (r + 1)) :
    ¬ IsSquare n := by
  rintro ⟨s, rfl⟩
  have hlt1 : r < s := by nlinarith only [h1]
  have hlt2 : s < r + 1 := by nlinarith only [h2]
  omega

private lemma mordell_classes_of_prime {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 1)
    (hlin : ∀ r q : ℕ, 0 < r → 0 < q → q ∣ p + r → (q + 1) % (4 * r) ≠ 0)
    (hquad : ∀ c a q : ℕ, 0 < c → 0 < a → 0 < q → q ∣ p + 4 * c * a ^ 2 →
      (q + 1) % (4 * c * a) ≠ 0) :
    p % 168 = 1 ∨ p % 168 = 25 ∨ p % 168 = 121 := by
  have hp3_ne0 : p % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h | h <;> omega
  have hp3_ne2 : p % 3 ≠ 2 := by
    intro h2
    exact hlin 1 3 one_pos (by decide) (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
  have hp7_ne0 : p % 7 ≠ 0 := by
    intro h0
    have h7dvd : 7 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 7 h7dvd with h | h <;> omega
  have hp7_ne6 : p % 7 ≠ 6 := by
    intro h6
    exact hlin 1 7 one_pos (by decide) (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
  have hp7_ne5 : p % 7 ≠ 5 := by
    intro h5
    exact hlin 2 7 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
  have hp7_ne3 : p % 7 ≠ 3 := by
    intro h3
    exact hquad 1 1 7 one_pos one_pos (by decide) (Nat.dvd_of_mod_eq_zero (by omega)) (by decide)
  have hp24 : p % 24 = 1 := by omega
  have hp7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by omega
  rcases hp7 with h | h | h <;> omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a287116.main := by
  intro h1 h2 h3
  ext n
  simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hpos, hsq, hrep⟩
    by_contra hne
    push Not at hne
    obtain ⟨n288, n336, n4545⟩ := hne
    apply hrep
    by_cases hlin : ∃ r q : ℕ, 0 < r ∧ 0 < q ∧ q ∣ n + r ∧ (q + 1) % (4 * r) = 0
    · obtain ⟨r, q, hr, _, hdvd, hmod⟩ := hlin
      exact rep_of_linear_shift hr hdvd hmod
    by_cases hquad : ∃ c a q : ℕ, 0 < c ∧ 0 < a ∧ 0 < q ∧
        q ∣ n + 4 * c * a ^ 2 ∧ (q + 1) % (4 * c * a) = 0
    · obtain ⟨c, a, q, hc, ha, _, hdvd, hmod⟩ := hquad
      exact rep_of_quad_shift hpos hc ha hdvd hmod
    push Not at hlin hquad
    have h4_ne2 : n % 4 ≠ 2 := fun h2 =>
      hlin 1 (n + 1) one_pos (by omega) dvd_rfl (by omega)
    by_cases h43 : n % 4 = 3
    · exact rep_of_mod_four n h43
    by_cases h85 : n % 8 = 5
    · exact rep_of_mod_eight n h85
    by_cases h40 : n % 4 = 0
    · by_cases h16 : n % 16 = 12
      · exact rep_of_mod_sixteen n h16
      by_cases h12 : n % 12 = 8
      · exact rep_of_mod_twelve n h12
      by_cases h28 : n % 28 = 20
      · exact rep_of_mod_twentyeight n h28
      exact h1 n hpos h40 h16 h12 h28 hsq n288 n336 hlin hquad
    · have h81 : n % 8 = 1 := by omega
      by_cases hpr : n.Prime
      · exact h3 n hpr (mordell_classes_of_prime hpr h81 hlin hquad) hlin hquad
      · exact h2 n hpos h81 hpr hsq n4545 hlin hquad
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, not_isSquare_of_lt (r := 16) (by decide) (by decide), not_rep_288⟩
    · exact ⟨by decide, not_isSquare_of_lt (r := 18) (by decide) (by decide), not_rep_336⟩
    · exact ⟨by decide, not_isSquare_of_lt (r := 67) (by decide) (by decide), not_rep_4545⟩

end

end OMA.R_oeis_a287116_R2
