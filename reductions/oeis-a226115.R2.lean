import OMAStatements.S_oeis_a226115

-- Reduction oeis-a226115.R2 of A226115: Least positive integer not of the form
--   p_m - p_{m-1} + ... + (-1)^(m-k)*p_k with 0 < k < m <= n.
-- Credit: @csjune
-- Structural reduction via the signed cumulative prime sum E(j) = sum_{i=1}^j (-1)^i p_i:
--   * Proves exact telescoping, sign/parity/monotonicity of the even and odd branches of E,
--     and the parity ceiling theorem: every representable even integer is <= max(|E n|, |E (n-1)|).
--   * Proves the small cases 1 <= n <= 7 directly.
--   * Eliminates a(n) (sInf) completely from both hypotheses:
--     H1: odd sumset coverage up to max(|E n|, |E (n-1)|) + 2 for n > 7 (forces Even (a n)).
--     H2: even difference-set coverage below (sqrt(p_n) - 7/10)^2 / 2 for n > 7.

namespace OMA.R_oeis_a226115_R2

private lemma pr_prime (k : ℕ) : (OMA.S_oeis_a226115.pr k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)

private lemma pr_strictMono {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    OMA.S_oeis_a226115.pr i < OMA.S_oeis_a226115.pr j :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

private lemma pr_eq_of_count {k p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    OMA.S_oeis_a226115.pr (k + 1) = p := by
  change Nat.nth Nat.Prime (k + 1 - 1) = p
  rw [Nat.add_sub_cancel, ← hc]
  exact Nat.nth_count hp

private lemma pr_1 : OMA.S_oeis_a226115.pr 1 = 2 :=
  pr_eq_of_count (by decide) (by decide)

private lemma pr_2 : OMA.S_oeis_a226115.pr 2 = 3 :=
  pr_eq_of_count (by decide) (by decide)

private lemma pr_3 : OMA.S_oeis_a226115.pr 3 = 5 :=
  pr_eq_of_count (by decide) (by decide)

private lemma pr_4 : OMA.S_oeis_a226115.pr 4 = 7 :=
  pr_eq_of_count (by decide) (by decide)

private lemma pr_5 : OMA.S_oeis_a226115.pr 5 = 11 :=
  pr_eq_of_count (by decide) (by decide)

private lemma pr_6 : OMA.S_oeis_a226115.pr 6 = 13 :=
  pr_eq_of_count (by decide) (by decide)

private lemma pr_7 : OMA.S_oeis_a226115.pr 7 = 17 :=
  pr_eq_of_count (by decide) (by decide)

private lemma pr_odd {k : ℕ} (hk : 2 ≤ k) : Odd (OMA.S_oeis_a226115.pr k) := by
  have hp := pr_prime k
  have hgt : 2 < OMA.S_oeis_a226115.pr k := by
    rw [← pr_1]
    exact pr_strictMono (by omega) (by omega)
  exact hp.odd_of_ne_two (by omega)

private lemma E_succ (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 (n + 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) =
    (∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) +
      (-1 : ℤ) ^ (n + 1) * (OMA.S_oeis_a226115.pr (n + 1) : ℤ) :=
  Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)
    (fun i => (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ))

private lemma E_two_step_even (a : ℕ) :
    (∑ i ∈ Finset.Icc 1 (2 * (a + 1)), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) =
    (∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) +
      ((OMA.S_oeis_a226115.pr (2 * a + 2) : ℤ) - (OMA.S_oeis_a226115.pr (2 * a + 1) : ℤ)) := by
  rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, E_succ, E_succ]
  have h1 : (-1 : ℤ) ^ (2 * a + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  have h2 : (-1 : ℤ) ^ (2 * a + 1 + 1) = 1 := by
    rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, pow_mul]
    norm_num
  rw [h1, h2]
  ring

private lemma E_two_step_odd (a : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.Icc 1 (2 * (a + 1) - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) =
    (∑ i ∈ Finset.Icc 1 (2 * a - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) +
      ((OMA.S_oeis_a226115.pr (2 * a) : ℤ) - (OMA.S_oeis_a226115.pr (2 * a + 1) : ℤ)) := by
  have h1 : 2 * (a + 1) - 1 = (2 * a) + 1 := by omega
  have h2 : 2 * a = (2 * a - 1) + 1 := by omega
  rw [h1, E_succ, h2, E_succ]
  rw [show 2 * a - 1 + 1 = 2 * a by omega]
  have hs1 : (-1 : ℤ) ^ (2 * a) = 1 := by
    rw [pow_mul]
    norm_num
  have hs2 : (-1 : ℤ) ^ (2 * a + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hs1, hs2]
  ring

private lemma E_even_step_lt (a : ℕ) :
    (∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) <
    (∑ i ∈ Finset.Icc 1 (2 * (a + 1)), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) := by
  rw [E_two_step_even]
  have hlt : OMA.S_oeis_a226115.pr (2 * a + 1) < OMA.S_oeis_a226115.pr (2 * a + 2) :=
    pr_strictMono (by omega) (by omega)
  omega

private lemma E_even_mono {b a : ℕ} (hba : b ≤ a) :
    (∑ i ∈ Finset.Icc 1 (2 * b), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) ≤
    (∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) := by
  induction hba with
  | refl => exact le_refl _
  | @step m _ ih => exact le_trans ih (le_of_lt (E_even_step_lt m))

private lemma E_even_pos_odd (a : ℕ) (ha : 1 ≤ a) :
    0 < (∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) ∧
    Odd (∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k + 1 := ⟨a - 1, by omega⟩
  clear ha
  induction k with
  | zero =>
    have hval : (∑ i ∈ Finset.Icc 1 (2 * (0 + 1)),
        (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) = 1 := by
      rw [show 2 * (0 + 1) = 2 by omega, show Finset.Icc 1 2 = {1, 2} by decide]
      simp [pr_1, pr_2]
    rw [hval]
    exact ⟨by omega, ⟨0, by omega⟩⟩
  | succ k ih =>
    have hlt := E_even_step_lt (k + 1)
    obtain ⟨hpos, ⟨r, hr⟩⟩ := ih
    refine ⟨lt_trans hpos hlt, ?_⟩
    rw [E_two_step_even]
    obtain ⟨u, hu⟩ := pr_odd (by omega : 2 ≤ 2 * (k + 1) + 1)
    obtain ⟨v, hv⟩ := pr_odd (by omega : 2 ≤ 2 * (k + 1) + 2)
    refine ⟨r + (v : ℤ) - (u : ℤ), ?_⟩
    have h1 : (OMA.S_oeis_a226115.pr (2 * (k + 1) + 1) : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
    have h2 : (OMA.S_oeis_a226115.pr (2 * (k + 1) + 2) : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
    linarith

private lemma E_odd_step_lt (a : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.Icc 1 (2 * (a + 1) - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) <
    (∑ i ∈ Finset.Icc 1 (2 * a - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) := by
  rw [E_two_step_odd a ha]
  have hlt : OMA.S_oeis_a226115.pr (2 * a) < OMA.S_oeis_a226115.pr (2 * a + 1) :=
    pr_strictMono (by omega) (by omega)
  omega

private lemma E_odd_antitone {b a : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    (∑ i ∈ Finset.Icc 1 (2 * a - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) ≤
    (∑ i ∈ Finset.Icc 1 (2 * b - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) := by
  induction hba with
  | refl => exact le_refl _
  | @step m hbm ih =>
    exact le_trans (le_of_lt (E_odd_step_lt m (le_trans hb hbm))) ih

private lemma E_odd_neg_even (a : ℕ) (ha : 1 ≤ a) :
    (∑ i ∈ Finset.Icc 1 (2 * a - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) < 0 ∧
    Even (∑ i ∈ Finset.Icc 1 (2 * a - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k + 1 := ⟨a - 1, by omega⟩
  clear ha
  induction k with
  | zero =>
    have hval : (∑ i ∈ Finset.Icc 1 (2 * (0 + 1) - 1),
        (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) = -2 := by
      rw [show 2 * (0 + 1) - 1 = 1 by omega, show Finset.Icc 1 1 = {1} by decide]
      simp [pr_1]
    rw [hval]
    exact ⟨by omega, ⟨-1, by omega⟩⟩
  | succ k ih =>
    have hlt := E_odd_step_lt (k + 1) (by omega)
    obtain ⟨hneg, ⟨r, hr⟩⟩ := ih
    refine ⟨lt_trans hlt hneg, ?_⟩
    rw [E_two_step_odd (k + 1) (by omega)]
    obtain ⟨u, hu⟩ := pr_odd (by omega : 2 ≤ 2 * (k + 1))
    obtain ⟨v, hv⟩ := pr_odd (by omega : 2 ≤ 2 * (k + 1) + 1)
    refine ⟨r + (u : ℤ) - (v : ℤ), ?_⟩
    have h1 : (OMA.S_oeis_a226115.pr (2 * (k + 1)) : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
    have h2 : (OMA.S_oeis_a226115.pr (2 * (k + 1) + 1) : ℤ) = 2 * (v : ℤ) + 1 := by exact_mod_cast hv
    linarith

private lemma neg_one_pow_sub {m j : ℕ} (hjm : j ≤ m) :
    (-1 : ℤ) ^ (m - j) = (-1 : ℤ) ^ m * (-1 : ℤ) ^ j := by
  have h1 : (-1 : ℤ) ^ (m - j) * (-1 : ℤ) ^ j = (-1 : ℤ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  have h2 : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (-1 : ℤ) ^ (m - j)
      = (-1 : ℤ) ^ (m - j) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) := by rw [h2, mul_one]
    _ = ((-1 : ℤ) ^ (m - j) * (-1 : ℤ) ^ j) * (-1 : ℤ) ^ j := by ring
    _ = (-1 : ℤ) ^ m * (-1 : ℤ) ^ j := by rw [h1]

private lemma alt_eq {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    (∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ)) =
    (-1 : ℤ) ^ m *
      ((∑ i ∈ Finset.Icc 1 m, (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) -
       (∑ i ∈ Finset.Icc 1 (k - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ))) := by
  have hsplit : Finset.Icc 1 m = Finset.Icc 1 (k - 1) ∪ Finset.Icc k m := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Icc k m) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  rw [neg_one_pow_sub hjm, mul_assoc]

private lemma abs_E_le_M {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    |∑ i ∈ Finset.Icc 1 j, (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)| ≤
    max |∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)|
        |∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)| := by
  rcases Nat.even_or_odd j with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : 1 ≤ a := by omega
    rw [show a + a = 2 * a by omega]
    have hpos := (E_even_pos_odd a ha).1
    rw [abs_of_pos hpos]
    rcases Nat.even_or_odd n with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [show b + b = 2 * b by omega]
      have hle : ∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ) ≤
          ∑ i ∈ Finset.Icc 1 (2 * b), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ) :=
        E_even_mono (by omega)
      exact le_trans hle (le_trans (le_abs_self _) (le_max_left _ _))
    · have hle : ∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ) ≤
          ∑ i ∈ Finset.Icc 1 (2 * b), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ) :=
        E_even_mono (by omega)
      rw [show 2 * b + 1 - 1 = 2 * b by omega]
      exact le_trans hle (le_trans (le_abs_self _) (le_max_right _ _))
  · have ha : 1 ≤ a + 1 := by omega
    rw [show 2 * a + 1 = 2 * (a + 1) - 1 by omega]
    have hneg := (E_odd_neg_even (a + 1) ha).1
    rw [abs_of_neg hneg]
    rcases Nat.even_or_odd n with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · have hb : 1 ≤ b := by omega
      have hle : ∑ i ∈ Finset.Icc 1 (2 * b - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ) ≤
          ∑ i ∈ Finset.Icc 1 (2 * (a + 1) - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ) :=
        E_odd_antitone ha (by omega)
      rw [show b + b - 1 = 2 * b - 1 by omega]
      have hnegb := (E_odd_neg_even b hb).1
      rw [abs_of_neg hnegb]
      exact le_trans (neg_le_neg hle) (le_max_right _ _)
    · have hle : ∑ i ∈ Finset.Icc 1 (2 * (b + 1) - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ) ≤
          ∑ i ∈ Finset.Icc 1 (2 * (a + 1) - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ) :=
        E_odd_antitone ha (by omega)
      rw [show 2 * b + 1 = 2 * (b + 1) - 1 by omega]
      have hnegb := (E_odd_neg_even (b + 1) (by omega)).1
      rw [abs_of_neg hnegb]
      exact le_trans (neg_le_neg hle) (le_max_left _ _)

private lemma even_rep_le_M {n v : ℕ} (hv : Even v)
    (hrep : ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (v : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ)) :
    (v : ℤ) ≤
    max |∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)|
        |∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)| := by
  obtain ⟨k, m, hk, hkm, hmn, hEq⟩ := hrep
  rw [alt_eq hk (le_of_lt hkm)] at hEq
  have hv_even : Even (v : ℤ) := by
    obtain ⟨t, rfl⟩ := hv
    exact ⟨t, by push_cast; ring⟩
  rcases Nat.even_or_odd m with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : 1 ≤ a := by omega
    rw [show a + a = 2 * a by omega] at hEq hkm hmn
    have hm1 : (-1 : ℤ) ^ (2 * a) = 1 := by rw [pow_mul]; norm_num
    rw [hm1, one_mul] at hEq
    have hEma := E_even_pos_odd a ha
    have hEa_le := abs_E_le_M (by omega : 1 ≤ 2 * a) hmn
    rw [abs_of_pos hEma.1] at hEa_le
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
        Finset.sum_empty, sub_zero] at hEq
      have hodd : Odd (v : ℤ) := hEq ▸ hEma.2
      exact absurd hv_even (Int.not_even_iff_odd.mpr hodd)
    · rcases Nat.even_or_odd (k - 1) with ⟨b, hb⟩ | ⟨b, hb⟩
      · have hb1 : 1 ≤ b := by omega
        rw [show k - 1 = 2 * b by omega] at hEq
        have hEb := E_even_pos_odd b hb1
        linarith
      · rw [show k - 1 = 2 * (b + 1) - 1 by omega] at hEq
        have hEb := E_odd_neg_even (b + 1) (by omega)
        obtain ⟨u, hu⟩ := hEma.2
        obtain ⟨w, hw⟩ := hEb.2
        have hodd : Odd (v : ℤ) := ⟨u - w, by linarith⟩
        exact absurd hv_even (Int.not_even_iff_odd.mpr hodd)
  · have ha : 1 ≤ a + 1 := by omega
    rw [show 2 * a + 1 = 2 * (a + 1) - 1 by omega] at hEq hkm hmn
    have hm1 : (-1 : ℤ) ^ (2 * (a + 1) - 1) = -1 := by
      rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hm1] at hEq
    have hEma := E_odd_neg_even (a + 1) ha
    have hEa_le := abs_E_le_M (by omega : 1 ≤ 2 * (a + 1) - 1) hmn
    rw [abs_of_neg hEma.1] at hEa_le
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
        Finset.sum_empty, sub_zero] at hEq
      linarith
    · rcases Nat.even_or_odd (k - 1) with ⟨b, hb⟩ | ⟨b, hb⟩
      · have hb1 : 1 ≤ b := by omega
        rw [show k - 1 = 2 * b by omega] at hEq
        have hEb := E_even_pos_odd b hb1
        obtain ⟨u, hu⟩ := hEma.2
        obtain ⟨w, hw⟩ := hEb.2
        have hodd : Odd (v : ℤ) := ⟨w - u, by linarith⟩
        exact absurd hv_even (Int.not_even_iff_odd.mpr hodd)
      · rw [show k - 1 = 2 * (b + 1) - 1 by omega] at hEq
        have hEb := E_odd_neg_even (b + 1) (by omega)
        linarith

private lemma a_spec_and_le (n : ℕ) :
    0 < OMA.S_oeis_a226115.a n ∧
    (¬ ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (OMA.S_oeis_a226115.a n : ℤ) =
        ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ)) ∧
    (OMA.S_oeis_a226115.a n : ℤ) ≤
      max |∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)|
          |∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)| + 2 := by
  let M : ℤ :=
    max |∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)|
        |∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)|
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  let w : ℕ := 2 * (M.toNat / 2 + 1)
  have hw_pos : 0 < w := by omega
  have hw_even : Even w := ⟨M.toNat / 2 + 1, by omega⟩
  have hw_gt : M < (w : ℤ) := by omega
  have hw_le : (w : ℤ) ≤ M + 2 := by omega
  have hw_mem : w ∈ {v : ℕ | 0 < v ∧ ¬ ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (v : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ)} := by
    refine ⟨hw_pos, fun hrep => ?_⟩
    have hle := even_rep_le_M hw_even hrep
    linarith
  have hne : ({v : ℕ | 0 < v ∧ ¬ ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (v : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ)}).Nonempty :=
    ⟨w, hw_mem⟩
  have hmem := Nat.sInf_mem hne
  have hle_w : OMA.S_oeis_a226115.a n ≤ w := Nat.sInf_le hw_mem
  refine ⟨hmem.1, hmem.2, le_trans (Int.ofNat_le.mpr hle_w) hw_le⟩

private lemma le_a_of_all_rep {n B : ℕ}
    (hB : ∀ v : ℕ, 0 < v → v < B → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (v : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ)) :
    B ≤ OMA.S_oeis_a226115.a n := by
  have hspec := a_spec_and_le n
  by_contra hlt
  push Not at hlt
  exact hspec.2.1 (hB (OMA.S_oeis_a226115.a n) hspec.1 hlt)

private lemma sqrt_bound_of_two_mul_ge {n : ℕ}
    (h : OMA.S_oeis_a226115.pr n ≤ 2 * OMA.S_oeis_a226115.a n) :
    Real.sqrt (2 * (OMA.S_oeis_a226115.a n : ℝ)) >
      Real.sqrt (OMA.S_oeis_a226115.pr n : ℝ) - 7 / 10 := by
  have h1 : (OMA.S_oeis_a226115.pr n : ℝ) ≤ 2 * (OMA.S_oeis_a226115.a n : ℝ) := by
    exact_mod_cast h
  have h2 : Real.sqrt (OMA.S_oeis_a226115.pr n : ℝ) ≤
      Real.sqrt (2 * (OMA.S_oeis_a226115.a n : ℝ)) :=
    Real.sqrt_le_sqrt h1
  linarith

private lemma small_cases (n : ℕ) (hn0 : 0 < n) (hn7 : n ≤ 7) :
    Real.sqrt (2 * (OMA.S_oeis_a226115.a n : ℝ)) >
      Real.sqrt (OMA.S_oeis_a226115.pr n : ℝ) - 7 / 10 := by
  have hrep1 : ∀ n : ℕ, 2 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (1 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨1, 2, by omega, by omega, hn, ?_⟩
    rw [show Finset.Icc 1 2 = {1, 2} by decide]
    simp [pr_1, pr_2]
  have hrep2 : ∀ n : ℕ, 3 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (2 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨2, 3, by omega, by omega, hn, ?_⟩
    rw [show Finset.Icc 2 3 = {2, 3} by decide]
    simp [pr_2, pr_3]
  have hrep3 : ∀ n : ℕ, 4 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (3 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨1, 4, by omega, by omega, hn, ?_⟩
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp [pr_1, pr_2, pr_3, pr_4]
  have hrep4 : ∀ n : ℕ, 4 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (4 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨1, 3, by omega, by omega, by omega, ?_⟩
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [pr_1, pr_2, pr_3]
  have hrep5 : ∀ n : ℕ, 4 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (5 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨2, 4, by omega, by omega, hn, ?_⟩
    rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]
    simp [pr_2, pr_3, pr_4]
  have hrep6 : ∀ n : ℕ, 5 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (6 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨2, 5, by omega, by omega, hn, ?_⟩
    rw [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide]
    simp [pr_2, pr_3, pr_4, pr_5]
  have hrep7 : ∀ n : ℕ, 6 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (7 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨2, 6, by omega, by omega, hn, ?_⟩
    rw [show Finset.Icc 2 6 = {2, 3, 4, 5, 6} by decide]
    simp [pr_2, pr_3, pr_4, pr_5, pr_6]
  have hrep8 : ∀ n : ℕ, 6 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (8 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨1, 5, by omega, by omega, by omega, ?_⟩
    rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]
    simp [pr_1, pr_2, pr_3, pr_4, pr_5]
  have hrep9 : ∀ n : ℕ, 6 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (9 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨3, 5, by omega, by omega, by omega, ?_⟩
    rw [show Finset.Icc 3 5 = {3, 4, 5} by decide]
    simp [pr_3, pr_4, pr_5]
  have hrep10 : ∀ n : ℕ, 7 ≤ n → ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (10 : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) * (OMA.S_oeis_a226115.pr j : ℤ) := by
    intro n hn
    refine ⟨2, 7, by omega, by omega, hn, ?_⟩
    rw [show Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} by decide]
    simp [pr_2, pr_3, pr_4, pr_5, pr_6, pr_7]
  interval_cases n
  · have ha1 : OMA.S_oeis_a226115.a 1 = 1 := by
      apply le_antisymm
      · exact Nat.sInf_le ⟨by omega, fun ⟨k, m, hk, hkm, hm1, _⟩ => by omega⟩
      · have hne : ({v : ℕ | 0 < v ∧ ¬ ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ 1 ∧
            (v : ℤ) = ∑ j ∈ Finset.Icc k m, (-1 : ℤ) ^ (m - j) *
              (OMA.S_oeis_a226115.pr j : ℤ)}).Nonempty :=
          ⟨1, by omega, fun ⟨k, m, hk, hkm, hm1, _⟩ => by omega⟩
        exact (Nat.sInf_mem hne).1
    exact sqrt_bound_of_two_mul_ge (by rw [pr_1, ha1])
  · have ha2 : 2 ≤ OMA.S_oeis_a226115.a 2 :=
      le_a_of_all_rep fun v hv1 hv2 => by
        have hv : v = 1 := by omega
        subst hv; exact hrep1 2 (by omega)
    exact sqrt_bound_of_two_mul_ge (by rw [pr_2]; omega)
  · have ha3 : 3 ≤ OMA.S_oeis_a226115.a 3 :=
      le_a_of_all_rep fun v hv1 hv2 => by
        interval_cases v
        · exact hrep1 3 (by omega)
        · exact hrep2 3 (by omega)
    exact sqrt_bound_of_two_mul_ge (by rw [pr_3]; omega)
  · have ha4 : 6 ≤ OMA.S_oeis_a226115.a 4 :=
      le_a_of_all_rep fun v hv1 hv2 => by
        interval_cases v
        · exact hrep1 4 (by omega)
        · exact hrep2 4 (by omega)
        · exact hrep3 4 (by omega)
        · exact hrep4 4 (by omega)
        · exact hrep5 4 (by omega)
    exact sqrt_bound_of_two_mul_ge (by rw [pr_4]; omega)
  · have ha5 : 7 ≤ OMA.S_oeis_a226115.a 5 :=
      le_a_of_all_rep fun v hv1 hv2 => by
        interval_cases v
        · exact hrep1 5 (by omega)
        · exact hrep2 5 (by omega)
        · exact hrep3 5 (by omega)
        · exact hrep4 5 (by omega)
        · exact hrep5 5 (by omega)
        · exact hrep6 5 (by omega)
    exact sqrt_bound_of_two_mul_ge (by rw [pr_5]; omega)
  · have ha6 : 10 ≤ OMA.S_oeis_a226115.a 6 :=
      le_a_of_all_rep fun v hv1 hv2 => by
        interval_cases v
        · exact hrep1 6 (by omega)
        · exact hrep2 6 (by omega)
        · exact hrep3 6 (by omega)
        · exact hrep4 6 (by omega)
        · exact hrep5 6 (by omega)
        · exact hrep6 6 (by omega)
        · exact hrep7 6 (by omega)
        · exact hrep8 6 (by omega)
        · exact hrep9 6 (by omega)
    exact sqrt_bound_of_two_mul_ge (by rw [pr_6]; omega)
  · have ha7 : 11 ≤ OMA.S_oeis_a226115.a 7 :=
      le_a_of_all_rep fun v hv1 hv2 => by
        interval_cases v
        · exact hrep1 7 (by omega)
        · exact hrep2 7 (by omega)
        · exact hrep3 7 (by omega)
        · exact hrep4 7 (by omega)
        · exact hrep5 7 (by omega)
        · exact hrep6 7 (by omega)
        · exact hrep7 7 (by omega)
        · exact hrep8 7 (by omega)
        · exact hrep9 7 (by omega)
        · exact hrep10 7 (by omega)
    exact sqrt_bound_of_two_mul_ge (by rw [pr_7]; omega)

def H1 : Prop :=
  ∀ n v : ℕ, 7 < n → Odd v →
    (v : ℤ) ≤ max |∑ i ∈ Finset.Icc 1 n, (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)|
                  |∑ i ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)| + 2 →
    (∃ a : ℕ, 1 ≤ a ∧ 2 * a ≤ n ∧
      (v : ℤ) = ∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) ∨
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 2 * a ≤ n ∧ 2 * b - 1 ≤ n ∧
      (2 * b + 1 ≤ 2 * a ∨ 2 * a + 2 ≤ 2 * b - 1) ∧
      (v : ℤ) = (∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) -
                (∑ i ∈ Finset.Icc 1 (2 * b - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)))

def H2 : Prop :=
  ∀ n v : ℕ, 7 < n → 0 < v → Even v →
    Real.sqrt (2 * (v : ℝ)) ≤ Real.sqrt (OMA.S_oeis_a226115.pr n : ℝ) - 7 / 10 →
    (∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ 2 * a ≤ n ∧
      (v : ℤ) = (∑ i ∈ Finset.Icc 1 (2 * a), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) -
                (∑ i ∈ Finset.Icc 1 (2 * b), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ))) ∨
    (∃ a : ℕ, 2 ≤ a ∧ 2 * a - 1 ≤ n ∧
      (v : ℤ) = -(∑ i ∈ Finset.Icc 1 (2 * a - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ))) ∨
    (∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ 2 * a - 1 ≤ n ∧
      (v : ℤ) = (∑ i ∈ Finset.Icc 1 (2 * b - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)) -
                (∑ i ∈ Finset.Icc 1 (2 * a - 1), (-1 : ℤ) ^ i * (OMA.S_oeis_a226115.pr i : ℤ)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226115.main := by
  intro h1 h2
  have hEven : ∀ n : ℕ, 7 < n → Even (OMA.S_oeis_a226115.a n) := by
    intro n hn
    have hspec := a_spec_and_le n
    rcases Nat.even_or_odd (OMA.S_oeis_a226115.a n) with hev | hodd
    · exact hev
    · exfalso
      rcases h1 n (OMA.S_oeis_a226115.a n) hn hodd hspec.2.2 with
        ⟨a, ha, han, hEq⟩ | ⟨a, b, ha, hb, han, hbn, hsep, hEq⟩
      · apply hspec.2.1
        refine ⟨1, 2 * a, by omega, by omega, han, ?_⟩
        rw [alt_eq (by omega) (by omega)]
        have hm1 : (-1 : ℤ) ^ (2 * a) = 1 := by rw [pow_mul]; norm_num
        rw [hm1, one_mul]
        simpa [show Finset.Icc 1 (1 - 1) = ∅ by decide] using hEq
      · apply hspec.2.1
        rcases hsep with hlt | hgt
        · refine ⟨2 * b, 2 * a, by omega, by omega, han, ?_⟩
          rw [alt_eq (by omega) (by omega)]
          have hm1 : (-1 : ℤ) ^ (2 * a) = 1 := by rw [pow_mul]; norm_num
          rw [hm1, one_mul]
          exact hEq
        · refine ⟨2 * a + 1, 2 * b - 1, by omega, by omega, hbn, ?_⟩
          rw [alt_eq (by omega) (by omega)]
          have hm1 : (-1 : ℤ) ^ (2 * b - 1) = -1 := by
            rw [show 2 * b - 1 = 2 * (b - 1) + 1 by omega, pow_add, pow_mul]
            norm_num
          rw [hm1, Nat.add_sub_cancel]
          linarith
  refine ⟨fun n hn => ?_, hEven⟩
  by_cases hn7 : n ≤ 7
  · exact small_cases n hn hn7
  · have hn8 : 7 < n := by omega
    have hspec := a_spec_and_le n
    have hev := hEven n hn8
    by_contra hle
    push Not at hle
    rcases h2 n (OMA.S_oeis_a226115.a n) hn8 hspec.1 hev hle with
      ⟨a, b, hb, hba, han, hEq⟩ | ⟨a, ha, han, hEq⟩ | ⟨a, b, hb, hba, han, hEq⟩
    · apply hspec.2.1
      refine ⟨2 * b + 1, 2 * a, by omega, by omega, han, ?_⟩
      rw [alt_eq (by omega) (by omega)]
      have hm1 : (-1 : ℤ) ^ (2 * a) = 1 := by rw [pow_mul]; norm_num
      rw [hm1, one_mul, Nat.add_sub_cancel]
      exact hEq
    · apply hspec.2.1
      refine ⟨1, 2 * a - 1, by omega, by omega, han, ?_⟩
      rw [alt_eq (by omega) (by omega)]
      have hm1 : (-1 : ℤ) ^ (2 * a - 1) = -1 := by
        rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega, pow_add, pow_mul]
        norm_num
      rw [hm1]
      simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
        Finset.sum_empty, sub_zero]
      linarith
    · apply hspec.2.1
      refine ⟨2 * b, 2 * a - 1, by omega, by omega, han, ?_⟩
      rw [alt_eq (by omega) (by omega)]
      have hm1 : (-1 : ℤ) ^ (2 * a - 1) = -1 := by
        rw [show 2 * a - 1 = 2 * (a - 1) + 1 by omega, pow_add, pow_mul]
        norm_num
      rw [hm1]
      linarith

end OMA.R_oeis_a226115_R2
