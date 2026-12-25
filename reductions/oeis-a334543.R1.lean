import OMAStatements.S_oeis_a334543

-- Reduction oeis-a334543.R1 of A334543: First occurrences of gaps between primes 6k - 1: gap sizes.
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- This reduction proves the forward inclusion unconditionally, eliminates the consecutive-prime
-- condition for every gap 6 * k via an explicit Chinese Remainder Theorem blocking construction
-- using k - 1 distinct auxiliary primes, and reduces the resulting admissible linear prime-pair
-- problem to two orthogonal analytic statements on the von Mangoldt correlation sum:
--   H1: the contribution of higher prime powers is O(sqrt(X) * (log X)^3),
--   H2: the full von Mangoldt correlation sum grows at least linearly in X.

namespace OMA.R_oeis_a334543_R1

open OMA.S_oeis_a334543

/-- Higher prime-power contribution to the shifted von Mangoldt correlation sum in arithmetic
progressions is bounded by C * sqrt(X) * (log X)^3. -/
def H1 : Prop :=
  ∀ M a d : ℕ, 1 ≤ M → 1 ≤ d →
    ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X →
      ∑ t ∈ (Finset.Icc 1 X).filter
          (fun t => ¬((M * t + a).Prime ∧ (M * t + a + d).Prime)),
        ArithmeticFunction.vonMangoldt (M * t + a) *
          ArithmeticFunction.vonMangoldt (M * t + a + d) ≤
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3

/-- Linear lower bound for the shifted von Mangoldt correlation sum on admissible pairs
(M * t + a, M * t + a + d) with 6 ∣ M, 6 ∣ d, a % 6 = 5, and both endpoints coprime to M. -/
def H2 : Prop :=
  ∀ M a d : ℕ, 0 < M → 6 ∣ M → 6 ∣ d → 0 < d → a % 6 = 5 →
    Nat.Coprime a M → Nat.Coprime (a + d) M →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤
        ∑ t ∈ Finset.Icc 1 X,
          ArithmeticFunction.vonMangoldt (M * t + a) *
            ArithmeticFunction.vonMangoldt (M * t + a + d)

section

private lemma gaps_subset :
    ∀ g : ℕ, g ∈ gaps → 0 < g ∧ 6 ∣ g := by
  rintro g ⟨p, q, ⟨_, _, hp6, hq6, hpq, _⟩, rfl⟩
  exact ⟨by omega, by omega⟩

private lemma coprime_modEq {x y m : ℕ} (h : x ≡ y [MOD m]) (hc : Nat.Coprime y m) :
    Nat.Coprime x m := by
  rw [Nat.ModEq] at h
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, h, ← Nat.gcd_rec]
  exact hc.symm.gcd_eq_one

private lemma dvd_of_modEq_of_dvd {x y m r : ℕ}
    (h : x ≡ y [MOD m]) (hrm : r ∣ m) (hry : r ∣ y) : r ∣ x := by
  rw [Nat.ModEq] at h
  rw [Nat.dvd_iff_mod_eq_zero] at hry ⊢
  rw [← Nat.mod_mod_of_dvd x hrm, h, Nat.mod_mod_of_dvd y hrm, hry]

private lemma crt_block_aux (k m : ℕ) (hm : m < k) :
    ∃ M a : ℕ, 0 < M ∧ 6 ∣ M ∧ a % 6 = 5 ∧
      Nat.Coprime a M ∧ Nat.Coprime (a + 6 * k) M ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m → ∃ r : ℕ, r.Prime ∧ r ∣ M ∧ r ∣ (a + 6 * j) := by
  induction m with
  | zero =>
    refine ⟨6, 5, by omega, dvd_refl 6, by omega, by decide, ?_, fun j hj1 hj0 => by omega⟩
    exact coprime_modEq (show 5 + 6 * k ≡ 5 [MOD 6] by rw [Nat.ModEq]; omega) (by decide)
  | succ m ih =>
    obtain ⟨M, a, hMpos, h6M, ha6, hca, hcad, hblk⟩ := ih (by omega)
    obtain ⟨r, hrmax, hrp⟩ := Nat.exists_infinite_primes (max M (6 * k) + 1)
    have hMr : M < r := by omega
    have h6kr : 6 * k < r := by omega
    have hcopMr : Nat.Coprime M r :=
      (hrp.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd hMpos h
        omega).symm
    let b : ℕ := r - 6 * (m + 1)
    let crt := Nat.chineseRemainder hcopMr a b
    let a' : ℕ := crt.1
    have ha'M : a' ≡ a [MOD M] := crt.2.1
    have ha'r : a' ≡ b [MOD r] := crt.2.2
    have hb_pos : 0 < b := by omega
    have hb_lt : b < r := by omega
    have hcop_br : Nat.Coprime b r :=
      (hrp.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd hb_pos h
        omega).symm
    have hrem_pos : 0 < 6 * (k - (m + 1)) := by omega
    have hrem_lt : 6 * (k - (m + 1)) < r := by omega
    have hmod_end : a' + 6 * k ≡ 6 * (k - (m + 1)) [MOD r] := by
      have h1 : a' + 6 * k ≡ b + 6 * k [MOD r] := ha'r.add_right (6 * k)
      have h2 : b + 6 * k = r + 6 * (k - (m + 1)) := by omega
      rw [Nat.ModEq] at h1 ⊢
      rw [h1, h2, Nat.add_mod_left]
    have hcop_rem : Nat.Coprime (6 * (k - (m + 1))) r :=
      (hrp.coprime_iff_not_dvd.mpr fun h => by
        have := Nat.le_of_dvd hrem_pos h
        omega).symm
    refine ⟨M * r, a', Nat.mul_pos hMpos hrp.pos, dvd_mul_of_dvd_left h6M r, ?_, ?_, ?_, ?_⟩
    · rw [← Nat.mod_mod_of_dvd a' h6M, show a' % M = a % M from ha'M,
        Nat.mod_mod_of_dvd a h6M, ha6]
    · exact Nat.Coprime.mul_right (coprime_modEq ha'M hca) (coprime_modEq ha'r hcop_br)
    · exact Nat.Coprime.mul_right
        (coprime_modEq (ha'M.add_right (6 * k)) hcad)
        (coprime_modEq hmod_end hcop_rem)
    · intro j hj1 hjm
      by_cases hle : j ≤ m
      · obtain ⟨rj, hrjp, hrjM, hrja⟩ := hblk j hj1 hle
        exact ⟨rj, hrjp, dvd_mul_of_dvd_left hrjM r,
          dvd_of_modEq_of_dvd (ha'M.add_right (6 * j)) hrjM hrja⟩
      · have hjeq : j = m + 1 := by omega
        subst hjeq
        refine ⟨r, hrp, dvd_mul_left r M, ?_⟩
        refine dvd_of_modEq_of_dvd (ha'r.add_right (6 * (m + 1))) (dvd_refl r) ?_
        have hsum : b + 6 * (m + 1) = r := by omega
        rw [hsum]

private lemma crt_block (k : ℕ) (hk : 1 ≤ k) :
    ∃ M a : ℕ, 0 < M ∧ 6 ∣ M ∧ a % 6 = 5 ∧
      Nat.Coprime a M ∧ Nat.Coprime (a + 6 * k) M ∧
      ∀ j : ℕ, 1 ≤ j → j < k → ∃ r : ℕ, r.Prime ∧ r ∣ M ∧ r ∣ (a + 6 * j) := by
  obtain ⟨M, a, h1, h2, h3, h4, h5, h6⟩ := crt_block_aux k (k - 1) (by omega)
  exact ⟨M, a, h1, h2, h3, h4, h5, fun j hj1 hjk => h6 j hj1 (by omega)⟩

private lemma asymp_dom {c C : ℝ} (hc : 0 < c) (X₀ : ℕ) :
    ∃ X : ℕ, 2 ≤ X ∧ X₀ ≤ X ∧
      C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 < c * (X : ℝ) := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (512 * max C 0 / c)
  let m : ℕ := max (max 2 X₀) m₀
  have hm2 : 2 ≤ m := le_trans (le_max_left 2 X₀) (le_max_left _ m₀)
  have hmX0 : X₀ ≤ m := le_trans (le_max_right 2 X₀) (le_max_left _ m₀)
  have hmm0 : m₀ ≤ m := le_max_right _ m₀
  let X : ℕ := m ^ 8
  have hm_le_X : m ≤ X := Nat.le_self_pow (by omega) m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hX_cast : (X : ℝ) = (m : ℝ) ^ 8 := by simp [X]
  have hsqrt : Real.sqrt (X : ℝ) = (m : ℝ) ^ 4 := by
    rw [hX_cast, show (m : ℝ) ^ 8 = ((m : ℝ) ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hlog_nonneg : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hlog_le : Real.log (X : ℝ) ≤ 8 * (m : ℝ) := by
    rw [hX_cast, Real.log_pow]
    push_cast
    have h1 : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos hm_pos
    linarith
  have hprod_le : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ 512 * (m : ℝ) ^ 7 := by
    rw [hsqrt]
    calc (m : ℝ) ^ 4 * (Real.log (X : ℝ)) ^ 3
        ≤ (m : ℝ) ^ 4 * (8 * (m : ℝ)) ^ 3 := by gcongr
      _ = 512 * (m : ℝ) ^ 7 := by ring
  have hterm_nonneg : 0 ≤ Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by positivity
  have hC_le : C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤
      (512 * max C 0) * (m : ℝ) ^ 7 := by
    calc C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3
        = C * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) := by ring
      _ ≤ max C 0 * (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) hterm_nonneg
      _ ≤ max C 0 * (512 * (m : ℝ) ^ 7) :=
          mul_le_mul_of_nonneg_left hprod_le (le_max_right C 0)
      _ = (512 * max C 0) * (m : ℝ) ^ 7 := by ring
  have hm_gt : 512 * max C 0 < c * (m : ℝ) := by
    have h1 : 512 * max C 0 / c < (m : ℝ) :=
      lt_of_lt_of_le hm₀ (by exact_mod_cast hmm0)
    have h2 : 512 * max C 0 < (m : ℝ) * c := (div_lt_iff₀ hc).mp h1
    linarith
  have hm7_pos : (0 : ℝ) < (m : ℝ) ^ 7 := by positivity
  refine ⟨X, le_trans hm2 hm_le_X, le_trans hmX0 hm_le_X, ?_⟩
  calc C * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3
      ≤ (512 * max C 0) * (m : ℝ) ^ 7 := hC_le
    _ < (c * (m : ℝ)) * (m : ℝ) ^ 7 := mul_lt_mul_of_pos_right hm_gt hm7_pos
    _ = c * (X : ℝ) := by rw [hX_cast]; ring

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334543.main := by
  intro h1 h2
  ext g
  constructor
  · exact gaps_subset g
  · rintro ⟨hgpos, k, rfl⟩
    have hk : 1 ≤ k := by omega
    obtain ⟨M, a, hMpos, h6M, ha6, hca, hcad, hblk⟩ := crt_block k hk
    obtain ⟨C, hC⟩ := h1 M a (6 * k) (by omega) (by omega)
    obtain ⟨c, hc, X₀, hX₀⟩ := h2 M a (6 * k) hMpos h6M (dvd_mul_right 6 k) (by omega) ha6 hca hcad
    obtain ⟨X, hX2, hXX0, hdom⟩ := asymp_dom (C := C) hc X₀
    have hex : ∃ t ∈ Finset.Icc 1 X, (M * t + a).Prime ∧ (M * t + a + 6 * k).Prime := by
      by_contra hno
      push Not at hno
      have hfilt : (Finset.Icc 1 X).filter
          (fun t => ¬((M * t + a).Prime ∧ (M * t + a + 6 * k).Prime)) = Finset.Icc 1 X := by
        refine Finset.filter_true_of_mem fun t ht => ?_
        intro hp
        exact hno t ht hp.1 hp.2
      have hlo := hX₀ X hXX0
      have hhi := hC X hX2
      rw [hfilt] at hhi
      linarith
    obtain ⟨t, ht, hp, hq⟩ := hex
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    refine ⟨M * t + a, M * t + a + 6 * k, ?_, by omega⟩
    have hMt6 : (M * t) % 6 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h6M t)
    have hp6 : (M * t + a) % 6 = 5 := by omega
    refine ⟨hp, hq, hp6, by omega, by omega, ?_⟩
    intro n hpn hnq hnp hn6
    have hd6 : 6 ∣ n - (M * t + a) := by omega
    obtain ⟨j, hj⟩ := hd6
    have hj1 : 1 ≤ j := by omega
    have hjk : j < k := by omega
    obtain ⟨r, hrp, hrM, hra⟩ := hblk j hj1 hjk
    have hrn : r ∣ n := by
      have hn_eq : n = M * t + (a + 6 * j) := by omega
      rw [hn_eq]
      exact dvd_add (dvd_mul_of_dvd_left hrM t) hra
    have hr_le_M : r ≤ M := Nat.le_of_dvd hMpos hrM
    have hM_le_Mt : M ≤ M * t := Nat.le_mul_of_pos_right M (by omega)
    have hr_lt_n : r < n := by omega
    have hreq : r = n := (hnp.eq_one_or_self_of_dvd r hrn).resolve_left hrp.ne_one
    omega

end OMA.R_oeis_a334543_R1
