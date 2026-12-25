import OMAStatements.S_oeis_a108770

-- Reduction oeis-a108770.R1 of A108770: Numbers k such that k^2 + (k+1)^2 is a brilliant number.
-- Credit: @csjune (algebraic quartic factorization family approach inspired by desk note of @wzwzwz9394)
-- Splits A108770 into:
--   H1 (algebraic / Diophantine): existence of an admissible irreducible polynomial factorization
--      K^2 + (K+1)^2 = P1 * P2, (K+1)^2 + (K+2)^2 = P3 * P4 with common decimal-digit window.
--   H2 (analytic / Bateman-Horn): simultaneous primality of 4 admissible irreducible integer
--      polynomials on decimal-scaling intervals [a * 10^m, b * 10^m].

namespace OMA.R_oeis_a108770_R1

open OMA.S_oeis_a108770

/-- Existence of an admissible irreducible polynomial parameterization of consecutive brilliant
candidates with a shared decimal-digit leading-coefficient window. -/
def H1 : Prop :=
  ∃ (D s a b : ℕ) (K P₁ P₂ P₃ P₄ : Polynomial ℤ),
    0 < D ∧ 0 < a ∧ a < b ∧
    0 < K.natDegree ∧ 0 < K.leadingCoeff ∧
    Irreducible P₁ ∧ Irreducible P₂ ∧ Irreducible P₃ ∧ Irreducible P₄ ∧
    P₁.natDegree = D ∧ P₂.natDegree = D ∧ P₃.natDegree = D ∧ P₄.natDegree = D ∧
    0 < P₁.leadingCoeff ∧ 0 < P₂.leadingCoeff ∧ 0 < P₃.leadingCoeff ∧ 0 < P₄.leadingCoeff ∧
    (∀ p : ℕ, p.Prime → ∃ n : ℕ,
      ¬ ((p : ℤ) ∣ P₁.eval (n : ℤ) * P₂.eval (n : ℤ) * P₃.eval (n : ℤ) * P₄.eval (n : ℤ))) ∧
    P₁ * P₂ = K ^ 2 + (K + 1) ^ 2 ∧
    P₃ * P₄ = (K + 1) ^ 2 + (K + 2) ^ 2 ∧
    (10 : ℤ) ^ s < P₁.leadingCoeff * (a : ℤ) ^ D ∧
    P₁.leadingCoeff * (b : ℤ) ^ D < (10 : ℤ) ^ (s + 1) ∧
    (10 : ℤ) ^ s < P₂.leadingCoeff * (a : ℤ) ^ D ∧
    P₂.leadingCoeff * (b : ℤ) ^ D < (10 : ℤ) ^ (s + 1) ∧
    (10 : ℤ) ^ s < P₃.leadingCoeff * (a : ℤ) ^ D ∧
    P₃.leadingCoeff * (b : ℤ) ^ D < (10 : ℤ) ^ (s + 1) ∧
    (10 : ℤ) ^ s < P₄.leadingCoeff * (a : ℤ) ^ D ∧
    P₄.leadingCoeff * (b : ℤ) ^ D < (10 : ℤ) ^ (s + 1)

/-- Simultaneous primality (Bateman-Horn / Schinzel H) on decimal-scaling windows [a * 10^m, b * 10^m]
for four admissible irreducible integer polynomials of common positive degree. -/
def H2 : Prop :=
  ∀ (D a b : ℕ) (P₁ P₂ P₃ P₄ : Polynomial ℤ),
    0 < D → 0 < a → a < b →
    Irreducible P₁ → Irreducible P₂ → Irreducible P₃ → Irreducible P₄ →
    P₁.natDegree = D → P₂.natDegree = D → P₃.natDegree = D → P₄.natDegree = D →
    0 < P₁.leadingCoeff → 0 < P₂.leadingCoeff → 0 < P₃.leadingCoeff → 0 < P₄.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ,
      ¬ ((p : ℤ) ∣ P₁.eval (n : ℤ) * P₂.eval (n : ℤ) * P₃.eval (n : ℤ) * P₄.eval (n : ℤ))) →
    ∀ M : ℕ, ∃ m n : ℕ, M ≤ m ∧ a * 10 ^ m ≤ n ∧ n ≤ b * 10 ^ m ∧
      (P₁.eval (n : ℤ)).natAbs.Prime ∧ (P₂.eval (n : ℤ)).natAbs.Prime ∧
      (P₃.eval (n : ℤ)).natAbs.Prime ∧ (P₄.eval (n : ℤ)).natAbs.Prime

section

private lemma digits_len_of_bounds {v d : ℕ} (hlo : 10 ^ d ≤ v) (hhi : v < 10 ^ (d + 1)) :
    (Nat.digits 10 v).length = d + 1 := by
  have hv0 : v ≠ 0 := by
    have hpos : 0 < 10 ^ d := by positivity
    omega
  rw [Nat.digits_len 10 v (by omega) hv0]
  have hlog : Nat.log 10 v = d := le_antisymm
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hv0 hhi))
    (Nat.le_log_of_pow_le (by omega) hlo)
  rw [hlog]

private lemma poly_eval_sub_lead_abs_le (P : Polynomial ℤ) {D : ℕ} (hD : 0 < D)
    (hdeg : P.natDegree = D) {n : ℕ} (hn : 1 ≤ n) :
    |P.eval (n : ℤ) - P.leadingCoeff * (n : ℤ) ^ D| ≤
      (∑ j ∈ Finset.range D, |P.coeff j|) * (n : ℤ) ^ (D - 1) := by
  have heval : P.eval (n : ℤ) = ∑ j ∈ Finset.range (D + 1), P.coeff j * (n : ℤ) ^ j := by
    rw [Polynomial.eval_eq_sum_range, hdeg]
  have hlead : P.coeff D = P.leadingCoeff := by
    rw [← hdeg, Polynomial.coeff_natDegree]
  rw [heval, Finset.sum_range_succ, hlead, add_sub_cancel_right]
  calc
    |∑ j ∈ Finset.range D, P.coeff j * (n : ℤ) ^ j|
        ≤ ∑ j ∈ Finset.range D, |P.coeff j * (n : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range D, |P.coeff j| * (n : ℤ) ^ (D - 1) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjD : j ≤ D - 1 := by
          have := Finset.mem_range.mp hj
          omega
        have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
        have hnn : (0 : ℤ) ≤ (n : ℤ) ^ j := by positivity
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 hjD) (abs_nonneg _)
    _ = (∑ j ∈ Finset.range D, |P.coeff j|) * (n : ℤ) ^ (D - 1) := by
        rw [Finset.sum_mul]

private lemma poly_window_bounds (P : Polynomial ℤ) {D s a b : ℕ}
    (hD : 0 < D) (ha : 0 < a) (hab : a < b)
    (hdeg : P.natDegree = D) (hlc : 0 < P.leadingCoeff)
    (hlo : (10 : ℤ) ^ s < P.leadingCoeff * (a : ℤ) ^ D)
    (hhi : P.leadingCoeff * (b : ℤ) ^ D < (10 : ℤ) ^ (s + 1)) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → a * 10 ^ m ≤ n → n ≤ b * 10 ^ m →
      (10 : ℤ) ^ (s + D * m) ≤ P.eval (n : ℤ) ∧
        P.eval (n : ℤ) < (10 : ℤ) ^ (s + D * m + 1) := by
  let R : ℤ := ∑ j ∈ Finset.range D, |P.coeff j|
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨R.toNat * b ^ (D - 1) + 1, fun m n hm hna hnb => ?_⟩
  have hn1 : 1 ≤ n := by
    have h10 : 1 ≤ 10 ^ m := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have habs := poly_eval_sub_lead_abs_le P hD hdeg hn1
  have hRb_lt : R * (b : ℤ) ^ (D - 1) < (10 : ℤ) ^ m := by
    have hR_eq : (R.toNat : ℤ) = R := Int.toNat_of_nonneg hR0
    have hm_lt : m < 10 ^ m := Nat.lt_pow_self (by omega : 1 < 10)
    have hnat : R.toNat * b ^ (D - 1) < 10 ^ m := by omega
    have hz : ((R.toNat * b ^ (D - 1) : ℕ) : ℤ) < ((10 ^ m : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hz
    rwa [hR_eq] at hz
  have herr : R * (n : ℤ) ^ (D - 1) < (10 : ℤ) ^ (D * m) := by
    have hnbz : (n : ℤ) ≤ (b : ℤ) * (10 : ℤ) ^ m := by exact_mod_cast hnb
    have hpow : (n : ℤ) ^ (D - 1) ≤ (b : ℤ) ^ (D - 1) * (10 : ℤ) ^ ((D - 1) * m) := by
      calc
        (n : ℤ) ^ (D - 1) ≤ ((b : ℤ) * (10 : ℤ) ^ m) ^ (D - 1) :=
          pow_le_pow_left₀ (by positivity) hnbz (D - 1)
        _ = (b : ℤ) ^ (D - 1) * ((10 : ℤ) ^ m) ^ (D - 1) := mul_pow _ _ _
        _ = (b : ℤ) ^ (D - 1) * (10 : ℤ) ^ ((D - 1) * m) := by rw [← pow_mul, mul_comm m (D - 1)]
    have h10pos : (0 : ℤ) < (10 : ℤ) ^ ((D - 1) * m) := by positivity
    have hmul : R * (b : ℤ) ^ (D - 1) * (10 : ℤ) ^ ((D - 1) * m) <
        (10 : ℤ) ^ m * (10 : ℤ) ^ ((D - 1) * m) :=
      mul_lt_mul_of_pos_right hRb_lt h10pos
    have hexp : (10 : ℤ) ^ m * (10 : ℤ) ^ ((D - 1) * m) = (10 : ℤ) ^ (D * m) := by
      rw [← pow_add]
      congr 1
      have : 1 * m + (D - 1) * m = D * m := by
        rw [← add_mul]
        congr 1
        omega
      omega
    calc
      R * (n : ℤ) ^ (D - 1) ≤ R * ((b : ℤ) ^ (D - 1) * (10 : ℤ) ^ ((D - 1) * m)) :=
        mul_le_mul_of_nonneg_left hpow hR0
      _ = R * (b : ℤ) ^ (D - 1) * (10 : ℤ) ^ ((D - 1) * m) := by ring
      _ < (10 : ℤ) ^ (D * m) := hexp ▸ hmul
  have h10Dm_pos : (0 : ℤ) < (10 : ℤ) ^ (D * m) := by positivity
  have hlo_lead : (10 : ℤ) ^ (s + D * m) + (10 : ℤ) ^ (D * m) ≤ P.leadingCoeff * (n : ℤ) ^ D := by
    have hnaz : (a : ℤ) * (10 : ℤ) ^ m ≤ (n : ℤ) := by exact_mod_cast hna
    have hpow : (a : ℤ) ^ D * (10 : ℤ) ^ (D * m) ≤ (n : ℤ) ^ D := by
      calc
        (a : ℤ) ^ D * (10 : ℤ) ^ (D * m) = (a : ℤ) ^ D * ((10 : ℤ) ^ m) ^ D := by
          rw [← pow_mul, mul_comm m D]
        _ = ((a : ℤ) * (10 : ℤ) ^ m) ^ D := (mul_pow _ _ _).symm
        _ ≤ (n : ℤ) ^ D := pow_le_pow_left₀ (by positivity) hnaz D
    have h1 : ((10 : ℤ) ^ s + 1) * (10 : ℤ) ^ (D * m) ≤
        (P.leadingCoeff * (a : ℤ) ^ D) * (10 : ℤ) ^ (D * m) :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt h10Dm_pos)
    have h2 : (P.leadingCoeff * (a : ℤ) ^ D) * (10 : ℤ) ^ (D * m) ≤ P.leadingCoeff * (n : ℤ) ^ D := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (le_of_lt hlc)
    have h3 : (10 : ℤ) ^ (s + D * m) + (10 : ℤ) ^ (D * m) =
        ((10 : ℤ) ^ s + 1) * (10 : ℤ) ^ (D * m) := by
      rw [pow_add]; ring
    linarith
  have hhi_lead : P.leadingCoeff * (n : ℤ) ^ D ≤ (10 : ℤ) ^ (s + D * m + 1) - (10 : ℤ) ^ (D * m) := by
    have hnbz : (n : ℤ) ≤ (b : ℤ) * (10 : ℤ) ^ m := by exact_mod_cast hnb
    have hpow : (n : ℤ) ^ D ≤ (b : ℤ) ^ D * (10 : ℤ) ^ (D * m) := by
      calc
        (n : ℤ) ^ D ≤ ((b : ℤ) * (10 : ℤ) ^ m) ^ D :=
          pow_le_pow_left₀ (by positivity) hnbz D
        _ = (b : ℤ) ^ D * ((10 : ℤ) ^ m) ^ D := mul_pow _ _ _
        _ = (b : ℤ) ^ D * (10 : ℤ) ^ (D * m) := by rw [← pow_mul, mul_comm m D]
    have h1 : P.leadingCoeff * (n : ℤ) ^ D ≤
        (P.leadingCoeff * (b : ℤ) ^ D) * (10 : ℤ) ^ (D * m) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (le_of_lt hlc)
    have h2 : (P.leadingCoeff * (b : ℤ) ^ D) * (10 : ℤ) ^ (D * m) ≤
        ((10 : ℤ) ^ (s + 1) - 1) * (10 : ℤ) ^ (D * m) :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt h10Dm_pos)
    have h3 : (10 : ℤ) ^ (s + D * m + 1) - (10 : ℤ) ^ (D * m) =
        ((10 : ℤ) ^ (s + 1) - 1) * (10 : ℤ) ^ (D * m) := by
      have hexp : s + D * m + 1 = (s + 1) + D * m := by omega
      rw [hexp, pow_add]; ring
    linarith
  have ⟨hl, hu⟩ := abs_le.mp habs
  constructor <;> linarith

private lemma poly_gt_eventually (K : Polynomial ℤ) (hdeg : 0 < K.natDegree)
    (hlc : 0 < K.leadingCoeff) (B : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (B : ℤ) < K.eval (n : ℤ) := by
  let R : ℤ := ∑ j ∈ Finset.range K.natDegree, |K.coeff j|
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨R.toNat + B + 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have habs := poly_eval_sub_lead_abs_le K hdeg rfl hn1
  have h1 : (1 : ℤ) ≤ (n : ℤ) ^ (K.natDegree - 1) := by
    have : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn1
    exact one_le_pow₀ this
  have hpow : (n : ℤ) ^ K.natDegree = (n : ℤ) * (n : ℤ) ^ (K.natDegree - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hlc1 : (1 : ℤ) ≤ K.leadingCoeff := by omega
  have hlead : (n : ℤ) * (n : ℤ) ^ (K.natDegree - 1) ≤ K.leadingCoeff * (n : ℤ) ^ K.natDegree := by
    rw [hpow]
    have hpos : (0 : ℤ) ≤ (n : ℤ) * (n : ℤ) ^ (K.natDegree - 1) := by positivity
    nlinarith
  have hR_eq : (R.toNat : ℤ) = R := Int.toNat_of_nonneg hR0
  have hnR : (B : ℤ) + 2 ≤ (n : ℤ) - R := by
    have : ((R.toNat + B + 2 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    push_cast at this
    linarith
  have hdiff : (B : ℤ) + 2 ≤ ((n : ℤ) - R) * (n : ℤ) ^ (K.natDegree - 1) := by
    nlinarith
  have ⟨hl, _⟩ := abs_le.mp habs
  nlinarith

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108770.main := by
  intro h1 h2
  rcases h1 with
    ⟨D, s, a, b, K, P₁, P₂, P₃, P₄,
      hD, ha, hab, hKdeg, hKlc,
      hI1, hI2, hI3, hI4,
      hd1, hd2, hd3, hd4,
      hlc1, hlc2, hlc3, hlc4,
      hadm, hfac1, hfac2,
      hlo1, hhi1, hlo2, hhi2, hlo3, hhi3, hlo4, hhi4⟩
  obtain ⟨M₁, hM₁⟩ := poly_window_bounds P₁ hD ha hab hd1 hlc1 hlo1 hhi1
  obtain ⟨M₂, hM₂⟩ := poly_window_bounds P₂ hD ha hab hd2 hlc2 hlo2 hhi2
  obtain ⟨M₃, hM₃⟩ := poly_window_bounds P₃ hD ha hab hd3 hlc3 hlo3 hhi3
  obtain ⟨M₄, hM₄⟩ := poly_window_bounds P₄ hD ha hab hd4 hlc4 hlo4 hhi4
  refine Set.infinite_of_forall_exists_gt (fun B => ?_)
  obtain ⟨NK, hNK⟩ := poly_gt_eventually K hKdeg hKlc B
  let M := max (max M₁ M₂) (max (max M₃ M₄) NK)
  obtain ⟨m, n, hm, hna, hnb, hp1, hp2, hp3, hp4⟩ :=
    h2 D a b P₁ P₂ P₃ P₄ hD ha hab hI1 hI2 hI3 hI4 hd1 hd2 hd3 hd4 hlc1 hlc2 hlc3 hlc4 hadm M
  have h1b := hM₁ m n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm) hna hnb
  have h2b := hM₂ m n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm) hna hnb
  have h3b := hM₃ m n (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hm) hna hnb
  have h4b := hM₄ m n (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hm) hna hnb
  have hNK_le : NK ≤ n := by
    have hNK_m : NK ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hm_lt : m < 10 ^ m := Nat.lt_pow_self (by omega : 1 < 10)
    have h10_le : 10 ^ m ≤ a * 10 ^ m := Nat.le_mul_of_pos_left _ ha
    omega
  have hKB : (B : ℤ) < K.eval (n : ℤ) := hNK n hNK_le
  have hK0 : 0 ≤ K.eval (n : ℤ) := by omega
  let k : ℕ := (K.eval (n : ℤ)).natAbs
  have hk_cast : (k : ℤ) = K.eval (n : ℤ) := Int.natAbs_of_nonneg hK0
  have hBk : B < k := by omega
  have h10pos : (0 : ℤ) ≤ (10 : ℤ) ^ (s + D * m) := by positivity
  have hp1_eq : ((P₁.eval (n : ℤ)).natAbs : ℤ) = P₁.eval (n : ℤ) :=
    Int.natAbs_of_nonneg (le_trans h10pos h1b.1)
  have hp2_eq : ((P₂.eval (n : ℤ)).natAbs : ℤ) = P₂.eval (n : ℤ) :=
    Int.natAbs_of_nonneg (le_trans h10pos h2b.1)
  have hp3_eq : ((P₃.eval (n : ℤ)).natAbs : ℤ) = P₃.eval (n : ℤ) :=
    Int.natAbs_of_nonneg (le_trans h10pos h3b.1)
  have hp4_eq : ((P₄.eval (n : ℤ)).natAbs : ℤ) = P₄.eval (n : ℤ) :=
    Int.natAbs_of_nonneg (le_trans h10pos h4b.1)
  have hdig1 : (Nat.digits 10 (P₁.eval (n : ℤ)).natAbs).length = s + D * m + 1 :=
    digits_len_of_bounds (by exact_mod_cast (hp1_eq.symm ▸ h1b.1)) (by exact_mod_cast (hp1_eq.symm ▸ h1b.2))
  have hdig2 : (Nat.digits 10 (P₂.eval (n : ℤ)).natAbs).length = s + D * m + 1 :=
    digits_len_of_bounds (by exact_mod_cast (hp2_eq.symm ▸ h2b.1)) (by exact_mod_cast (hp2_eq.symm ▸ h2b.2))
  have hdig3 : (Nat.digits 10 (P₃.eval (n : ℤ)).natAbs).length = s + D * m + 1 :=
    digits_len_of_bounds (by exact_mod_cast (hp3_eq.symm ▸ h3b.1)) (by exact_mod_cast (hp3_eq.symm ▸ h3b.2))
  have hdig4 : (Nat.digits 10 (P₄.eval (n : ℤ)).natAbs).length = s + D * m + 1 :=
    digits_len_of_bounds (by exact_mod_cast (hp4_eq.symm ▸ h4b.1)) (by exact_mod_cast (hp4_eq.symm ▸ h4b.2))
  have hmul1 : k ^ 2 + (k + 1) ^ 2 = (P₁.eval (n : ℤ)).natAbs * (P₂.eval (n : ℤ)).natAbs := by
    have hev := congrArg (Polynomial.eval (n : ℤ)) hfac1
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one] at hev
    rw [← hp1_eq, ← hp2_eq, ← hk_cast] at hev
    exact_mod_cast hev.symm
  have hmul2 : (k + 1) ^ 2 + (k + 1 + 1) ^ 2 =
      (P₃.eval (n : ℤ)).natAbs * (P₄.eval (n : ℤ)).natAbs := by
    have hev := congrArg (Polynomial.eval (n : ℤ)) hfac2
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_ofNat] at hev
    rw [← hp3_eq, ← hp4_eq, ← hk_cast] at hev
    have hev' : ((k : ℤ) + 1) ^ 2 + ((k : ℤ) + 1 + 1) ^ 2 =
        ((P₃.eval (n : ℤ)).natAbs : ℤ) * ((P₄.eval (n : ℤ)).natAbs : ℤ) := by
      linarith
    exact_mod_cast hev'
  refine ⟨k, ⟨⟨(P₁.eval (n : ℤ)).natAbs, (P₂.eval (n : ℤ)).natAbs, hp1, hp2, hmul1, hdig1.trans hdig2.symm⟩,
    ⟨(P₃.eval (n : ℤ)).natAbs, (P₄.eval (n : ℤ)).natAbs, hp3, hp4, hmul2, hdig3.trans hdig4.symm⟩⟩, hBk⟩

end OMA.R_oeis_a108770_R1
