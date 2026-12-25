import OMAReductions.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R1

-- Proof of computational-basis-optimality-for-nonlocal-stabilizer-renyi-p-0006.R1.H1:
-- Register-size invariance of computational-basis stabilizer purity
-- Credit: @csjune

namespace CBStatePurityInvariance

open BigOperators
open scoped ComplexConjugate
open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006

private def pauliSplitEquiv (n : ℕ) : (Fin (n + 1) → Fin 4) ≃ (Fin n → Fin 4) × Fin 4 where
  toFun q := (fun i => q i.castSucc, q (Fin.last n))
  invFun pair i := if h : i.val < n then pair.1 ⟨i.val, h⟩ else pair.2
  left_inv q := by
    funext i
    by_cases h : i.val < n
    · simp only [dif_pos h]
      congr 1
    · simp only [dif_neg h]
      congr 1
      apply Fin.ext
      have hi := i.isLt
      simp only [Fin.val_last]
      omega
  right_inv pair := by
    rcases pair with ⟨q0, qn⟩
    apply Prod.ext
    · funext i
      simp only [Fin.val_castSucc, dif_pos i.isLt]
    · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]

private lemma sum_cbState_collapse {nA nB r : ℕ} (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB)
    (μ : Fin r → ℝ) (f : Register nA → Register nB → ℂ) :
    (∑ a : Register nA, ∑ b : Register nB, cbState (nA := nA) (nB := nB) μ a b * f a b) =
      ∑ i : Fin r,
        (μ i : ℂ) * f ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩ ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩ := by
  have hinner :
      ∀ a : Register nA,
        (∑ b : Register nB, cbState (nA := nA) (nB := nB) μ a b * f a b) =
        if h : a.val < r then
          (μ ⟨a.val, h⟩ : ℂ) * f a ⟨a.val, lt_of_lt_of_le h hrB⟩
        else 0 := by
    intro a
    unfold cbState
    by_cases h : a.val < r
    · simp only [dif_pos h]
      rw [Finset.sum_eq_single (⟨a.val, lt_of_lt_of_le h hrB⟩ : Register nB)]
      · simp
      · intro b _ hne
        have hval : a.val ≠ b.val := fun heq => hne (Fin.ext heq.symm)
        simp [hval]
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · simp [dif_neg h]
  simp_rw [hinner]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Register nA => a.val < r)]
  have hzero :
      (∑ a ∈ Finset.univ.filter (fun a : Register nA => ¬ a.val < r),
        if h : a.val < r then
          (μ ⟨a.val, h⟩ : ℂ) * f a ⟨a.val, lt_of_lt_of_le h hrB⟩
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact dif_neg ha
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij (fun (i : Fin r) _ => (⟨i.val, lt_of_lt_of_le i.isLt hrA⟩ : Register nA))
    ?_ ?_ ?_ ?_
  · intro i _
    simp [i.isLt]
  · intro i _ j _ h
    exact Fin.ext (congrArg (Fin.val : Register nA → ℕ) h)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ⟨⟨a.val, ha⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    simp only [dif_pos i.isLt]

private lemma conj_cbState {nA nB r : ℕ} (μ : Fin r → ℝ) (a : Register nA) (b : Register nB) :
    conj (cbState (nA := nA) (nB := nB) μ a b) = cbState (nA := nA) (nB := nB) μ a b := by
  unfold cbState
  split_ifs
  · exact Complex.conj_ofReal _
  · exact map_zero conj
  · exact map_zero conj

private lemma pauliExpectation_cbState {nA nB r : ℕ} (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB)
    (μ : Fin r → ℝ) (p : Fin nA → Fin 4) (q : Fin nB → Fin 4) :
    pauliExpectation (cbState (nA := nA) (nB := nB) μ) p q =
      (∑ i : Fin r, ∑ j : Fin r,
        (μ i : ℂ) * (μ j : ℂ) *
          pauliStringEntry p ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩ ⟨j.val, lt_of_lt_of_le j.isLt hrA⟩ *
          pauliStringEntry q ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩ ⟨j.val, lt_of_lt_of_le j.isLt hrB⟩).re := by
  unfold pauliExpectation
  congr 1
  have h1 :
      (∑ a : Register nA, ∑ b : Register nB, ∑ c : Register nA, ∑ d : Register nB,
        conj (cbState (nA := nA) (nB := nB) μ a b) * pauliStringEntry p a c *
          pauliStringEntry q b d * cbState (nA := nA) (nB := nB) μ c d) =
      ∑ a : Register nA, ∑ b : Register nB,
        cbState (nA := nA) (nB := nB) μ a b *
          (∑ c : Register nA, ∑ d : Register nB,
            cbState (nA := nA) (nB := nB) μ c d *
              (pauliStringEntry p a c * pauliStringEntry q b d)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [conj_cbState, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [h1, sum_cbState_collapse hrA hrB μ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_cbState_collapse hrA hrB μ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma pauliEntry_false_false (x : Fin 4) :
    pauliEntry x false false = if x.val = 0 ∨ x.val = 3 then 1 else 0 := by
  fin_cases x <;> simp [pauliEntry]

private lemma pauliStringEntry_succ {n : ℕ} (q : Fin (n + 1) → Fin 4)
    (a c : ℕ) (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    pauliStringEntry q ⟨a, lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))⟩
        ⟨c, lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))⟩ =
      pauliStringEntry (fun i : Fin n => q i.castSucc) ⟨a, ha⟩ ⟨c, hc⟩ *
        pauliEntry (q (Fin.last n)) false false := by
  unfold pauliStringEntry
  rw [Fin.prod_univ_castSucc]
  have hba : a.testBit n = false := Nat.testBit_lt_two_pow ha
  have hbc : c.testBit n = false := Nat.testBit_lt_two_pow hc
  simp only [Fin.val_castSucc, Fin.val_last, hba, hbc]

private lemma stabilizerPurity_cbState_succ_right (nA nB r : ℕ)
    (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB) (μ : Fin r → ℝ) :
    stabilizerPurity (cbState (nA := nA) (nB := nB + 1) μ) =
      stabilizerPurity (cbState (nA := nA) (nB := nB) μ) := by
  have hrB' : r ≤ 2 ^ (nB + 1) := le_trans hrB (Nat.pow_le_pow_right (by decide) (Nat.le_succ nB))
  unfold stabilizerPurity
  have hsum :
      (∑ p : Fin nA → Fin 4, ∑ q : Fin (nB + 1) → Fin 4,
        (pauliExpectation (cbState (nA := nA) (nB := nB + 1) μ) p q) ^ 4) =
      2 * (∑ p : Fin nA → Fin 4, ∑ q0 : Fin nB → Fin 4,
        (pauliExpectation (cbState (nA := nA) (nB := nB) μ) p q0) ^ 4) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_equiv (pauliSplitEquiv nB)
      (fun q => (pauliExpectation (cbState (nA := nA) (nB := nB + 1) μ) p q) ^ 4)
      (fun pair => (pauliExpectation (cbState (nA := nA) (nB := nB + 1) μ) p
        ((pauliSplitEquiv nB).symm pair)) ^ 4)
      (fun q => by simp)]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q0 _ => ?_
    have hexp :
        ∀ qn : Fin 4,
          pauliExpectation (cbState (nA := nA) (nB := nB + 1) μ) p
            ((pauliSplitEquiv nB).symm (q0, qn)) =
          if qn.val = 0 ∨ qn.val = 3 then
            pauliExpectation (cbState (nA := nA) (nB := nB) μ) p q0
          else 0 := by
      intro qn
      rw [pauliExpectation_cbState hrA hrB' μ, pauliExpectation_cbState hrA hrB μ]
      have hfst : (fun i : Fin nB => (pauliSplitEquiv nB).symm (q0, qn) i.castSucc) = q0 := by
        funext i
        have := congrFun (congrArg Prod.fst ((pauliSplitEquiv nB).apply_symm_apply (q0, qn))) i
        exact this
      have hsnd : (pauliSplitEquiv nB).symm (q0, qn) (Fin.last nB) = qn :=
        congrArg Prod.snd ((pauliSplitEquiv nB).apply_symm_apply (q0, qn))
      have hterm :
          ∀ i j : Fin r,
            pauliStringEntry ((pauliSplitEquiv nB).symm (q0, qn))
              ⟨i.val, lt_of_lt_of_le i.isLt hrB'⟩ ⟨j.val, lt_of_lt_of_le j.isLt hrB'⟩ =
            pauliStringEntry q0 ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩
              ⟨j.val, lt_of_lt_of_le j.isLt hrB⟩ * pauliEntry qn false false := by
        intro i j
        have h := pauliStringEntry_succ ((pauliSplitEquiv nB).symm (q0, qn))
          i.val j.val (lt_of_lt_of_le i.isLt hrB) (lt_of_lt_of_le j.isLt hrB)
        rw [hfst, hsnd] at h
        exact h
      simp_rw [hterm, pauliEntry_false_false]
      by_cases h03 : qn.val = 0 ∨ qn.val = 3
      · simp only [if_pos h03, mul_one]
      · simp only [if_neg h03, mul_zero, Finset.sum_const_zero, Complex.zero_re]
    simp_rw [hexp]
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    have h3 : (3 : Fin 4).val = 3 := rfl
    rw [h3]
    norm_num
    ring
  rw [hsum]
  have hpow : (2 : ℝ) ^ (nA + (nB + 1)) = 2 * (2 : ℝ) ^ (nA + nB) := by
    rw [← Nat.add_assoc, pow_succ, mul_comm]
  rw [hpow, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma stabilizerPurity_cbState_add_right (nA nB d r : ℕ)
    (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB) (μ : Fin r → ℝ) :
    stabilizerPurity (cbState (nA := nA) (nB := nB + d) μ) =
      stabilizerPurity (cbState (nA := nA) (nB := nB) μ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hrBd : r ≤ 2 ^ (nB + d) :=
      le_trans hrB (Nat.pow_le_pow_right (by decide) (Nat.le_add_right nB d))
    rw [← Nat.add_assoc, stabilizerPurity_cbState_succ_right nA (nB + d) r hrA hrBd μ, ih]

private lemma stabilizerPurity_cbState_swap (nA nB r : ℕ)
    (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB) (μ : Fin r → ℝ) :
    stabilizerPurity (cbState (nA := nA) (nB := nB) μ) =
      stabilizerPurity (cbState (nA := nB) (nB := nA) μ) := by
  unfold stabilizerPurity
  have hexp :
      ∀ (p : Fin nA → Fin 4) (q : Fin nB → Fin 4),
        pauliExpectation (cbState (nA := nA) (nB := nB) μ) p q =
          pauliExpectation (cbState (nA := nB) (nB := nA) μ) q p := by
    intro p q
    rw [pauliExpectation_cbState hrA hrB μ, pauliExpectation_cbState hrB hrA μ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Nat.add_comm nA nB]

private lemma stabilizerPurity_cbState_eq_max (nA nB M r : ℕ)
    (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB) (hAM : nA ≤ M) (hBM : nB ≤ M) (μ : Fin r → ℝ) :
    stabilizerPurity (cbState (nA := nA) (nB := nB) μ) =
      stabilizerPurity (cbState (nA := M) (nB := M) μ) := by
  have hrM : r ≤ 2 ^ M := le_trans hrA (Nat.pow_le_pow_right (by decide) hAM)
  obtain ⟨dB, hMB⟩ := Nat.exists_eq_add_of_le hBM
  obtain ⟨dA, hMA⟩ := Nat.exists_eq_add_of_le hAM
  calc
    stabilizerPurity (cbState (nA := nA) (nB := nB) μ)
        = stabilizerPurity (cbState (nA := nA) (nB := nB + dB) μ) :=
          (stabilizerPurity_cbState_add_right nA nB dB r hrA hrB μ).symm
    _ = stabilizerPurity (cbState (nA := nA) (nB := M) μ) := by rw [← hMB]
    _ = stabilizerPurity (cbState (nA := M) (nB := nA) μ) :=
          stabilizerPurity_cbState_swap nA M r hrA hrM μ
    _ = stabilizerPurity (cbState (nA := M) (nB := nA + dA) μ) :=
          (stabilizerPurity_cbState_add_right M nA dA r hrM hrA μ).symm
    _ = stabilizerPurity (cbState (nA := M) (nB := M) μ) := by rw [← hMA]

end CBStatePurityInvariance

theorem OMA.solution :
    OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R1.H1 := by
  intro nA nB nC nD r _ hrA hrB hrC hrD μ
  let M := max (max nA nB) (max nC nD)
  have h1 := CBStatePurityInvariance.stabilizerPurity_cbState_eq_max nA nB M r hrA hrB
    (le_trans (le_max_left nA nB) (le_max_left _ _))
    (le_trans (le_max_right nA nB) (le_max_left _ _)) μ
  have h2 := CBStatePurityInvariance.stabilizerPurity_cbState_eq_max nC nD M r hrC hrD
    (le_trans (le_max_left nC nD) (le_max_right _ _))
    (le_trans (le_max_right nC nD) (le_max_right _ _)) μ
  exact h1.trans h2.symm
