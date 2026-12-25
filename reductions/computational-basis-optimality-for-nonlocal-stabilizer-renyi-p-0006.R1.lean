import OMAStatements.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006

-- Reduction computational-basis-optimality-for-nonlocal-stabilizer-renyi-p-0006.R1 of Computational-basis optimality for nonlocal stabilizer Rényi entropy
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R1

open BigOperators
open scoped ComplexConjugate
open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006

def H1 : Prop :=
  ∀ (nA nB nC nD r : ℕ), 0 < r → r ≤ 2 ^ nA → r ≤ 2 ^ nB → r ≤ 2 ^ nC → r ≤ 2 ^ nD →
    ∀ (μ : Fin r → ℝ),
      stabilizerPurity (cbState (nA := nA) (nB := nB) μ) =
        stabilizerPurity (cbState (nA := nC) (nB := nD) μ)

def H2 : Prop :=
  ∀ (nA nB r : ℕ), 1 ≤ nA → 1 ≤ nB → 0 < r → r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) →
    ∀ (U : LocalMatrix nA) (V : LocalMatrix nB),
      IsLocalUnitary U → IsLocalUnitary V →
      (stabilizerPurity (localAction U V (cbState (nA := nA) (nB := nB) μ))) ^ 2 ≤
        stabilizerPurity (localAction U (fun i j => conj (U i j))
          (cbState (nA := nA) (nB := nA) μ)) *
        stabilizerPurity (localAction (fun i j => conj (V i j)) V
          (cbState (nA := nB) (nB := nB) μ))

def H3 : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 0 < r → r ≤ 2 ^ n →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ → (∑ i, (μ i) ^ 2) = 1 →
    ∀ (U : LocalMatrix n), IsLocalUnitary U →
      stabilizerPurity (localAction U (fun i j => conj (U i j))
        (cbState (nA := n) (nB := n) μ)) ≤
        stabilizerPurity (cbState (nA := n) (nB := n) μ)

lemma isLocalUnitary_conj {n : ℕ} {U : LocalMatrix n} (hU : IsLocalUnitary U) :
    IsLocalUnitary (fun i j => conj (U i j)) := by
  intro j k
  have h := congrArg conj (hU j k)
  rw [map_sum] at h
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, apply_ite, map_one,
    map_zero] at h ⊢
  exact h

lemma isLocalUnitary_mul {n : ℕ} {U A : LocalMatrix n}
    (hU : IsLocalUnitary U) (hA : IsLocalUnitary A) :
    IsLocalUnitary (fun i k => ∑ m : Register n, U i m * A m k) := by
  intro j k
  have h1 :
      (∑ i : Register n, conj (∑ m : Register n, U i m * A m j) *
        (∑ l : Register n, U i l * A l k)) =
      ∑ m : Register n, ∑ l : Register n,
        (∑ i : Register n, conj (U i m) * U i l) * (conj (A m j) * A l k) := by
    calc
      (∑ i : Register n, conj (∑ m : Register n, U i m * A m j) *
          (∑ l : Register n, U i l * A l k))
          = ∑ i : Register n, ∑ m : Register n, ∑ l : Register n,
              (conj (U i m) * U i l) * (conj (A m j) * A l k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [map_mul]
            ring
      _ = ∑ m : Register n, ∑ i : Register n, ∑ l : Register n,
            (conj (U i m) * U i l) * (conj (A m j) * A l k) := Finset.sum_comm
      _ = ∑ m : Register n, ∑ l : Register n, ∑ i : Register n,
            (conj (U i m) * U i l) * (conj (A m j) * A l k) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m : Register n, ∑ l : Register n,
            (∑ i : Register n, conj (U i m) * U i l) * (conj (A m j) * A l k) := by
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
  rw [h1]
  have h2 :
      (∑ m : Register n, ∑ l : Register n,
        (∑ i : Register n, conj (U i m) * U i l) * (conj (A m j) * A l k)) =
      ∑ m : Register n, conj (A m j) * A m k := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hU m, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h2]
  exact hA j k

lemma sum_comm4 {α β γ δ ε : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] (f : α → β → γ → δ → ε → ℂ) :
    (∑ x : α, ∑ a : β, ∑ b : γ, ∑ c : δ, ∑ d : ε, f x a b c d) =
      ∑ a : β, ∑ b : γ, ∑ c : δ, ∑ d : ε, ∑ x : α, f x a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma localAction_comp {nA nB : ℕ} (U A : LocalMatrix nA) (V B : LocalMatrix nB)
    (φ : State nA nB) :
    localAction U V (localAction A B φ) =
      localAction (fun a c => ∑ m : Register nA, U a m * A m c)
        (fun b d => ∑ l : Register nB, V b l * B l d) φ := by
  funext a b
  unfold localAction
  calc
    (∑ m : Register nA, ∑ l : Register nB,
        U a m * V b l * ∑ c : Register nA, ∑ d : Register nB, A m c * B l d * φ c d)
        = ∑ m : Register nA, ∑ l : Register nB, ∑ c : Register nA, ∑ d : Register nB,
            (U a m * A m c) * (V b l * B l d) * φ c d := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          ring
    _ = ∑ m : Register nA, ∑ c : Register nA, ∑ l : Register nB, ∑ d : Register nB,
          (U a m * A m c) * (V b l * B l d) * φ c d := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ c : Register nA, ∑ m : Register nA, ∑ l : Register nB, ∑ d : Register nB,
          (U a m * A m c) * (V b l * B l d) * φ c d := Finset.sum_comm
    _ = ∑ c : Register nA, ∑ m : Register nA, ∑ d : Register nB, ∑ l : Register nB,
          (U a m * A m c) * (V b l * B l d) * φ c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ c : Register nA, ∑ d : Register nB, ∑ m : Register nA, ∑ l : Register nB,
          (U a m * A m c) * (V b l * B l d) * φ c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c : Register nA, ∑ d : Register nB,
          (∑ m : Register nA, U a m * A m c) * (∑ l : Register nB, V b l * B l d) * φ c d := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]

lemma isUnitState_localAction {nA nB : ℕ} {U : LocalMatrix nA} {V : LocalMatrix nB}
    {ψ : State nA nB} (hψ : IsUnitState ψ) (hU : IsLocalUnitary U) (hV : IsLocalUnitary V) :
    IsUnitState (localAction U V ψ) := by
  unfold IsUnitState at hψ ⊢
  have hC :
      (∑ a : Register nA, ∑ b : Register nB,
        conj (localAction U V ψ a b) * localAction U V ψ a b) =
      ∑ c : Register nA, ∑ d : Register nB, conj (ψ c d) * ψ c d := by
    unfold localAction
    have hstep :
        (∑ a : Register nA, ∑ b : Register nB,
          conj (∑ c : Register nA, ∑ d : Register nB, U a c * V b d * ψ c d) *
            (∑ c' : Register nA, ∑ d' : Register nB, U a c' * V b d' * ψ c' d')) =
        ∑ c : Register nA, ∑ d : Register nB, ∑ c' : Register nA, ∑ d' : Register nB,
          (∑ a : Register nA, conj (U a c) * U a c') *
            (∑ b : Register nB, conj (V b d) * V b d') *
            (conj (ψ c d) * ψ c' d') := by
      calc
        (∑ a : Register nA, ∑ b : Register nB,
            conj (∑ c : Register nA, ∑ d : Register nB, U a c * V b d * ψ c d) *
              (∑ c' : Register nA, ∑ d' : Register nB, U a c' * V b d' * ψ c' d'))
            = ∑ a : Register nA, ∑ b : Register nB,
                ∑ c : Register nA, ∑ d : Register nB, ∑ c' : Register nA, ∑ d' : Register nB,
                  (conj (U a c) * U a c') * (conj (V b d) * V b d') *
                    (conj (ψ c d) * ψ c' d') := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d' _ => ?_
              rw [map_mul, map_mul]
              ring
        _ = ∑ a : Register nA,
              ∑ c : Register nA, ∑ d : Register nB, ∑ c' : Register nA, ∑ d' : Register nB,
                ∑ b : Register nB,
                  (conj (U a c) * U a c') * (conj (V b d) * V b d') *
                    (conj (ψ c d) * ψ c' d') := by
              refine Finset.sum_congr rfl fun a _ =>
                sum_comm4 (fun b c d c' d' =>
                  (conj (U a c) * U a c') * (conj (V b d) * V b d') *
                    (conj (ψ c d) * ψ c' d'))
        _ = ∑ c : Register nA, ∑ d : Register nB, ∑ c' : Register nA, ∑ d' : Register nB,
              ∑ a : Register nA, ∑ b : Register nB,
                (conj (U a c) * U a c') * (conj (V b d) * V b d') *
                  (conj (ψ c d) * ψ c' d') :=
              sum_comm4 (fun a c d c' d' =>
                ∑ b : Register nB,
                  (conj (U a c) * U a c') * (conj (V b d) * V b d') *
                    (conj (ψ c d) * ψ c' d'))
        _ = ∑ c : Register nA, ∑ d : Register nB, ∑ c' : Register nA, ∑ d' : Register nB,
              (∑ a : Register nA, conj (U a c) * U a c') *
                (∑ b : Register nB, conj (V b d) * V b d') *
                (conj (ψ c d) * ψ c' d') := by
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
                Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d' _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    rw [hstep]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp only [hU c, hV d, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hre :
      (∑ a : Register nA, ∑ b : Register nB, Complex.normSq (localAction U V ψ a b)) =
      (∑ c : Register nA, ∑ d : Register nB, Complex.normSq (ψ c d)) := by
    have hnorm : ∀ z : ℂ, (conj z * z).re = Complex.normSq z := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have h1 := congrArg Complex.re hC
    simp only [Complex.re_sum, hnorm] at h1
    exact h1
  rw [hre, hψ]

lemma pauliStringEntry_zero {n : ℕ} (a c : Register n) :
    pauliStringEntry (fun _ : Fin n => (0 : Fin 4)) a c = if a = c then 1 else 0 := by
  unfold pauliStringEntry pauliEntry
  by_cases hac : a = c
  · subst hac
    simp
  · rw [if_neg hac]
    have hne : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hex : ∃ k : ℕ, a.val.testBit k ≠ c.val.testBit k := by
      by_contra hall
      push Not at hall
      exact hne (Nat.eq_of_testBit_eq hall)
    rcases hex with ⟨k, hk⟩
    have hkn : k < n := by
      by_contra hge
      have h1 : a.val.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
      have h2 : c.val.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)))
      exact hk (h1.trans h2.symm)
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨k, hkn⟩ : Fin n)) ?_
    simp [hk]

lemma pow_four_nonneg (x : ℝ) : 0 ≤ x ^ 4 := by
  have h : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [h]
  exact sq_nonneg (x ^ 2)

lemma stabilizerPurity_pos_of_isUnitState {nA nB : ℕ} {ψ : State nA nB}
    (hψ : IsUnitState ψ) : 0 < stabilizerPurity ψ := by
  unfold stabilizerPurity
  refine div_pos ?_ (pow_pos (by norm_num : (0 : ℝ) < 2) (nA + nB))
  have hterm : pauliExpectation ψ (fun _ => 0) (fun _ => 0) = 1 := by
    unfold pauliExpectation
    simp only [pauliStringEntry_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hnorm : ∀ z : ℂ, (conj z * z).re = Complex.normSq z := fun z => by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    simp only [Complex.re_sum, hnorm]
    exact hψ
  have h1 : (0 : ℝ) < (pauliExpectation ψ (fun _ => 0) (fun _ => 0)) ^ 4 := by
    rw [hterm]
    norm_num
  have hle1 :
      (pauliExpectation ψ (fun _ => 0) (fun _ => 0)) ^ 4 ≤
      ∑ q : Fin nB → Fin 4, (pauliExpectation ψ (fun _ => 0) q) ^ 4 :=
    Finset.single_le_sum (f := fun q => (pauliExpectation ψ (fun _ => 0) q) ^ 4)
      (fun q _ => pow_four_nonneg _) (Finset.mem_univ (fun _ => 0))
  have hle2 :
      (∑ q : Fin nB → Fin 4, (pauliExpectation ψ (fun _ => 0) q) ^ 4) ≤
      ∑ p : Fin nA → Fin 4, ∑ q : Fin nB → Fin 4, (pauliExpectation ψ p q) ^ 4 :=
    Finset.single_le_sum (f := fun p => ∑ q : Fin nB → Fin 4, (pauliExpectation ψ p q) ^ 4)
      (fun p _ => Finset.sum_nonneg fun q _ => pow_four_nonneg _) (Finset.mem_univ (fun _ => 0))
  exact lt_of_lt_of_le h1 (le_trans hle1 hle2)

lemma stabilizerPurity_nonneg {nA nB : ℕ} (ψ : State nA nB) :
    0 ≤ stabilizerPurity ψ := by
  unfold stabilizerPurity
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_four_nonneg _)
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (nA + nB))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.main := by
  intro h1 h2 h3 nA nB r hnA hnB hr hrA hrB μ hμpos hμanti hμsum ψ hψ A B hA hB hψeq U V hU hV
  have hψUV_unit : IsUnitState (localAction U V ψ) := isUnitState_localAction hψ hU hV
  have hpos : 0 < stabilizerPurity (localAction U V ψ) :=
    stabilizerPurity_pos_of_isUnitState hψUV_unit
  rw [hψeq, localAction_comp] at hpos ⊢
  set UA : LocalMatrix nA := fun a c => ∑ m : Register nA, U a m * A m c
  set VB : LocalMatrix nB := fun b d => ∑ l : Register nB, V b l * B l d
  have hUA : IsLocalUnitary UA := isLocalUnitary_mul hU hA
  have hVB : IsLocalUnitary VB := isLocalUnitary_mul hV hB
  have hCS := h2 nA nB r hnA hnB hr hrA hrB μ hμpos UA VB hUA hVB
  have hAbound := h3 nA r hnA hr hrA μ hμpos hμanti hμsum UA hUA
  have hVBconj : IsLocalUnitary (fun i j => conj (VB i j)) := isLocalUnitary_conj hVB
  have hBbound0 := h3 nB r hnB hr hrB μ hμpos hμanti hμsum (fun i j => conj (VB i j)) hVBconj
  have hBbound :
      stabilizerPurity (localAction (fun i j => conj (VB i j)) VB
        (cbState (nA := nB) (nB := nB) μ)) ≤
      stabilizerPurity (cbState (nA := nB) (nB := nB) μ) := by
    simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply] using hBbound0
  have hcbA : stabilizerPurity (cbState (nA := nA) (nB := nA) μ) =
      stabilizerPurity (cbState (nA := nA) (nB := nB) μ) :=
    h1 nA nA nA nB r hr hrA hrA hrA hrB μ
  have hcbB : stabilizerPurity (cbState (nA := nB) (nB := nB) μ) =
      stabilizerPurity (cbState (nA := nA) (nB := nB) μ) :=
    h1 nB nB nA nB r hr hrB hrB hrA hrB μ
  rw [hcbA] at hAbound
  rw [hcbB] at hBbound
  have hsq :
      (stabilizerPurity (localAction UA VB (cbState (nA := nA) (nB := nB) μ))) ^ 2 ≤
      (stabilizerPurity (cbState (nA := nA) (nB := nB) μ)) ^ 2 := by
    calc
      (stabilizerPurity (localAction UA VB (cbState (nA := nA) (nB := nB) μ))) ^ 2
          ≤ stabilizerPurity (localAction UA (fun i j => conj (UA i j))
              (cbState (nA := nA) (nB := nA) μ)) *
            stabilizerPurity (localAction (fun i j => conj (VB i j)) VB
              (cbState (nA := nB) (nB := nB) μ)) := hCS
      _ ≤ stabilizerPurity (cbState (nA := nA) (nB := nB) μ) *
            stabilizerPurity (cbState (nA := nA) (nB := nB) μ) :=
          mul_le_mul hAbound hBbound (stabilizerPurity_nonneg _) (stabilizerPurity_nonneg _)
      _ = (stabilizerPurity (cbState (nA := nA) (nB := nB) μ)) ^ 2 := (sq _).symm
  have hpur :
      stabilizerPurity (localAction UA VB (cbState (nA := nA) (nB := nB) μ)) ≤
      stabilizerPurity (cbState (nA := nA) (nB := nB) μ) := by
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (stabilizerPurity_nonneg _), abs_of_nonneg (stabilizerPurity_nonneg _)] at habs
    exact habs
  unfold stabilizerEntropy
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog : Real.log (stabilizerPurity (localAction UA VB (cbState (nA := nA) (nB := nB) μ))) ≤
      Real.log (stabilizerPurity (cbState (nA := nA) (nB := nB) μ)) :=
    Real.log_le_log hpos hpur
  exact div_le_div_of_nonneg_right (neg_le_neg hlog) (le_of_lt hlog2)

end OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R1
