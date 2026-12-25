import OMAReductions.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R1

-- Proof of computational-basis-optimality-for-nonlocal-stabilizer-renyi-p-0006.R1.H2:
-- Cauchy-Schwarz bipartite-to-symmetric stabilizer purity bound
-- Credit: @csjune

namespace BipartitePurityCauchySchwarz

open BigOperators
open scoped ComplexConjugate
open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006

private noncomputable def matElem {n r : ℕ} (hr : r ≤ 2 ^ n) (U : LocalMatrix n)
    (p : Fin n → Fin 4) (i j : Fin r) : ℂ :=
  ∑ a : Register n, ∑ c : Register n,
    conj (U a ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) * pauliStringEntry p a c *
      U c ⟨j.val, lt_of_lt_of_le j.isLt hr⟩

private noncomputable def signP {n : ℕ} (p : Fin n → Fin 4) : ℂ :=
  ∏ t : Fin n, if (p t).val = 2 then (-1 : ℂ) else 1

private noncomputable def wCoeff {r : ℕ} (μ : Fin r → ℝ) (I : Fin 4 → Fin r × Fin r) : ℝ :=
  ∏ k : Fin 4, μ (I k).1 * μ (I k).2

private noncomputable def rTensor {n r : ℕ} (hr : r ≤ 2 ^ n) (U : LocalMatrix n)
    (I : Fin 4 → Fin r × Fin r) : ℂ :=
  (∑ p : Fin n → Fin 4, ∏ k : Fin 4, matElem hr U p (I k).1 (I k).2) / ((2 : ℝ) ^ n : ℂ)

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

private lemma localAction_cbState_eq {nA nB r : ℕ} (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB)
    (μ : Fin r → ℝ) (U : LocalMatrix nA) (V : LocalMatrix nB)
    (a : Register nA) (b : Register nB) :
    localAction U V (cbState (nA := nA) (nB := nB) μ) a b =
      ∑ i : Fin r,
        (μ i : ℂ) * U a ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩ *
          V b ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩ := by
  unfold localAction
  have hrew :
      (∑ c : Register nA, ∑ d : Register nB,
        U a c * V b d * cbState (nA := nA) (nB := nB) μ c d) =
      ∑ c : Register nA, ∑ d : Register nB,
        cbState (nA := nA) (nB := nB) μ c d * (U a c * V b d) := by
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
  rw [hrew, sum_cbState_collapse hrA hrB μ]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma conj_pauliEntry_herm (x : Fin 4) (b c : Bool) :
    conj (pauliEntry x b c) = pauliEntry x c b := by
  fin_cases x <;> cases b <;> cases c <;> simp [pauliEntry]

private lemma conj_pauliEntry_sign (x : Fin 4) (b c : Bool) :
    conj (pauliEntry x b c) = (if x.val = 2 then (-1 : ℂ) else 1) * pauliEntry x b c := by
  fin_cases x <;> cases b <;> cases c <;> simp [pauliEntry]

private lemma conj_pauliStringEntry_herm {n : ℕ} (p : Fin n → Fin 4) (a c : Register n) :
    conj (pauliStringEntry p a c) = pauliStringEntry p c a := by
  unfold pauliStringEntry
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => conj_pauliEntry_herm (p t) _ _

private lemma conj_pauliStringEntry_sign {n : ℕ} (p : Fin n → Fin 4) (a c : Register n) :
    conj (pauliStringEntry p a c) = signP p * pauliStringEntry p a c := by
  unfold pauliStringEntry signP
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => conj_pauliEntry_sign (p t) _ _

private lemma signP_sq {n : ℕ} (p : Fin n → Fin 4) : (signP p) ^ 2 = 1 := by
  unfold signP
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun t _ => ?_
  split_ifs <;> norm_num

private lemma conj_matElem_swap {n r : ℕ} (hr : r ≤ 2 ^ n) (U : LocalMatrix n)
    (p : Fin n → Fin 4) (i j : Fin r) :
    conj (matElem hr U p i j) = matElem hr U p j i := by
  unfold matElem
  rw [map_sum]
  simp_rw [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    conj_pauliStringEntry_herm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

private lemma matElem_conj {n r : ℕ} (hr : r ≤ 2 ^ n) (U : LocalMatrix n)
    (p : Fin n → Fin 4) (i j : Fin r) :
    matElem hr (fun a b => conj (U a b)) p i j = signP p * conj (matElem hr U p i j) := by
  unfold matElem
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, conj_pauliStringEntry_sign]
  have hsq : signP p * signP p = 1 := by
    have := signP_sq p
    rwa [sq] at this
  calc
    U a ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ * pauliStringEntry p a c *
        conj (U c ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)
        = (signP p * signP p) * (U a ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ * pauliStringEntry p a c *
            conj (U c ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)) := by rw [hsq, one_mul]
    _ = signP p * (U a ⟨i.val, lt_of_lt_of_le i.isLt hr⟩ *
          (signP p * pauliStringEntry p a c) *
          conj (U c ⟨j.val, lt_of_lt_of_le j.isLt hr⟩)) := by ring

private lemma rTensor_conj {n r : ℕ} (hr : r ≤ 2 ^ n) (U : LocalMatrix n)
    (I : Fin 4 → Fin r × Fin r) :
    rTensor hr (fun a b => conj (U a b)) I = conj (rTensor hr U I) := by
  unfold rTensor
  rw [map_div₀, map_sum, map_pow, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [matElem_conj]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : (signP p) ^ 4 = 1 := by
    have hsq := signP_sq p
    calc
      (signP p) ^ 4 = ((signP p) ^ 2) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hsq]
      _ = 1 := one_pow 2
  rw [h4, one_mul, map_prod]

private lemma pauliExpectation_localAction_cbState_complex {nA nB r : ℕ}
    (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB) (μ : Fin r → ℝ)
    (U : LocalMatrix nA) (V : LocalMatrix nB) (p : Fin nA → Fin 4) (q : Fin nB → Fin 4) :
    ((pauliExpectation (localAction U V (cbState (nA := nA) (nB := nB) μ)) p q : ℝ) : ℂ) =
      ∑ i : Fin r, ∑ j : Fin r,
        (μ i : ℂ) * (μ j : ℂ) * matElem hrA U p i j * matElem hrB V q i j := by
  set S : ℂ := ∑ i : Fin r, ∑ j : Fin r,
    (μ i : ℂ) * (μ j : ℂ) * matElem hrA U p i j * matElem hrB V q i j
  have hsum :
      (∑ a : Register nA, ∑ b : Register nB, ∑ c : Register nA, ∑ d : Register nB,
        conj (localAction U V (cbState (nA := nA) (nB := nB) μ) a b) *
          pauliStringEntry p a c * pauliStringEntry q b d *
          localAction U V (cbState (nA := nA) (nB := nB) μ) c d) = S := by
    have hexpand :
        (∑ a : Register nA, ∑ b : Register nB, ∑ c : Register nA, ∑ d : Register nB,
          conj (localAction U V (cbState (nA := nA) (nB := nB) μ) a b) *
            pauliStringEntry p a c * pauliStringEntry q b d *
            localAction U V (cbState (nA := nA) (nB := nB) μ) c d) =
        ∑ a : Register nA, ∑ b : Register nB, ∑ c : Register nA, ∑ d : Register nB,
          ∑ i : Fin r, ∑ j : Fin r,
            ((μ i : ℂ) * (μ j : ℂ)) *
              (conj (U a ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩) * pauliStringEntry p a c *
                U c ⟨j.val, lt_of_lt_of_le j.isLt hrA⟩) *
              (conj (V b ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩) * pauliStringEntry q b d *
                V d ⟨j.val, lt_of_lt_of_le j.isLt hrB⟩) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [localAction_cbState_eq hrA hrB μ U V a b, localAction_cbState_eq hrA hrB μ U V c d,
        map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.conj_ofReal]
      ring
    rw [hexpand]
    -- Reorder sums: move i, j to the outside and split (a,c) and (b,d)
    have hmove :
        (∑ a : Register nA, ∑ b : Register nB, ∑ c : Register nA, ∑ d : Register nB,
          ∑ i : Fin r, ∑ j : Fin r,
            ((μ i : ℂ) * (μ j : ℂ)) *
              (conj (U a ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩) * pauliStringEntry p a c *
                U c ⟨j.val, lt_of_lt_of_le j.isLt hrA⟩) *
              (conj (V b ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩) * pauliStringEntry q b d *
                V d ⟨j.val, lt_of_lt_of_le j.isLt hrB⟩)) =
        ∑ i : Fin r, ∑ j : Fin r,
          ∑ a : Register nA, ∑ c : Register nA, ∑ b : Register nB, ∑ d : Register nB,
            ((μ i : ℂ) * (μ j : ℂ)) *
              (conj (U a ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩) * pauliStringEntry p a c *
                U c ⟨j.val, lt_of_lt_of_le j.isLt hrA⟩) *
              (conj (V b ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩) * pauliStringEntry q b d *
                V d ⟨j.val, lt_of_lt_of_le j.isLt hrB⟩) := by
      -- Move ∑ i past d, c, b, a; then ∑ j past d, c, b, a; then swap b and c
      calc
        _ = ∑ a : Register nA, ∑ b : Register nB, ∑ c : Register nA,
              ∑ i : Fin r, ∑ d : Register nB, ∑ j : Fin r,
                ((μ i : ℂ) * (μ j : ℂ)) *
                  (conj (U a ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩) * pauliStringEntry p a c *
                    U c ⟨j.val, lt_of_lt_of_le j.isLt hrA⟩) *
                  (conj (V b ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩) * pauliStringEntry q b d *
                    V d ⟨j.val, lt_of_lt_of_le j.isLt hrB⟩) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ a : Register nA, ∑ b : Register nB, ∑ i : Fin r,
              ∑ c : Register nA, ∑ d : Register nB, ∑ j : Fin r, _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ a : Register nA, ∑ i : Fin r, ∑ b : Register nB,
              ∑ c : Register nA, ∑ d : Register nB, ∑ j : Fin r, _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin r, ∑ a : Register nA, ∑ b : Register nB,
              ∑ c : Register nA, ∑ d : Register nB, ∑ j : Fin r, _ := Finset.sum_comm
        _ = ∑ i : Fin r, ∑ a : Register nA, ∑ b : Register nB,
              ∑ c : Register nA, ∑ j : Fin r, ∑ d : Register nB, _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
        _ = ∑ i : Fin r, ∑ a : Register nA, ∑ b : Register nB,
              ∑ j : Fin r, ∑ c : Register nA, ∑ d : Register nB, _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ i : Fin r, ∑ a : Register nA, ∑ j : Fin r,
              ∑ b : Register nB, ∑ c : Register nA, ∑ d : Register nB, _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin r, ∑ j : Fin r, ∑ a : Register nA,
              ∑ b : Register nB, ∑ c : Register nA, ∑ d : Register nB, _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin r, ∑ j : Fin r, ∑ a : Register nA,
              ∑ c : Register nA, ∑ b : Register nB, ∑ d : Register nB, _ := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hmove]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    calc
      (∑ a : Register nA, ∑ c : Register nA, ∑ b : Register nB, ∑ d : Register nB,
          ((μ i : ℂ) * (μ j : ℂ)) *
            (conj (U a ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩) * pauliStringEntry p a c *
              U c ⟨j.val, lt_of_lt_of_le j.isLt hrA⟩) *
            (conj (V b ⟨i.val, lt_of_lt_of_le i.isLt hrB⟩) * pauliStringEntry q b d *
              V d ⟨j.val, lt_of_lt_of_le j.isLt hrB⟩))
          = ∑ a : Register nA, ∑ c : Register nA,
              (((μ i : ℂ) * (μ j : ℂ)) *
                (conj (U a ⟨i.val, lt_of_lt_of_le i.isLt hrA⟩) * pauliStringEntry p a c *
                  U c ⟨j.val, lt_of_lt_of_le j.isLt hrA⟩)) *
                matElem hrB V q i j := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
            unfold matElem
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ = ((μ i : ℂ) * (μ j : ℂ)) * matElem hrA U p i j * matElem hrB V q i j := by
            simp_rw [← Finset.sum_mul]
            congr 1
            unfold matElem
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hreal : conj S = S := by
    dsimp only [S]
    rw [map_sum]
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, conj_matElem_swap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  unfold pauliExpectation
  rw [hsum]
  exact Complex.conj_eq_iff_re.mp hreal

private lemma sum_pow_four {α : Type*} [Fintype α] (g : α → ℂ) :
    (∑ x : α, g x) ^ 4 = ∑ I : Fin 4 → α, ∏ k : Fin 4, g (I k) := by
  have h1 : (∑ x : α, g x) ^ 4 = ∏ _ : Fin 4, ∑ x : α, g x := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [h1]
  exact Fintype.prod_sum (fun (_ : Fin 4) (x : α) => g x)

private lemma stabilizerPurity_localAction_cbState_complex {nA nB r : ℕ}
    (hrA : r ≤ 2 ^ nA) (hrB : r ≤ 2 ^ nB) (μ : Fin r → ℝ)
    (U : LocalMatrix nA) (V : LocalMatrix nB) :
    ((stabilizerPurity (localAction U V (cbState (nA := nA) (nB := nB) μ)) : ℝ) : ℂ) =
      ∑ I : Fin 4 → Fin r × Fin r,
        (wCoeff μ I : ℂ) * rTensor hrA U I * rTensor hrB V I := by
  unfold stabilizerPurity
  push_cast
  have hterm :
      ∀ (p : Fin nA → Fin 4) (q : Fin nB → Fin 4),
        ((pauliExpectation (localAction U V (cbState (nA := nA) (nB := nB) μ)) p q : ℝ) : ℂ) ^ 4 =
        ∑ I : Fin 4 → Fin r × Fin r,
          (wCoeff μ I : ℂ) *
            (∏ k : Fin 4, matElem hrA U p (I k).1 (I k).2) *
            (∏ k : Fin 4, matElem hrB V q (I k).1 (I k).2) := by
    intro p q
    rw [pauliExpectation_localAction_cbState_complex hrA hrB μ U V p q]
    rw [← Fintype.sum_prod_type', sum_pow_four]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold wCoeff
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hswap :
      (∑ p : Fin nA → Fin 4, ∑ q : Fin nB → Fin 4, ∑ I : Fin 4 → Fin r × Fin r,
        (wCoeff μ I : ℂ) *
          (∏ k : Fin 4, matElem hrA U p (I k).1 (I k).2) *
          (∏ k : Fin 4, matElem hrB V q (I k).1 (I k).2)) / ((2 : ℂ) ^ (nA + nB)) =
      ∑ I : Fin 4 → Fin r × Fin r,
        (wCoeff μ I : ℂ) *
          ((∑ p : Fin nA → Fin 4, ∏ k : Fin 4, matElem hrA U p (I k).1 (I k).2) / (2 : ℂ) ^ nA) *
          ((∑ q : Fin nB → Fin 4, ∏ k : Fin 4, matElem hrB V q (I k).1 (I k).2) / (2 : ℂ) ^ nB) := by
    have hnum :
        (∑ p : Fin nA → Fin 4, ∑ q : Fin nB → Fin 4, ∑ I : Fin 4 → Fin r × Fin r,
          (wCoeff μ I : ℂ) *
            (∏ k : Fin 4, matElem hrA U p (I k).1 (I k).2) *
            (∏ k : Fin 4, matElem hrB V q (I k).1 (I k).2)) =
        ∑ I : Fin 4 → Fin r × Fin r,
          (wCoeff μ I : ℂ) *
            (∑ p : Fin nA → Fin 4, ∏ k : Fin 4, matElem hrA U p (I k).1 (I k).2) *
            (∑ q : Fin nB → Fin 4, ∏ k : Fin 4, matElem hrB V q (I k).1 (I k).2) := by
      calc
        _ = ∑ p : Fin nA → Fin 4, ∑ I : Fin 4 → Fin r × Fin r, ∑ q : Fin nB → Fin 4,
              (wCoeff μ I : ℂ) *
                (∏ k : Fin 4, matElem hrA U p (I k).1 (I k).2) *
                (∏ k : Fin 4, matElem hrB V q (I k).1 (I k).2) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ I : Fin 4 → Fin r × Fin r, ∑ p : Fin nA → Fin 4, ∑ q : Fin nB → Fin 4, _ :=
              Finset.sum_comm
        _ = ∑ I : Fin 4 → Fin r × Fin r,
              (wCoeff μ I : ℂ) *
                (∑ p : Fin nA → Fin 4, ∏ k : Fin 4, matElem hrA U p (I k).1 (I k).2) *
                (∑ q : Fin nB → Fin 4, ∏ k : Fin 4, matElem hrB V q (I k).1 (I k).2) := by
              refine Finset.sum_congr rfl fun I _ => ?_
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hnum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hswap]
  refine Finset.sum_congr rfl fun I _ => ?_
  unfold rTensor
  push_cast
  rfl

private lemma weighted_complex_cauchy_schwarz {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ I, 0 ≤ w I) (x y : ι → ℂ) :
    Complex.normSq (∑ I : ι, (w I : ℂ) * x I * y I) ≤
      (∑ I : ι, w I * Complex.normSq (x I)) * (∑ I : ι, w I * Complex.normSq (y I)) := by
  have hnonneg :
      (0 : ℝ) ≤ ∑ I : ι, ∑ J : ι, w I * w J * Complex.normSq (x I * conj (y J) - x J * conj (y I)) :=
    Finset.sum_nonneg fun I _ => Finset.sum_nonneg fun J _ =>
      mul_nonneg (mul_nonneg (hw I) (hw J)) (Complex.normSq_nonneg _)
  have hexpand :
      (∑ I : ι, ∑ J : ι, w I * w J * Complex.normSq (x I * conj (y J) - x J * conj (y I))) =
      2 * ((∑ I : ι, w I * Complex.normSq (x I)) * (∑ J : ι, w J * Complex.normSq (y J)) -
        Complex.normSq (∑ I : ι, (w I : ℂ) * x I * y I)) := by
    have hpt :
        ∀ I J : ι,
          w I * w J * Complex.normSq (x I * conj (y J) - x J * conj (y I)) =
          (w I * Complex.normSq (x I)) * (w J * Complex.normSq (y J)) +
          (w J * Complex.normSq (x J)) * (w I * Complex.normSq (y I)) -
          2 * (((w I : ℂ) * x I * y I) * conj ((w J : ℂ) * x J * y J)).re := by
      intro I J
      have hsub :
          Complex.normSq (x I * conj (y J) - x J * conj (y I)) =
          Complex.normSq (x I) * Complex.normSq (y J) +
          Complex.normSq (x J) * Complex.normSq (y I) -
          2 * ((x I * y I) * conj (x J * y J)).re := by
        rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_mul,
          Complex.normSq_conj, Complex.normSq_conj]
        have hcross :
            x I * conj (y J) * conj (x J * conj (y I)) = (x I * y I) * conj (x J * y J) := by
          simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
          ring
        rw [hcross]
      rw [hsub]
      have hre :
          (((w I : ℂ) * x I * y I) * conj ((w J : ℂ) * x J * y J)).re =
          w I * w J * ((x I * y I) * conj (x J * y J)).re := by
        have heq :
            ((w I : ℂ) * x I * y I) * conj ((w J : ℂ) * x J * y J) =
            ((w I * w J : ℝ) : ℂ) * ((x I * y I) * conj (x J * y J)) := by
          simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
          ring
        rw [heq, Complex.re_ofReal_mul]
      rw [hre]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA :
        (∑ I : ι, ∑ J : ι, (w I * Complex.normSq (x I)) * (w J * Complex.normSq (y J))) =
        (∑ I : ι, w I * Complex.normSq (x I)) * (∑ J : ι, w J * Complex.normSq (y J)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => (Finset.mul_sum _ _ _).symm
    have hB :
        (∑ I : ι, ∑ J : ι, (w J * Complex.normSq (x J)) * (w I * Complex.normSq (y I))) =
        (∑ I : ι, w I * Complex.normSq (x I)) * (∑ J : ι, w J * Complex.normSq (y J)) := by
      rw [Finset.sum_comm]
      exact hA
    have hC :
        (∑ I : ι, ∑ J : ι, 2 * (((w I : ℂ) * x I * y I) * conj ((w J : ℂ) * x J * y J)).re) =
        2 * Complex.normSq (∑ I : ι, (w I : ℂ) * x I * y I) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have hnorm :
          Complex.normSq (∑ I : ι, (w I : ℂ) * x I * y I) =
          ((∑ I : ι, (w I : ℂ) * x I * y I) * conj (∑ J : ι, (w J : ℂ) * x J * y J)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re]
      rw [hnorm, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    rw [hA, hB, hC]
    ring
  linarith

end BipartitePurityCauchySchwarz

theorem OMA.solution :
    OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R1.H2 := by
  intro nA nB r _ _ _ hrA hrB μ hμpos U V _ _
  open BipartitePurityCauchySchwarz in
  have hw : ∀ I : Fin 4 → Fin r × Fin r, 0 ≤ wCoeff μ I := fun I =>
    Finset.prod_nonneg fun k _ => mul_nonneg (le_of_lt (hμpos _)) (le_of_lt (hμpos _))
  have hcs := BipartitePurityCauchySchwarz.weighted_complex_cauchy_schwarz
    (BipartitePurityCauchySchwarz.wCoeff μ) hw
    (BipartitePurityCauchySchwarz.rTensor hrA U)
    (BipartitePurityCauchySchwarz.rTensor hrB V)
  have hUV :
      Complex.normSq (∑ I : Fin 4 → Fin r × Fin r,
        (BipartitePurityCauchySchwarz.wCoeff μ I : ℂ) *
          BipartitePurityCauchySchwarz.rTensor hrA U I *
          BipartitePurityCauchySchwarz.rTensor hrB V I) =
      (OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.stabilizerPurity
        (OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.localAction U V
          (OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.cbState
            (nA := nA) (nB := nB) μ))) ^ 2 := by
    rw [← BipartitePurityCauchySchwarz.stabilizerPurity_localAction_cbState_complex hrA hrB μ U V,
      Complex.normSq_ofReal, sq]
  have hUU :
      (∑ I : Fin 4 → Fin r × Fin r,
        BipartitePurityCauchySchwarz.wCoeff μ I *
          Complex.normSq (BipartitePurityCauchySchwarz.rTensor hrA U I)) =
      OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.stabilizerPurity
        (OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.localAction U
          (fun i j => starRingEnd ℂ (U i j))
          (OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.cbState
            (nA := nA) (nB := nA) μ)) := by
    have hC := BipartitePurityCauchySchwarz.stabilizerPurity_localAction_cbState_complex hrA hrA μ
      U (fun i j => starRingEnd ℂ (U i j))
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [BipartitePurityCauchySchwarz.rTensor_conj, mul_assoc, Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hVV :
      (∑ I : Fin 4 → Fin r × Fin r,
        BipartitePurityCauchySchwarz.wCoeff μ I *
          Complex.normSq (BipartitePurityCauchySchwarz.rTensor hrB V I)) =
      OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.stabilizerPurity
        (OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.localAction
          (fun i j => starRingEnd ℂ (V i j)) V
          (OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.cbState
            (nA := nB) (nB := nB) μ)) := by
    have hC := BipartitePurityCauchySchwarz.stabilizerPurity_localAction_cbState_complex hrB hrB μ
      (fun i j => starRingEnd ℂ (V i j)) V
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re] at hre
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [BipartitePurityCauchySchwarz.rTensor_conj, mul_assoc, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hUV, hUU, hVV] at hcs
  exact hcs
