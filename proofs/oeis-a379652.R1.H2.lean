import OMAReductions.R_oeis_a379652_R1

-- Step oeis-a379652.R1.H2: hypothesis H2 of reduction oeis-a379652.R1
-- Credit: @csjune

namespace OeisA379652H2

open Finset Filter BigOperators
open scoped Topology

private noncomputable def elemSymm (P : Finset ℕ) (α : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ A ∈ P.powersetCard j, ∏ r ∈ A, α r

private noncomputable def badSet (r h : ℕ) (T : Finset ℕ) : Finset (ZMod r) :=
  T.image fun t : ℕ => -((2 ^ h : ZMod r)⁻¹ * (t : ZMod r))

private def hitPrime (h : ℕ) (T : Finset ℕ) (r q : ℕ) : Prop :=
  ∃ t ∈ T, r ∣ 2 ^ h * q + t

/-! ### Part 1: Elementary Bonferroni and symmetric-polynomial bounds -/

private lemma bonferroni_sum_eq (n : ℕ) (hn : 1 ≤ n) (K : ℕ) :
    ∑ j ∈ range (K + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) =
      (-1 : ℝ) ^ K * ((n - 1).choose K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    have hpas : (n.choose (K + 1) : ℝ) = ((n - 1).choose K : ℝ) + ((n - 1).choose (K + 1) : ℝ) := by
      have h1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [h1, Nat.choose_succ_succ]
      push_cast
      ring
    rw [hpas]
    ring

private lemma bonferroni_lower (n m : ℕ) :
    (if n = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [if_pos rfl]
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj
      cases j with
      | zero => contradiction
      | succ k => simp
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  · rw [if_neg hn, bonferroni_sum_eq n (Nat.one_le_iff_ne_zero.mpr hn) (2 * m)]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, one_mul]
    positivity

private lemma bonferroni_upper (n m : ℕ) :
    ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * (n.choose j : ℝ) ≤
      (if n = 0 then (1 : ℝ) else 0) + (n.choose (2 * m + 1) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [if_pos rfl]
    have h0 : ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ) = 1 := by
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj
        cases j with
        | zero => contradiction
        | succ k => simp
      · intro h
        exact absurd (mem_range.mpr (by omega)) h
    rw [h0]
    simp
  · rw [if_neg hn, zero_add, bonferroni_sum_eq n (Nat.one_le_iff_ne_zero.mpr hn) (2 * m)]
    have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, one_mul]
    exact_mod_cast (show (n - 1).choose (2 * m) ≤ n.choose (2 * m + 1) by
      by_cases hlt : n - 1 < 2 * m
      · rw [Nat.choose_eq_zero_of_lt hlt]
        exact Nat.zero_le _
      · have hle : 2 * m + 1 ≤ n := by omega
        have hmul : n * (n - 1).choose (2 * m) = (2 * m + 1) * n.choose (2 * m + 1) := by
          have h1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [h1]
          conv_rhs => rw [h1]
          simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq (n - 1) (2 * m)
        have h2 : (2 * m + 1) * (n - 1).choose (2 * m) ≤ (2 * m + 1) * n.choose (2 * m + 1) := by
          rw [← hmul]
          exact Nat.mul_le_mul_right _ hle
        exact Nat.le_of_mul_le_mul_left h2 (by omega))

private lemma elemSymm_eq_sum_bernoulli (P : Finset ℕ) (α : ℕ → ℝ) (j : ℕ) :
    elemSymm P α j =
      ∑ B ∈ P.powerset,
        ((∏ r ∈ B, α r) * (∏ r ∈ P \ B, (1 - α r))) * (B.card.choose j : ℝ) := by
  have hterm : ∀ A ∈ P.powersetCard j,
      (∏ r ∈ A, α r) =
        ∑ B ∈ P.powerset.filter (fun B => A ⊆ B),
          (∏ r ∈ B, α r) * (∏ r ∈ P \ B, (1 - α r)) := by
    intro A hA
    have hAP : A ⊆ P := (mem_powersetCard.mp hA).1
    have h1 : (∏ r ∈ P \ A, ((1 - α r) + α r)) = 1 := by
      apply prod_eq_one
      intro r _
      ring
    calc
      ∏ r ∈ A, α r = (∏ r ∈ A, α r) * (∏ r ∈ P \ A, (α r + (1 - α r))) := by
        have h1' : (∏ r ∈ P \ A, (α r + (1 - α r))) = 1 := by
          apply prod_eq_one
          intro r _
          ring
        rw [h1', mul_one]
      _ = (∏ r ∈ A, α r) * ∑ C ∈ (P \ A).powerset,
            (∏ r ∈ C, α r) * (∏ r ∈ (P \ A) \ C, (1 - α r)) := by
        rw [prod_add]
      _ = ∑ C ∈ (P \ A).powerset,
            (∏ r ∈ A ∪ C, α r) * (∏ r ∈ P \ (A ∪ C), (1 - α r)) := by
        rw [mul_sum]
        refine sum_congr rfl fun C hC => ?_
        have hCsub : C ⊆ P \ A := mem_powerset.mp hC
        have hdisj : Disjoint A C := disjoint_of_subset_right hCsub disjoint_sdiff_self_right
        rw [← mul_assoc, ← prod_union hdisj]
        have hsdiff : (P \ A) \ C = P \ (A ∪ C) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
        rw [hsdiff]
      _ = ∑ B ∈ P.powerset.filter (fun B => A ⊆ B),
            (∏ r ∈ B, α r) * (∏ r ∈ P \ B, (1 - α r)) := by
        refine sum_nbij (fun C => A ∪ C) ?_ ?_ ?_ ?_
        · intro C hC
          have hCsub : C ⊆ P \ A := mem_powerset.mp hC
          rw [mem_filter, mem_powerset]
          exact ⟨union_subset hAP (hCsub.trans sdiff_subset), subset_union_left⟩
        · intro C₁ hC₁ C₂ hC₂ heq
          dsimp only at heq
          have h1 : Disjoint A C₁ :=
            disjoint_of_subset_right (mem_powerset.mp hC₁) disjoint_sdiff_self_right
          have h2 : Disjoint A C₂ :=
            disjoint_of_subset_right (mem_powerset.mp hC₂) disjoint_sdiff_self_right
          ext x
          constructor <;> intro hx
          · have hxU : x ∈ A ∪ C₂ := heq ▸ mem_union_right A hx
            rcases mem_union.mp hxU with hxA | hxC2
            · exact absurd hx (Finset.disjoint_left.mp h1 hxA)
            · exact hxC2
          · have hxU : x ∈ A ∪ C₁ := heq.symm ▸ mem_union_right A hx
            rcases mem_union.mp hxU with hxA | hxC1
            · exact absurd hx (Finset.disjoint_left.mp h2 hxA)
            · exact hxC1
        · intro B hB
          rw [mem_coe, mem_filter, mem_powerset] at hB
          refine ⟨B \ A, ?_, ?_⟩
          · rw [mem_coe, mem_powerset]
            exact sdiff_subset_sdiff hB.1 (Subset.refl A)
          · exact union_sdiff_of_subset hB.2
        · intro C _
          rfl
  unfold elemSymm
  rw [sum_congr rfl hterm]
  let w : Finset ℕ → ℝ := fun B => (∏ r ∈ B, α r) * (∏ r ∈ P \ B, (1 - α r))
  change ∑ A ∈ P.powersetCard j, ∑ B ∈ P.powerset.filter (fun B => A ⊆ B), w B =
    ∑ B ∈ P.powerset, w B * (B.card.choose j : ℝ)
  trans ∑ A ∈ P.powersetCard j, ∑ B ∈ P.powerset, if A ⊆ B then w B else 0
  · refine sum_congr rfl fun A _ => ?_
    rw [sum_filter]
  · rw [sum_comm]
    refine sum_congr rfl fun B hB => ?_
    have hBP : B ⊆ P := mem_powerset.mp hB
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hfilt : (P.powersetCard j).filter (fun A => A ⊆ B) = B.powersetCard j := by
      ext A
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hBP, h.2⟩, h.1⟩⟩
    rw [hfilt, card_powersetCard]

private lemma bonferroni_elemSymm (P : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ r ∈ P, 0 ≤ α r ∧ α r ≤ 1)
    (m : ℕ) :
    ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * elemSymm P α j ≤
      (∏ r ∈ P, (1 - α r)) + elemSymm P α (2 * m + 1) := by
  let w : Finset ℕ → ℝ := fun B => (∏ r ∈ B, α r) * (∏ r ∈ P \ B, (1 - α r))
  have hw_nonneg : ∀ B ∈ P.powerset, 0 ≤ w B := by
    intro B hB
    have hBP : B ⊆ P := mem_powerset.mp hB
    refine mul_nonneg (prod_nonneg fun r hr => (hα r (hBP hr)).1)
      (prod_nonneg fun r hr => sub_nonneg.mpr (hα r (sdiff_subset hr)).2)
  have hlhs : ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * elemSymm P α j =
      ∑ B ∈ P.powerset, w B * ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * (B.card.choose j : ℝ) := by
    calc
      ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * elemSymm P α j
          = ∑ j ∈ range (2 * m + 1), ∑ B ∈ P.powerset,
              (-1 : ℝ) ^ j * (w B * (B.card.choose j : ℝ)) := by
            refine sum_congr rfl fun j _ => ?_
            rw [elemSymm_eq_sum_bernoulli, mul_sum]
      _ = ∑ B ∈ P.powerset, ∑ j ∈ range (2 * m + 1),
            w B * ((-1 : ℝ) ^ j * (B.card.choose j : ℝ)) := by
            rw [sum_comm]
            refine sum_congr rfl fun B _ => sum_congr rfl fun j _ => by ring
      _ = ∑ B ∈ P.powerset, w B * ∑ j ∈ range (2 * m + 1),
            (-1 : ℝ) ^ j * (B.card.choose j : ℝ) := by
            refine sum_congr rfl fun B _ => by rw [mul_sum]
  have hrhs : (∏ r ∈ P, (1 - α r)) + elemSymm P α (2 * m + 1) =
      ∑ B ∈ P.powerset, w B * ((if B.card = 0 then (1 : ℝ) else 0) +
        (B.card.choose (2 * m + 1) : ℝ)) := by
    have h1 : (∏ r ∈ P, (1 - α r)) =
        ∑ B ∈ P.powerset, w B * (if B.card = 0 then (1 : ℝ) else 0) := by
      rw [sum_eq_single ∅]
      · simp [w]
      · intro B _ hBne
        have hcard : B.card ≠ 0 := card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hBne)
        simp [hcard]
      · intro h
        exact absurd (mem_powerset.mpr (empty_subset P)) h
    rw [h1, elemSymm_eq_sum_bernoulli, ← sum_add_distrib]
    refine sum_congr rfl fun B _ => by ring
  rw [hlhs, hrhs]
  refine sum_le_sum fun B hB => ?_
  exact mul_le_mul_of_nonneg_left (bonferroni_upper B.card m) (hw_nonneg B hB)

private lemma succ_mul_elemSymm_le (P : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ r ∈ P, 0 ≤ α r) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * elemSymm P α (j + 1) ≤ (∑ r ∈ P, α r) * elemSymm P α j := by
  have h1 : ((j + 1 : ℕ) : ℝ) * elemSymm P α (j + 1) =
      ∑ B ∈ P.powersetCard (j + 1), ∑ r ∈ B, α r * ∏ x ∈ B.erase r, α x := by
    unfold elemSymm
    rw [mul_sum]
    refine sum_congr rfl fun B hB => ?_
    have hcard : B.card = j + 1 := (mem_powersetCard.mp hB).2
    have hterm : ∀ r ∈ B, α r * ∏ x ∈ B.erase r, α x = ∏ x ∈ B, α x :=
      fun r hr => mul_prod_erase B α hr
    rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]
  have h2 : ∑ B ∈ P.powersetCard (j + 1), ∑ r ∈ B, α r * ∏ x ∈ B.erase r, α x =
      ∑ A ∈ P.powersetCard j, ∑ r ∈ P \ A, α r * ∏ x ∈ A, α x := by
    rw [sum_sigma', sum_sigma']
    refine sum_nbij (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_sigma] at hp ⊢
      rcases mem_powersetCard.mp hp.1 with ⟨hBP, hcard⟩
      refine ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hBP, ?_⟩, ?_⟩
      · rw [card_erase_of_mem hp.2, hcard]
        omega
      · exact mem_sdiff.mpr ⟨hBP hp.2, notMem_erase _ _⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [mem_coe, mem_sigma] at hp₁ hp₂
      have h2eq : p₁.2 = p₂.2 := congrArg Sigma.snd heq
      have h1eq : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.fst heq
      have h1' : p₁.1 = p₂.1 := by
        rw [← insert_erase hp₁.2, ← insert_erase hp₂.2, h1eq, h2eq]
      exact Sigma.ext h1' (heq_of_eq h2eq)
    · intro q hq
      rw [mem_coe, mem_sigma] at hq
      rcases mem_powersetCard.mp hq.1 with ⟨hAP, hcard⟩
      rcases mem_sdiff.mp hq.2 with ⟨hqP, hqA⟩
      refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
      · rw [mem_coe, mem_sigma]
        refine ⟨mem_powersetCard.mpr ⟨insert_subset hqP hAP, ?_⟩, mem_insert_self _ _⟩
        rw [card_insert_of_notMem hqA, hcard]
      · exact Sigma.ext (erase_insert hqA) HEq.rfl
    · intro p _
      rfl
  rw [h1, h2]
  calc
    ∑ A ∈ P.powersetCard j, ∑ r ∈ P \ A, α r * ∏ x ∈ A, α x
        ≤ ∑ A ∈ P.powersetCard j, ∑ r ∈ P, α r * ∏ x ∈ A, α x := by
          refine sum_le_sum fun A hA => ?_
          have hAP : A ⊆ P := (mem_powersetCard.mp hA).1
          refine sum_le_sum_of_subset_of_nonneg sdiff_subset fun r hr _ => ?_
          exact mul_nonneg (hα r hr) (prod_nonneg fun x hx => hα x (hAP hx))
    _ = (∑ r ∈ P, α r) * elemSymm P α j := by
          unfold elemSymm
          rw [mul_sum]
          refine sum_congr rfl fun A _ => ?_
          rw [sum_mul]

private lemma factorial_mul_elemSymm_le (P : Finset ℕ) (α : ℕ → ℝ) (hα : ∀ r ∈ P, 0 ≤ α r)
    (j : ℕ) :
    (j.factorial : ℝ) * elemSymm P α j ≤ (∑ r ∈ P, α r) ^ j := by
  induction j with
  | zero =>
    simp [elemSymm]
  | succ j ih =>
    have hS : 0 ≤ ∑ r ∈ P, α r := sum_nonneg fun r hr => hα r hr
    calc
      ((j + 1).factorial : ℝ) * elemSymm P α (j + 1)
          = (j.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) * elemSymm P α (j + 1)) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
      _ ≤ (j.factorial : ℝ) * ((∑ r ∈ P, α r) * elemSymm P α j) := by
            exact mul_le_mul_of_nonneg_left (succ_mul_elemSymm_le P α hα j) (by positivity)
      _ = (∑ r ∈ P, α r) * ((j.factorial : ℝ) * elemSymm P α j) := by ring
      _ ≤ (∑ r ∈ P, α r) * (∑ r ∈ P, α r) ^ j :=
            mul_le_mul_of_nonneg_left ih hS
      _ = (∑ r ∈ P, α r) ^ (j + 1) := by rw [pow_succ']

private lemma pow_div_three_le_factorial (K : ℕ) :
    ((K : ℝ) / 3) ^ K ≤ (K.factorial : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases eq_or_ne K 0 with rfl | hK
    · norm_num
    · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
      have hratio : (((K + 1 : ℕ) : ℝ) / (K : ℝ)) ^ K ≤ 3 := by
        have h1 : ((K + 1 : ℕ) : ℝ) / (K : ℝ) = 1 + (K : ℝ)⁻¹ := by
          push_cast
          field_simp
        rw [h1]
        have h2 : 1 + (K : ℝ)⁻¹ ≤ Real.exp ((K : ℝ)⁻¹) := by
          linarith [Real.add_one_le_exp ((K : ℝ)⁻¹)]
        calc
          (1 + (K : ℝ)⁻¹) ^ K ≤ (Real.exp ((K : ℝ)⁻¹)) ^ K :=
            pow_le_pow_left₀ (by positivity) h2 K
          _ = Real.exp ((K : ℝ) * (K : ℝ)⁻¹) := by rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by rw [mul_inv_cancel₀ hKpos.ne']
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc
        (((K + 1 : ℕ) : ℝ) / 3) ^ (K + 1)
            = (((K + 1 : ℕ) : ℝ) / 3) * ((((K + 1 : ℕ) : ℝ) / (K : ℝ)) ^ K * ((K : ℝ) / 3) ^ K) := by
              rw [pow_succ', ← mul_pow]
              congr 2
              field_simp
        _ ≤ (((K + 1 : ℕ) : ℝ) / 3) * (3 * (K.factorial : ℝ)) := by
              gcongr
        _ = ((K + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ]
              push_cast
              ring

/-! ### Part 2: Finset trimming -/

private lemma exists_subset_sum_between (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) (target : ℝ) (ht0 : 0 ≤ target)
    (hle : target ≤ ∑ x ∈ S, f x) :
    ∃ P ⊆ S, target ≤ ∑ x ∈ P, f x ∧ ∑ x ∈ P, f x ≤ target + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty] at hle
    exact ⟨∅, Subset.refl ∅, by simp; linarith, by simp; linarith⟩
  | @insert a s has ih =>
    have hfs : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1 := fun x hx => hf x (mem_insert_of_mem hx)
    have hfa : 0 ≤ f a ∧ f a ≤ 1 := hf a (mem_insert_self a s)
    by_cases hs : target ≤ ∑ x ∈ s, f x
    · obtain ⟨P, hPs, hP1, hP2⟩ := ih hfs hs
      exact ⟨P, hPs.trans (subset_insert a s), hP1, hP2⟩
    · push Not at hs
      refine ⟨insert a s, Subset.refl _, hle, ?_⟩
      rw [sum_insert has]
      linarith

/-! ### Part 3: CRT hit counting -/

private lemma card_range_mod_eq_approx (X D : ℕ) (hD : 0 < D) (c : ZMod D) :
    |(((range X).filter (fun q : ℕ => (q : ZMod D) = c)).card : ℝ) - (X : ℝ) / D| ≤ 1 := by
  have : NeZero D := ⟨hD.ne'⟩
  let r : ℕ := c.val
  have hrlt : r < D := ZMod.val_lt c
  have hrc : (r : ZMod D) = c := ZMod.natCast_zmod_val c
  have hfilt : (range X).filter (fun q : ℕ => (q : ZMod D) = c) =
      (range X).filter (fun q => q % D = r) := by
    ext q
    simp only [mem_filter, mem_range, and_congr_right_iff]
    intro _
    constructor
    · intro hq
      have h1 : ((q % D : ℕ) : ZMod D) = (r : ZMod D) := by
        rw [hrc, ← hq, ZMod.natCast_mod]
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt q hD), ZMod.val_natCast_of_lt hrlt] at h2
    · intro hq
      rw [← hrc, ← ZMod.natCast_mod q D, hq]
  rw [hfilt]
  let m : ℕ := X / D + if r < X % D then 1 else 0
  have hcard : ((range X).filter (fun q => q % D = r)).card = m := by
    have hbij : ((range X).filter (fun q => q % D = r)).card = (range m).card := by
      refine Finset.card_bij (fun q _ => q / D) ?_ ?_ ?_
      · intro q hq
        rw [mem_filter, mem_range] at hq
        rw [mem_range]
        have hdiv : D * (q / D) + q % D = q := Nat.div_add_mod q D
        have hXdiv : D * (X / D) + X % D = X := Nat.div_add_mod X D
        have hXmod : X % D < D := Nat.mod_lt X hD
        dsimp only [m]
        split_ifs with hlt <;> nlinarith
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [mem_filter] at hq₁ hq₂
        have h1 := Nat.div_add_mod q₁ D
        have h2 := Nat.div_add_mod q₂ D
        rw [← h1, ← h2, heq, hq₁.2, hq₂.2]
      · intro u hu
        rw [mem_range] at hu
        refine ⟨D * u + r, ?_, ?_⟩
        · rw [mem_filter, mem_range]
          have hXdiv : D * (X / D) + X % D = X := Nat.div_add_mod X D
          refine ⟨?_, ?_⟩
          · dsimp only [m] at hu
            split_ifs at hu with hlt
            · have : u ≤ X / D := by omega
              nlinarith
            · have h1 : D * (u + 1) ≤ D * (X / D) := Nat.mul_le_mul_left D (by omega)
              have h2 : D * (u + 1) = D * u + D := by ring
              omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
        · rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hrlt, add_zero]
    rw [hbij, card_range]
  rw [hcard]
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdiv_lo : ((X / D : ℕ) : ℝ) ≤ (X : ℝ) / D := by
    rw [le_div_iff₀ hDpos]
    exact_mod_cast Nat.div_mul_le_self X D
  have hdiv_hi : (X : ℝ) / D < ((X / D : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDpos]
    have hlt : X < (X / D + 1) * D := by
      have := Nat.div_add_mod X D
      have := Nat.mod_lt X hD
      nlinarith
    exact_mod_cast hlt
  have hm_lo : ((X / D : ℕ) : ℝ) ≤ (m : ℝ) := by
    dsimp only [m]
    split_ifs <;> push_cast <;> linarith
  have hm_hi : (m : ℝ) ≤ ((X / D : ℕ) : ℝ) + 1 := by
    dsimp only [m]
    split_ifs <;> push_cast <;> linarith
  rw [abs_le]
  constructor <;> linarith

private lemma card_badSet (r h : ℕ) (T : Finset ℕ) (hr : r.Prime) (hr2 : 2 < r)
    (hT : ∀ t ∈ T, t < r) :
    (badSet r h T).card = T.card := by
  have : Fact r.Prime := ⟨hr⟩
  have h2ne : (2 ^ h : ZMod r) ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold badSet
  rw [card_image_of_injOn]
  intro t₁ ht₁ t₂ ht₂ heq
  have hmul : (t₁ : ZMod r) = (t₂ : ZMod r) := by
    have hneg := congrArg Neg.neg heq
    simp only [neg_neg] at hneg
    have hmul' := congrArg (fun x => (2 ^ h : ZMod r) * x) hneg
    simpa [mul_assoc, mul_inv_cancel_left₀ h2ne] using hmul'
  have hval := congrArg ZMod.val hmul
  rwa [ZMod.val_natCast_of_lt (hT t₁ ht₁), ZMod.val_natCast_of_lt (hT t₂ ht₂)] at hval

private lemma hitPrime_iff_mem_badSet (r h : ℕ) (T : Finset ℕ) (hr : r.Prime) (hr2 : 2 < r)
    (q : ℕ) :
    hitPrime h T r q ↔ (q : ZMod r) ∈ badSet r h T := by
  have : Fact r.Prime := ⟨hr⟩
  have h2ne : (2 ^ h : ZMod r) ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold hitPrime badSet
  rw [mem_image]
  constructor
  · rintro ⟨t, ht, hdvd⟩
    refine ⟨t, ht, ?_⟩
    have h0 : ((2 ^ h * q + t : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
    push_cast at h0
    have h1 : (2 ^ h : ZMod r) * (q : ZMod r) = -(t : ZMod r) := eq_neg_of_add_eq_zero_left h0
    have h2 := congrArg (fun x => (2 ^ h : ZMod r)⁻¹ * x) h1
    simpa [mul_assoc, inv_mul_cancel_left₀ h2ne, mul_neg] using h2.symm
  · rintro ⟨t, ht, heq⟩
    refine ⟨t, ht, (ZMod.natCast_eq_zero_iff _ r).mp ?_⟩
    push_cast
    rw [← heq]
    simp [mul_neg, mul_inv_cancel_left₀ h2ne]

private lemma card_crt_bad (h : ℕ) (T A : Finset ℕ) :
    ∀ [NeZero (∏ r ∈ A, r)],
    (∀ r ∈ A, r.Prime ∧ 2 < r ∧ ∀ t ∈ T, t < r) →
    (Finset.univ.filter (fun x : ZMod (∏ r ∈ A, r) =>
      ∀ (r : ℕ) (hr : r ∈ A),
        ZMod.castHom (Finset.dvd_prod_of_mem _ hr) (ZMod r) x ∈ badSet r h T)).card =
      T.card ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.filter_true, Finset.card_empty, pow_zero]
    rw [Finset.card_univ, ZMod.card, Finset.prod_empty]
  | @insert a s has ih =>
    intro _ hA
    have ha := hA a (mem_insert_self a s)
    have hs : ∀ r ∈ s, r.Prime ∧ 2 < r ∧ ∀ t ∈ T, t < r :=
      fun r hr => hA r (mem_insert_of_mem hr)
    have hcop : a.Coprime (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hne : a ≠ r := fun hEq => has (hEq ▸ hr)
      exact (Nat.coprime_primes ha.1 (hs r hr).1).mpr hne
    have hprod_eq : ∏ r ∈ insert a s, r = a * ∏ r ∈ s, r := prod_insert has
    have hcard_ins : (insert a s).card = s.card + 1 := card_insert_of_notMem has
    rw [hcard_ins, pow_succ']
    let D := ∏ r ∈ s, r
    have hDnz : NeZero D := ⟨Finset.prod_ne_zero_iff.mpr fun r hr => (hs r hr).1.ne_zero⟩
    have hanz : NeZero a := ⟨ha.1.ne_zero⟩
    let e0 : ZMod (∏ r ∈ insert a s, r) ≃+* ZMod (a * D) :=
      ZMod.ringEquivCongr hprod_eq
    let e : ZMod (∏ r ∈ insert a s, r) ≃+* ZMod a × ZMod D :=
      e0.trans (ZMod.chineseRemainder hcop)
    let S₁ : Finset (ZMod a) := badSet a h T
    let S₂ : Finset (ZMod D) :=
      Finset.univ.filter fun y : ZMod D =>
        ∀ (r : ℕ) (hr : r ∈ s),
          ZMod.castHom (Finset.dvd_prod_of_mem _ hr) (ZMod r) y ∈ badSet r h T
    have he1_all : ∀ x : ZMod (∏ r ∈ insert a s, r),
        (e x).1 = ZMod.castHom (Finset.dvd_prod_of_mem _ (mem_insert_self a s)) (ZMod a) x := by
      intro x
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
      rfl
    have he2_all : ∀ (x : ZMod (∏ r ∈ insert a s, r)) (r : ℕ) (hr : r ∈ s),
        ZMod.castHom (Finset.dvd_prod_of_mem _ hr) (ZMod r) (e x).2 =
        ZMod.castHom (Finset.dvd_prod_of_mem _ (mem_insert_of_mem hr)) (ZMod r) x := by
      intro x r hr
      rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast]
      change ZMod.castHom (Finset.dvd_prod_of_mem _ hr) (ZMod r) (x.val : ZMod D) = (x.val : ZMod r)
      exact map_natCast _ _
    have hbij :
        (Finset.univ.filter (fun x : ZMod (∏ r ∈ insert a s, r) =>
          ∀ (r : ℕ) (hr : r ∈ insert a s),
            ZMod.castHom (Finset.dvd_prod_of_mem _ hr) (ZMod r) x ∈ badSet r h T)).card =
        (S₁ ×ˢ S₂).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        rw [mem_filter] at hx
        rw [mem_product]
        refine ⟨?_, ?_⟩
        · rw [he1_all x]
          exact hx.2 a (mem_insert_self a s)
        · rw [mem_filter]
          refine ⟨mem_univ _, fun r hr => ?_⟩
          rw [he2_all x r hr]
          exact hx.2 r (mem_insert_of_mem hr)
      · intro x₁ _ x₂ _ heq
        exact e.injective heq
      · intro p hp
        rw [mem_product] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        rw [mem_filter]
        refine ⟨mem_univ _, fun r hr => ?_⟩
        have hpx : e (e.symm p) = p := e.apply_symm_apply p
        rcases mem_insert.mp hr with rfl | hrs
        · rw [← he1_all (e.symm p), hpx]
          exact hp.1
        · rw [← he2_all (e.symm p) r hrs, hpx]
          exact (mem_filter.mp hp.2).2 r hrs
    rw [hbij, card_product, card_badSet a h T ha.1 ha.2.1 ha.2.2, ih hs]

open Classical in
private lemma card_hit_all_approx (X h : ℕ) (T A : Finset ℕ)
    (hA : ∀ r ∈ A, r.Prime ∧ 2 < r ∧ ∀ t ∈ T, t < r) :
    |((((range X).filter (fun q => ∀ r ∈ A, hitPrime h T r q)).card : ℝ) -
        (X : ℝ) * ∏ r ∈ A, (T.card : ℝ) / (r : ℝ))| ≤ (T.card : ℝ) ^ A.card := by
  let D : ℕ := ∏ r ∈ A, r
  have hDpos : 0 < D := Finset.prod_pos fun r hr => (hA r hr).1.pos
  have : NeZero D := ⟨hDpos.ne'⟩
  have : NeZero (∏ r ∈ A, r) := ‹NeZero D›
  let Bad : Finset (ZMod D) :=
    Finset.univ.filter fun x : ZMod D =>
      ∀ (r : ℕ) (hr : r ∈ A),
        ZMod.castHom (Finset.dvd_prod_of_mem _ hr) (ZMod r) x ∈ badSet r h T
  have hBad_card : Bad.card = T.card ^ A.card := card_crt_bad h T A hA
  have hpart : ((range X).filter (fun q => ∀ r ∈ A, hitPrime h T r q)).card =
      ∑ c ∈ Bad, ((range X).filter (fun q : ℕ => (q : ZMod D) = c)).card := by
    have hmem : ∀ q : ℕ, (∀ r ∈ A, hitPrime h T r q) ↔ (q : ZMod D) ∈ Bad := by
      intro q
      simp only [Bad, mem_filter, mem_univ, true_and, map_natCast]
      refine forall₂_congr fun r hr => ?_
      exact hitPrime_iff_mem_badSet r h T (hA r hr).1 (hA r hr).2.1 q
    have hfilt : (range X).filter (fun q => ∀ r ∈ A, hitPrime h T r q) =
        (range X).filter (fun q : ℕ => (q : ZMod D) ∈ Bad) := by
      ext q
      simp only [mem_filter, hmem]
    rw [hfilt]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q : ℕ => (q : ZMod D)) (t := Bad)]
    · refine sum_congr rfl fun c hc => ?_
      congr 1
      ext q
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hc⟩, h.2⟩⟩
    · intro q hq
      exact (mem_filter.mp hq).2
  have hprod_eq : (X : ℝ) * ∏ r ∈ A, (T.card : ℝ) / (r : ℝ) =
      ∑ _c ∈ Bad, (X : ℝ) / (D : ℝ) := by
    rw [sum_const, hBad_card, nsmul_eq_mul, prod_div_distrib, prod_const]
    have hDcast : (D : ℝ) = ∏ r ∈ A, (r : ℝ) := by
      dsimp only [D]
      push_cast
      rfl
    rw [hDcast]
    push_cast
    ring
  rw [hpart, Nat.cast_sum, hprod_eq, ← sum_sub_distrib]
  calc
    |∑ c ∈ Bad, ((((range X).filter (fun q : ℕ => (q : ZMod D) = c)).card : ℝ) - (X : ℝ) / D)|
        ≤ ∑ c ∈ Bad, |(((range X).filter (fun q : ℕ => (q : ZMod D) = c)).card : ℝ) - (X : ℝ) / D| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Bad, (1 : ℝ) :=
          sum_le_sum fun c _ => card_range_mod_eq_approx X D hDpos c
    _ = (T.card : ℝ) ^ A.card := by
          rw [sum_const, hBad_card, nsmul_eq_mul, mul_one]
          norm_cast

/-! ### Part 4: Analytic lower bound on AP primes from Mathlib PrimesInAP -/

private lemma vonMangoldt_lseries_upper_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : ℝ}, x ∈ Set.Ioc 1 2 →
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x ≤ 1 / (x - 1) + C := by
  open ArithmeticFunction.vonMangoldt in
  have ha : IsUnit (0 : ZMod 1) := isUnit_of_subsingleton 0
  have hrc : ∀ n : ℕ, residueClass (0 : ZMod 1) n = ArithmeticFunction.vonMangoldt n := by
    intro n
    simp [residueClass, Subsingleton.elim (n : ZMod 1) 0]
  have H : ∀ {x : ℝ}, 1 < x →
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x =
        (LFunctionResidueClassAux (0 : ZMod 1) x).re + 1 / (x - 1) := by
    intro x hx
    simp_rw [← hrc]
    refine Complex.ofReal_injective ?_
    simp only [Complex.ofReal_tsum, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sub]
    have haux := eqOn_LFunctionResidueClassAux ha
      (show (x : ℂ) ∈ {s : ℂ | 1 < s.re} by simpa using hx)
    have hreal := LFunctionResidueClassAux_real ha hx
    simp only [Nat.totient_one, Nat.cast_one, inv_one] at haux
    rw [← hreal, haux, sub_add_cancel]
    rw [LSeries]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp [LSeries.term, hn]
  have hcont : ContinuousOn (fun x : ℝ => (LFunctionResidueClassAux (0 : ZMod 1) x).re)
      (Set.Icc 1 2) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ)
      (continuousOn_LFunctionResidueClassAux (0 : ZMod 1))
      (fun _ _ => trivial) |>.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hx.1
  obtain ⟨C, hC⟩ := bddAbove_def.mp <| IsCompact.bddAbove_image isCompact_Icc hcont
  refine ⟨max 0 C, le_max_left 0 C, fun {x} hx => ?_⟩
  rw [H hx.1, add_comm]
  gcongr
  exact (hC _ (Set.mem_image_of_mem _ (Set.mem_Icc_of_Ioc hx))).trans (le_max_right 0 C)

private lemma summable_vonMangoldt_div_rpow {x : ℝ} (hx : 1 < x) :
    Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ x := by
  have hrc : ∀ n : ℕ, ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n =
      ArithmeticFunction.vonMangoldt n := fun n => by
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
  have hs := LSeries.summable_real_of_abscissaOfAbsConv_lt <|
    (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (0 : ZMod 1)).trans_lt <|
      (show (1 : EReal) < (x : EReal) by exact_mod_cast hx)
  simpa [hrc] using hs

private lemma ap_prime_block_lower_bound (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (a : ZMod p) (ha : IsUnit a) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (3 : ℝ) / ((240 * p * (p - 1) : ℕ) : ℝ) ≤
        ∑ r ∈ (Finset.Ioc X (X ^ (240 * p * (p - 1)))).filter
          (fun r : ℕ => r.Prime ∧ (r : ZMod p) = a), (1 : ℝ) / (r : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let A : ℕ := 240 * p * (p - 1)
  have hApos : 0 < A := by
    dsimp only [A]
    have : 1 ≤ p - 1 := by omega
    positivity
  have hA2 : 2 ≤ A := by
    dsimp only [A]
    have : 2 ≤ p - 1 := by omega
    nlinarith
  obtain ⟨C_lo, hC_lo⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  obtain ⟨C_hi, hC_hi0, hC_hi⟩ := vonMangoldt_lseries_upper_bound
  have hnp_sum := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  have hC_np0 : 0 ≤ C_np := tsum_nonneg fun n => by
    split_ifs
    · simp
    · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (Nat.cast_nonneg n)
  let B : ℝ := max 0 C_lo + C_np + 4 * C_hi
  have hB0 : 0 ≤ B := by positivity
  let X₀ : ℕ := max 3 (Nat.ceil (Real.exp (B / 3)) + 1)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := (le_max_left 3 _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_gt1 : 1 < Real.log (X : ℝ) := by
    have h3 : Real.exp 1 < (X : ℝ) := by
      have hX3r : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
      linarith [Real.exp_one_lt_d9]
    have := Real.log_lt_log (Real.exp_pos 1) h3
    simpa [Real.log_exp] using this
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hlogX_B : B ≤ 3 * Real.log (X : ℝ) := by
    have hXexp : Real.exp (B / 3) ≤ (X : ℝ) := by
      have h1 : Nat.ceil (Real.exp (B / 3)) + 1 ≤ X := (le_max_right 3 _).trans hX
      have h2 : Real.exp (B / 3) ≤ (Nat.ceil (Real.exp (B / 3)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (Real.exp (B / 3)) : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show Nat.ceil (Real.exp (B / 3)) ≤ X by omega)
      linarith
    have := Real.log_le_log (Real.exp_pos (B / 3)) hXexp
    rw [Real.log_exp] at this
    linarith
  have hphi_eq : p.totient = p - 1 := Nat.totient_prime hp
  let phi : ℝ := (p.totient : ℝ)
  have hphi2 : (2 : ℝ) ≤ phi := by
    dsimp only [phi]
    rw [hphi_eq]
    exact_mod_cast (show 2 ≤ p - 1 by omega)
  have hphi_pos : 0 < phi := by linarith
  let L : ℝ := 12 * phi * Real.log (X : ℝ)
  have hL24 : 24 ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  let σ : ℝ := 1 / L
  have hσ_pos : 0 < σ := by positivity
  have hσ_le1 : σ ≤ 1 := by
    dsimp only [σ]
    rw [div_le_one hLpos]
    linarith
  have hx1 : 1 + σ ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hx2 : 1 + σ / 2 ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  let f : ℕ → ℝ := fun n =>
    (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ (1 + σ)
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by
    dsimp only [f]
    split_ifs
    · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity)
    · simp
  have hf_le_vm : ∀ n, f n ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + σ) := fun n => by
    dsimp only [f]
    gcongr
    split_ifs
    · exact ArithmeticFunction.vonMangoldt.residueClass_le a n
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hf_sum : Summable f :=
    (summable_vonMangoldt_div_rpow hx1.1).of_nonneg_of_le hf_nonneg hf_le_vm
  -- Step A: Lower bound on tsum f
  have htotal : 12 * Real.log (X : ℝ) - (C_lo + C_np) ≤ ∑' n, f n := by
    have hrc_sum : Summable fun n : ℕ =>
        ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + σ) :=
      (summable_vonMangoldt_div_rpow hx1.1).of_nonneg_of_le
        (fun n => div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity))
        (fun n => div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt.residueClass_le a n) (by positivity))
    let gnp : ℕ → ℝ := fun n =>
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ (1 + σ)
    have hgnp_le : ∀ n, gnp n ≤
        (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) := by
      intro n
      dsimp only [gnp]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · split_ifs
        · simp
        · refine div_le_div_of_nonneg_left
            (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) ?_
          conv_lhs => rw [← Real.rpow_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hx1.1.le
    have hgnp_sum : Summable gnp :=
      hnp_sum.of_nonneg_of_le (fun n => by
        dsimp only [gnp]
        split_ifs
        · simp
        · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity))
        hgnp_le
    have hsplit : ∑' n, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ (1 + σ) =
        (∑' n, f n) + (∑' n, gnp n) := by
      rw [← hf_sum.tsum_add hgnp_sum]
      refine tsum_congr fun n => ?_
      dsimp only [f, gnp]
      split_ifs <;> ring
    have hlo := hC_lo hx1
    have hgnp_tsum : ∑' n, gnp n ≤ C_np := hgnp_sum.tsum_le_tsum hgnp_le hnp_sum
    have hmain : phi⁻¹ / ((1 + σ) - 1) = 12 * Real.log (X : ℝ) := by
      rw [add_sub_cancel_left]
      dsimp only [σ, L]
      field_simp
    rw [hsplit] at hlo
    dsimp only [phi] at hmain
    linarith
  -- Step B: Split tsum f = S1 + S2 + S3
  let S₁ : ℝ := ∑ n ∈ Finset.Iic X, f n
  let S₂ : ℝ := ∑ n ∈ Finset.Ioc X (X ^ A), f n
  let S₃ : ℝ := ∑' n : ℕ, if X ^ A < n then f n else 0
  have hS3_sum : Summable fun n : ℕ => if X ^ A < n then f n else 0 :=
    hf_sum.of_nonneg_of_le (fun n => by split_ifs; exacts [hf_nonneg n, le_rfl])
      (fun n => by split_ifs; exacts [le_rfl, hf_nonneg n])
  have hdecomp : ∑' n, f n = S₁ + S₂ + S₃ := by
    have hIic_le : X ≤ X ^ A := Nat.le_self_pow (by omega : A ≠ 0) X
    have h12 : S₁ + S₂ = ∑ n ∈ Finset.Iic (X ^ A), f n := by
      dsimp only [S₁, S₂]
      rw [← sum_union (Finset.Iic_disjoint_Ioc (le_refl X))]
      congr 1
      ext n
      simp only [mem_union, mem_Iic, mem_Ioc]
      omega
    have hfin : ∑' n : ℕ, (if n ≤ X ^ A then f n else 0) = ∑ n ∈ Finset.Iic (X ^ A), f n := by
      rw [tsum_eq_sum (s := Finset.Iic (X ^ A))]
      · refine sum_congr rfl fun n hn => if_pos (mem_Iic.mp hn)
      · intro n hn
        exact if_neg (by simpa [mem_Iic] using hn)
    have hfin_sum : Summable fun n : ℕ => if n ≤ X ^ A then f n else 0 :=
      hf_sum.of_nonneg_of_le (fun n => by split_ifs; exacts [hf_nonneg n, le_rfl])
        (fun n => by split_ifs; exacts [le_rfl, hf_nonneg n])
    rw [h12, ← hfin]
    dsimp only [S₃]
    rw [← hfin_sum.tsum_add hS3_sum]
    refine tsum_congr fun n => ?_
    by_cases h : n ≤ X ^ A
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  -- Step C: Upper bound on S₁
  have hS₁ : S₁ ≤ 3 * Real.log (X : ℝ) + 3 * C_hi := by
    let τ : ℝ := 1 / Real.log (X : ℝ)
    have hτ_pos : 0 < τ := by positivity
    have hτ_lt1 : τ < 1 := by
      dsimp only [τ]
      rw [div_lt_one hlogX_pos]
      exact hlogX_gt1
    have hxτ : 1 + τ ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hterm : ∀ n ∈ Finset.Iic X,
        f n ≤ 3 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + τ)) := by
      intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [f]
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        have hnX : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast mem_Iic.mp hn
        have hnrpow : (n : ℝ) ^ τ ≤ 3 := by
          rw [Real.rpow_def_of_pos hn_pos]
          have hlogle : Real.log (n : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hn_pos hnX
          have hexp_le : Real.log (n : ℝ) * τ ≤ 1 := by
            dsimp only [τ]
            rw [mul_one_div, div_le_one hlogX_pos]
            exact hlogle
          calc
            Real.exp (Real.log (n : ℝ) * τ) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp_le
            _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : f n ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
          calc
            f n ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + σ) := hf_le_vm n
            _ ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) := by
              refine div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hn_pos ?_
              conv_lhs => rw [← Real.rpow_one (n : ℝ)]
              exact Real.rpow_le_rpow_of_exponent_le hn1 hx1.1.le
        have h2 : ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
            3 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + τ)) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one, mul_div_assoc']
          rw [div_le_div_iff₀ hn_pos (by positivity)]
          have hvm0 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
          have hmul3 : ArithmeticFunction.vonMangoldt n * (n : ℝ) * (n : ℝ) ^ τ ≤
              ArithmeticFunction.vonMangoldt n * (n : ℝ) * 3 :=
            mul_le_mul_of_nonneg_left hnrpow (mul_nonneg hvm0 hn_pos.le)
          linarith
        exact h1.trans h2
    calc
      S₁ ≤ ∑ n ∈ Finset.Iic X, 3 * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + τ)) :=
            sum_le_sum hterm
      _ = 3 * ∑ n ∈ Finset.Iic X, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + τ) := by
            rw [mul_sum]
      _ ≤ 3 * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + τ) := by
            gcongr
            exact (summable_vonMangoldt_div_rpow hxτ.1).sum_le_tsum (Finset.Iic X)
              (fun n _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      _ ≤ 3 * (1 / ((1 + τ) - 1) + C_hi) := by gcongr; exact hC_hi hxτ
      _ = 3 * Real.log (X : ℝ) + 3 * C_hi := by
            rw [add_sub_cancel_left]
            dsimp only [τ]
            field_simp
  -- Step D: Upper bound on S₃
  have hS₃ : S₃ ≤ 3 * Real.log (X : ℝ) + C_hi := by
    have hcoeff : ∀ n : ℕ, (if X ^ A < n then f n else 0) ≤
        (1 / (10 * phi)) * (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + σ / 2)) := by
      intro n
      split_ifs with hgt
      · have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 0 < X ^ A := pow_pos (by omega) A
          exact_mod_cast (show 0 < n by omega)
        have hXA_pos : (0 : ℝ) < ((X ^ A : ℕ) : ℝ) := by
          exact_mod_cast pow_pos (by omega : 0 < X) A
        have hXAn : ((X ^ A : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
        have hpow_lb : 10 * phi ≤ (n : ℝ) ^ (σ / 2) := by
          have h1 : ((X ^ A : ℕ) : ℝ) ^ (σ / 2) ≤ (n : ℝ) ^ (σ / 2) :=
            Real.rpow_le_rpow hXA_pos.le hXAn (by positivity)
          have h2 : ((X ^ A : ℕ) : ℝ) ^ (σ / 2) = Real.exp (10 * (p : ℝ)) := by
            rw [Real.rpow_def_of_pos hXA_pos, Nat.cast_pow, Real.log_pow]
            congr 1
            dsimp only [σ, L, A, phi]
            rw [hphi_eq]
            have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (show p - 1 ≠ 0 by omega)
            push_cast
            field_simp [hlogX_pos.ne', hp1_ne]
            ring
          have h3 : 10 * phi ≤ Real.exp (10 * (p : ℝ)) := by
            have hle : 10 * phi ≤ 10 * (p : ℝ) + 1 := by
              dsimp only [phi]
              rw [hphi_eq]
              have : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
              linarith
            exact hle.trans (Real.add_one_le_exp (10 * (p : ℝ)))
          linarith
        calc
          f n ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + σ) := hf_le_vm n
          _ = (1 / (n : ℝ) ^ (σ / 2)) *
                (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + σ / 2)) := by
                rw [show (1 + σ : ℝ) = (1 + σ / 2) + σ / 2 by ring, Real.rpow_add hn_pos]
                ring
          _ ≤ (1 / (10 * phi)) *
                (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + σ / 2)) := by
                gcongr
      · exact mul_nonneg (by positivity)
          (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    calc
      S₃ ≤ ∑' n : ℕ, (1 / (10 * phi)) *
            (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + σ / 2)) :=
            hS3_sum.tsum_le_tsum hcoeff ((summable_vonMangoldt_div_rpow hx2.1).mul_left _)
      _ = (1 / (10 * phi)) * ∑' n : ℕ,
            ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (1 + σ / 2) := tsum_mul_left
      _ ≤ (1 / (10 * phi)) * (1 / ((1 + σ / 2) - 1) + C_hi) := by gcongr; exact hC_hi hx2
      _ = (12 / 5) * Real.log (X : ℝ) + C_hi / (10 * phi) := by
            rw [add_sub_cancel_left]
            dsimp only [σ, L]
            field_simp [hphi_pos.ne']
            ring
      _ ≤ 3 * Real.log (X : ℝ) + C_hi := by
            have hCdiv : C_hi / (10 * phi) ≤ C_hi := by
              rw [div_le_iff₀ (by linarith)]
              nlinarith
            linarith
  -- Step E: Combine to bound S₂ from below, then divide by A * log X
  have hS₂_lb : 3 * Real.log (X : ℝ) ≤ S₂ := by
    have hClo : C_lo ≤ max 0 C_lo := le_max_right 0 C_lo
    dsimp only [B] at hlogX_B
    linarith
  have hS₂_ub : S₂ ≤ (A : ℝ) * Real.log (X : ℝ) *
      ∑ r ∈ (Finset.Ioc X (X ^ A)).filter (fun r : ℕ => r.Prime ∧ (r : ZMod p) = a), (1 : ℝ) / (r : ℝ) := by
    rw [mul_sum]
    dsimp only [S₂]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc X (X ^ A))
      (fun r : ℕ => r.Prime ∧ (r : ZMod p) = a)]
    have hzero : ∑ r ∈ (Finset.Ioc X (X ^ A)).filter (fun r : ℕ => ¬ (r.Prime ∧ (r : ZMod p) = a)),
        f r = 0 := by
      refine sum_eq_zero fun r hr => ?_
      have hnot := (mem_filter.mp hr).2
      dsimp only [f]
      by_cases hp' : r.Prime
      · have hne : (r : ZMod p) ≠ a := fun hEq => hnot ⟨hp', hEq⟩
        simp [hp', ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem, hne]
      · simp [hp']
    rw [hzero, add_zero]
    refine sum_le_sum fun r hr => ?_
    rcases mem_filter.mp hr with ⟨hrIoc, hrp, hra⟩
    have hr_le : (r : ℝ) ≤ ((X ^ A : ℕ) : ℝ) := by exact_mod_cast (mem_Ioc.mp hrIoc).2
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrp.pos
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrp.one_le
    have hf_eq : f r = Real.log (r : ℝ) / (r : ℝ) ^ (1 + σ) := by
      dsimp only [f]
      rw [if_pos hrp]
      simp [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_mem, hra,
        ArithmeticFunction.vonMangoldt_apply_prime hrp]
    rw [hf_eq]
    have hlog_le : Real.log (r : ℝ) ≤ (A : ℝ) * Real.log (X : ℝ) := by
      calc
        Real.log (r : ℝ) ≤ Real.log ((X ^ A : ℕ) : ℝ) := Real.log_le_log hr_pos hr_le
        _ = (A : ℝ) * Real.log (X : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
    have hpow_ge : (r : ℝ) ≤ (r : ℝ) ^ (1 + σ) := by
      conv_lhs => rw [← Real.rpow_one (r : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hr1 hx1.1.le
    calc
      Real.log (r : ℝ) / (r : ℝ) ^ (1 + σ)
          ≤ ((A : ℝ) * Real.log (X : ℝ)) / (r : ℝ) := by
            exact div_le_div₀ (by positivity) hlog_le hr_pos hpow_ge
      _ = (A : ℝ) * Real.log (X : ℝ) * (1 / (r : ℝ)) := by ring
  have hAlog_pos : 0 < (A : ℝ) * Real.log (X : ℝ) := by positivity
  rw [div_le_iff₀ (Nat.cast_pos.mpr hApos)]
  have hmul : 3 * Real.log (X : ℝ) ≤
      (∑ r ∈ (Finset.Ioc X (X ^ A)).filter (fun r : ℕ => r.Prime ∧ (r : ZMod p) = a), (1 : ℝ) / (r : ℝ)) *
        (A : ℝ) * Real.log (X : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hmul hlogX_pos

private lemma ap_prime_multiblock_lower_bound (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (a : ZMod p) (ha : IsUnit a) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X N : ℕ, X₀ ≤ X →
      (3 * (N : ℝ)) / ((240 * p * (p - 1) : ℕ) : ℝ) ≤
        ∑ r ∈ (Finset.Ioc X (X ^ ((240 * p * (p - 1)) ^ N))).filter
          (fun r : ℕ => r.Prime ∧ (r : ZMod p) = a), (1 : ℝ) / (r : ℝ) := by
  let A : ℕ := 240 * p * (p - 1)
  have hA2 : 2 ≤ A := by
    dsimp only [A]
    have : 2 ≤ p - 1 := by omega
    nlinarith
  obtain ⟨X₀, hX₀3, hblock⟩ := ap_prime_block_lower_bound p hp hp2 a ha
  refine ⟨X₀, hX₀3, fun X N hX => ?_⟩
  have hX3 : 3 ≤ X := hX₀3.trans hX
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hpow_le : X ≤ X ^ (A ^ N) := Nat.le_self_pow (pow_ne_zero N (by omega)) X
    have hpow_le2 : X ^ (A ^ N) ≤ X ^ (A ^ (N + 1)) := by
      exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ N))
    have hunion :
        Finset.Ioc X (X ^ (A ^ (N + 1))) =
          Finset.Ioc X (X ^ (A ^ N)) ∪ Finset.Ioc (X ^ (A ^ N)) (X ^ (A ^ (N + 1))) := by
      ext r
      simp only [mem_Ioc, mem_union]
      omega
    have hdisj : Disjoint (Finset.Ioc X (X ^ (A ^ N)))
        (Finset.Ioc (X ^ (A ^ N)) (X ^ (A ^ (N + 1)))) :=
      Finset.Ioc_disjoint_Ioc_of_le le_rfl
    rw [hunion, filter_union, sum_union (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
    have hnext : (X ^ (A ^ N)) ^ A = X ^ (A ^ (N + 1)) := by
      rw [← pow_mul, ← pow_succ]
    have hblk := hblock (X ^ (A ^ N)) (hX.trans hpow_le)
    rw [hnext] at hblk
    have hdiv : (3 * ((N + 1 : ℕ) : ℝ)) / ((240 * p * (p - 1) : ℕ) : ℝ) =
        (3 * (N : ℝ)) / ((240 * p * (p - 1) : ℕ) : ℝ) +
          (3 : ℝ) / ((240 * p * (p - 1) : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hdiv]
    linarith

/-! ### Part 5: Asymptotic exponent bound for the Bonferroni error term -/

private lemma eventually_error_exp_le (k : ℕ) :
    ∃ M : ℕ, ∀ b : ℕ, M ≤ b →
      2 + k * (Nat.log 2 b + 1) + (Nat.log 2 b + 1) +
        20 * k * (Nat.log 2 b + 1) ^ 2 * (k * Nat.sqrt b + 1) ≤ b := by
  have hlo : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 8)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hbound : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ((1 : ℝ) / 8) := by
    filter_upwards [hlo.bound (show (0 : ℝ) < 1 by norm_num),
      eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have h1 := (abs_le.mp hx).2
    have hpos : 0 ≤ x ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg hpos] at h1
    exact h1
  let Kcoeff : ℝ := (2 + 3 * (k + 1) + 180 * k + 180 * k ^ 2 : ℕ)
  have hcoeff : ∀ᶠ x : ℝ in atTop, Kcoeff * x ^ ((3 : ℝ) / 4) ≤ x := by
    filter_upwards [eventually_ge_atTop (max 1 (Kcoeff ^ 4))] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hxK : Kcoeff ^ 4 ≤ x := (le_max_right _ _).trans hx
    have hxpos : 0 < x := by linarith
    have hK0 : 0 ≤ Kcoeff := by positivity
    have hK4 : Kcoeff ≤ x ^ ((1 : ℝ) / 4) := by
      have hpow : (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
        norm_num
      have h1 : Kcoeff ^ 4 ≤ (x ^ ((1 : ℝ) / 4)) ^ 4 := by linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hxpos.le _) h1
    calc
      Kcoeff * x ^ ((3 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hK4 (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (((1 : ℝ) / 4) + ((3 : ℝ) / 4)) := (Real.rpow_add hxpos _ _).symm
      _ = x := by norm_num
  have hev : ∀ᶠ x : ℝ in atTop,
      Real.log x ≤ x ^ ((1 : ℝ) / 8) ∧ Kcoeff * x ^ ((3 : ℝ) / 4) ≤ x ∧ 16 ≤ x :=
    hbound.and (hcoeff.and (eventually_ge_atTop 16))
  obtain ⟨B, hB⟩ := eventually_atTop.mp hev
  refine ⟨Nat.ceil B + 16, fun b hb => ?_⟩
  have hbr : B ≤ (b : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast (show Nat.ceil B ≤ b by omega))
  obtain ⟨hlog, hcr, hb16⟩ := hB (b : ℝ) hbr
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
  have hlog2_lb : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h1 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos ((1 : ℝ) / 2)]
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  have h1_le_18 : (1 : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 8) := Real.one_le_rpow hb1 (by norm_num)
  have h1_le_14 : (1 : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hb1 (by norm_num)
  have h1_le_12 : (1 : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hb1 (by norm_num)
  have h1_le_34 : (1 : ℝ) ≤ (b : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hb1 (by norm_num)
  have h18_le_34 : (b : ℝ) ^ ((1 : ℝ) / 8) ≤ (b : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have h14_le_34 : (b : ℝ) ^ ((1 : ℝ) / 4) ≤ (b : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  have h18_sq : ((b : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (b : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]
    norm_num
  have h14_12 : (b : ℝ) ^ ((1 : ℝ) / 4) * (b : ℝ) ^ ((1 : ℝ) / 2) = (b : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hbpos]
    norm_num
  have hell_le : ((Nat.log 2 b + 1 : ℕ) : ℝ) ≤ 3 * (b : ℝ) ^ ((1 : ℝ) / 8) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 b) ≤ (b : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_nat : (Nat.log 2 b : ℝ) * Real.log 2 ≤ Real.log (b : ℝ) := by
      have := Real.log_le_log (by positivity) h2pow
      rwa [Real.log_pow] at this
    have hnat_le : (Nat.log 2 b : ℝ) ≤ 2 * Real.log (b : ℝ) := by nlinarith
    push_cast
    linarith
  have hell_sq : (((Nat.log 2 b + 1 : ℕ) : ℝ)) ^ 2 ≤ 9 * (b : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      (((Nat.log 2 b + 1 : ℕ) : ℝ)) ^ 2 ≤ (3 * (b : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hell_le 2
      _ = 9 * ((b : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := by ring
      _ = 9 * (b : ℝ) ^ ((1 : ℝ) / 4) := by rw [h18_sq]
  have hsqrt_le : (Nat.sqrt b : ℝ) ≤ (b : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq1 : (Nat.sqrt b : ℝ) ^ 2 ≤ (b : ℝ) := by
      simpa [sq] using (show ((Nat.sqrt b * Nat.sqrt b : ℕ) : ℝ) ≤ (b : ℝ) by
        exact_mod_cast Nat.sqrt_le b)
    have hsq2 : ((b : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (b : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbpos.le]
      norm_num
    nlinarith [Real.rpow_nonneg hbpos.le ((1 : ℝ) / 2)]
  have hprod_le : (((Nat.log 2 b + 1 : ℕ) : ℝ)) ^ 2 * (Nat.sqrt b : ℝ) ≤
      9 * (b : ℝ) ^ ((3 : ℝ) / 4) := by
    calc
      (((Nat.log 2 b + 1 : ℕ) : ℝ)) ^ 2 * (Nat.sqrt b : ℝ)
          ≤ (9 * (b : ℝ) ^ ((1 : ℝ) / 4)) * (b : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul hell_sq hsqrt_le (by positivity) (by positivity)
      _ = 9 * ((b : ℝ) ^ ((1 : ℝ) / 4) * (b : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = 9 * (b : ℝ) ^ ((3 : ℝ) / 4) := by rw [h14_12]
  have hfinal : ((2 + k * (Nat.log 2 b + 1) + (Nat.log 2 b + 1) +
      20 * k * (Nat.log 2 b + 1) ^ 2 * (k * Nat.sqrt b + 1) : ℕ) : ℝ) ≤ (b : ℝ) := by
    set ℓr : ℝ := ((Nat.log 2 b + 1 : ℕ) : ℝ)
    have h1 : ((2 + k * (Nat.log 2 b + 1) + (Nat.log 2 b + 1) +
        20 * k * (Nat.log 2 b + 1) ^ 2 * (k * Nat.sqrt b + 1) : ℕ) : ℝ) =
        2 + ((k : ℝ) + 1) * ℓr + 20 * (k : ℝ) * ℓr ^ 2 +
          20 * (k : ℝ) ^ 2 * (ℓr ^ 2 * (Nat.sqrt b : ℝ)) := by
      dsimp only [ℓr]
      push_cast
      ring
    rw [h1]
    have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2 : 2 + ((k : ℝ) + 1) * ℓr + 20 * (k : ℝ) * ℓr ^ 2 +
        20 * (k : ℝ) ^ 2 * (ℓr ^ 2 * (Nat.sqrt b : ℝ)) ≤ Kcoeff * (b : ℝ) ^ ((3 : ℝ) / 4) := by
      have ht1 : (2 : ℝ) ≤ 2 * (b : ℝ) ^ ((3 : ℝ) / 4) := by linarith
      have ht2 : ((k : ℝ) + 1) * ℓr ≤ 3 * ((k : ℝ) + 1) * (b : ℝ) ^ ((3 : ℝ) / 4) := by
        have : ℓr ≤ 3 * (b : ℝ) ^ ((3 : ℝ) / 4) := by linarith
        nlinarith
      have ht3 : 20 * (k : ℝ) * ℓr ^ 2 ≤ 180 * (k : ℝ) * (b : ℝ) ^ ((3 : ℝ) / 4) := by
        have : ℓr ^ 2 ≤ 9 * (b : ℝ) ^ ((3 : ℝ) / 4) := by linarith
        nlinarith
      have ht4 : 20 * (k : ℝ) ^ 2 * (ℓr ^ 2 * (Nat.sqrt b : ℝ)) ≤
          180 * (k : ℝ) ^ 2 * (b : ℝ) ^ ((3 : ℝ) / 4) := by
        nlinarith
      have hKeq : Kcoeff = 2 + 3 * ((k : ℝ) + 1) + 180 * (k : ℝ) + 180 * (k : ℝ) ^ 2 := by
        dsimp only [Kcoeff]
        push_cast
        ring
      rw [hKeq]
      linarith
    linarith
  exact_mod_cast hfinal

/-! ### Part 6: Modular Bonferroni assembly and main theorem -/

private lemma bonferroni_hit_bound (Y h m : ℕ) (T F P₀ : Finset ℕ)
    (hTcard : T.card = h)
    (hP₀_props : ∀ r ∈ P₀, r.Prime ∧ 2 < r ∧ ∀ t ∈ T, t < r)
    (hF_sub_Y : F ⊆ range Y)
    (hF_zero_hits : ∀ q ∈ F, ∀ r ∈ P₀, ¬ hitPrime h T r q) :
    (F.card : ℝ) ≤
      (Y : ℝ) * (∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * elemSymm P₀ (fun r => (h : ℝ) / r) j) +
        ∑ j ∈ range (2 * m + 1), (P₀.card.choose j : ℝ) * (h : ℝ) ^ j := by
  classical
  let α : ℕ → ℝ := fun r => (h : ℝ) / (r : ℝ)
  have hzero : ∀ q ∈ F, (P₀.filter (fun r => hitPrime h T r q)).card = 0 := by
    intro q hq
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun r hr => hF_zero_hits q hq r hr
  have hbonf1 : (F.card : ℝ) ≤
      ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j *
        ∑ A' ∈ P₀.powersetCard j,
          (((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ) := by
    have h1 : (F.card : ℝ) ≤
        ∑ q ∈ range Y, (if (P₀.filter (fun r => hitPrime h T r q)).card = 0 then (1 : ℝ) else 0) := by
      have hcardF : (F.card : ℝ) = ∑ _q ∈ F, (1 : ℝ) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
      rw [hcardF]
      calc
        ∑ _q ∈ F, (1 : ℝ) =
            ∑ q ∈ F, (if (P₀.filter (fun r => hitPrime h T r q)).card = 0 then (1 : ℝ) else 0) :=
              sum_congr rfl fun q hq => by rw [if_pos (hzero q hq)]
        _ ≤ ∑ q ∈ range Y,
            (if (P₀.filter (fun r => hitPrime h T r q)).card = 0 then (1 : ℝ) else 0) :=
              sum_le_sum_of_subset_of_nonneg hF_sub_Y fun q _ _ => by split_ifs <;> norm_num
    have h2 : ∑ q ∈ range Y, (if (P₀.filter (fun r => hitPrime h T r q)).card = 0 then (1 : ℝ) else 0) ≤
        ∑ q ∈ range Y, ∑ j ∈ range (2 * m + 1),
          (-1 : ℝ) ^ j * (((P₀.filter (fun r => hitPrime h T r q)).card.choose j : ℝ)) :=
      sum_le_sum fun q _ => bonferroni_lower _ m
    have h3 : ∑ q ∈ range Y, ∑ j ∈ range (2 * m + 1),
          (-1 : ℝ) ^ j * (((P₀.filter (fun r => hitPrime h T r q)).card.choose j : ℝ)) =
        ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j *
          ∑ A' ∈ P₀.powersetCard j,
            (((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← mul_sum]
      congr 1
      have hchoose : ∀ q ∈ range Y,
          ((P₀.filter (fun r => hitPrime h T r q)).card.choose j : ℝ) =
            ∑ A' ∈ P₀.powersetCard j, (if ∀ r ∈ A', hitPrime h T r q then (1 : ℝ) else 0) := by
        intro q _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have hfilt : (P₀.powersetCard j).filter (fun A' => ∀ r ∈ A', hitPrime h T r q) =
            (P₀.filter (fun r => hitPrime h T r q)).powersetCard j := by
          ext A'
          simp only [mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨⟨hsub, hcard⟩, hhit⟩
            exact ⟨fun r hr => mem_filter.mpr ⟨hsub hr, hhit r hr⟩, hcard⟩
          · rintro ⟨hsub, hcard⟩
            exact ⟨⟨fun r hr => (mem_filter.mp (hsub hr)).1, hcard⟩,
              fun r hr => (mem_filter.mp (hsub hr)).2⟩
        rw [hfilt, card_powersetCard]
      rw [sum_congr rfl hchoose, sum_comm]
      refine sum_congr rfl fun A' _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hdiff :
      |((∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j *
          ∑ A' ∈ P₀.powersetCard j,
            (((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ)) -
        (Y : ℝ) * (∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * elemSymm P₀ α j))| ≤
        ∑ j ∈ range (2 * m + 1), (P₀.card.choose j : ℝ) * (h : ℝ) ^ j := by
    have hrew :
        (∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j *
          ∑ A' ∈ P₀.powersetCard j,
            (((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ)) -
        (Y : ℝ) * (∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j * elemSymm P₀ α j) =
        ∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j *
          ∑ A' ∈ P₀.powersetCard j,
            ((((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ) -
              (Y : ℝ) * ∏ r ∈ A', α r) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold elemSymm
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun A' _ => by ring
    rw [hrew]
    calc
      |∑ j ∈ range (2 * m + 1), (-1 : ℝ) ^ j *
          ∑ A' ∈ P₀.powersetCard j,
            ((((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ) -
              (Y : ℝ) * ∏ r ∈ A', α r)|
          ≤ ∑ j ∈ range (2 * m + 1),
              |(-1 : ℝ) ^ j *
                ∑ A' ∈ P₀.powersetCard j,
                  ((((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ) -
                    (Y : ℝ) * ∏ r ∈ A', α r)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range (2 * m + 1), (P₀.card.choose j : ℝ) * (h : ℝ) ^ j := by
            refine sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            calc
              |∑ A' ∈ P₀.powersetCard j,
                  ((((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ) -
                    (Y : ℝ) * ∏ r ∈ A', α r)|
                  ≤ ∑ A' ∈ P₀.powersetCard j,
                      |(((range Y).filter (fun q => ∀ r ∈ A', hitPrime h T r q)).card : ℝ) -
                        (Y : ℝ) * ∏ r ∈ A', α r| := abs_sum_le_sum_abs _ _
              _ ≤ ∑ _A' ∈ P₀.powersetCard j, (h : ℝ) ^ j := by
                    refine sum_le_sum fun A' hA' => ?_
                    rcases mem_powersetCard.mp hA' with ⟨hA'sub, hA'card⟩
                    have hcrt := card_hit_all_approx Y h T A' (fun r hr => hP₀_props r (hA'sub hr))
                    rw [hTcard, hA'card] at hcrt
                    simpa [α] using hcrt
              _ = (P₀.card.choose j : ℝ) * (h : ℝ) ^ j := by
                    rw [sum_const, card_powersetCard, nsmul_eq_mul]
  linarith [(abs_le.mp hdiff).2]

private lemma main_term_bound (b k ℓ : ℕ) (P₀ : Finset ℕ) (α : ℕ → ℝ)
    (hk : 1 ≤ k) (hb4 : 4 ≤ b) (hbk4 : 4 ≤ b ^ k) (hℓ_pos : 0 < ℓ) (hb_lt_2ℓ : b < 2 ^ ℓ)
    (hα : ∀ r ∈ P₀, 0 ≤ α r ∧ α r ≤ 1)
    (hS_lo : 2 * (k : ℝ) * (ℓ : ℝ) ≤ ∑ r ∈ P₀, α r)
    (hS_hi : ∑ r ∈ P₀, α r ≤ 2 * (k : ℝ) * (ℓ : ℝ) + 1) :
    ∑ j ∈ range (2 * (10 * k * ℓ) + 1), (-1 : ℝ) ^ j * elemSymm P₀ α j ≤
      1 / (2 * (b : ℝ) ^ k) := by
  let S : ℝ := ∑ r ∈ P₀, α r
  let m : ℕ := 10 * k * ℓ
  have hbe := bonferroni_elemSymm P₀ α hα m
  have hbk4_r : (4 : ℝ) ≤ (b : ℝ) ^ k := by exact_mod_cast hbk4
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := by linarith
  have hprod_le : (∏ r ∈ P₀, (1 - α r)) ≤ 1 / (4 * (b : ℝ) ^ k) := by
    have h1 : (∏ r ∈ P₀, (1 - α r)) ≤ Real.exp (-S) := by
      calc
        ∏ r ∈ P₀, (1 - α r) ≤ ∏ r ∈ P₀, Real.exp (-α r) := by
          refine prod_le_prod (fun r hr => sub_nonneg.mpr (hα r hr).2)
            fun r _ => by linarith [Real.add_one_le_exp (-α r)]
        _ = Real.exp (∑ r ∈ P₀, -α r) := (Real.exp_sum P₀ (fun r => -α r)).symm
        _ = Real.exp (-S) := by rw [sum_neg_distrib]
    have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hlogb_lt : Real.log (b : ℝ) < (ℓ : ℝ) := by
      have hlt : (b : ℝ) < (2 : ℝ) ^ ℓ := by exact_mod_cast hb_lt_2ℓ
      have hlog2_lt1 : Real.log 2 < 1 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have := Real.log_lt_log (by norm_num) h2e
        rwa [Real.log_exp] at this
      calc
        Real.log (b : ℝ) < Real.log ((2 : ℝ) ^ ℓ) := Real.log_lt_log hb_pos_r hlt
        _ = (ℓ : ℝ) * Real.log 2 := Real.log_pow 2 ℓ
        _ < (ℓ : ℝ) * 1 := by gcongr
        _ = (ℓ : ℝ) := mul_one _
    have hexp_le : Real.exp (-S) ≤ ((b : ℝ) ^ k)⁻¹ ^ 2 := by
      have h2 : -S ≤ -2 * (k : ℝ) * Real.log (b : ℝ) := by
        have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      calc
        Real.exp (-S) ≤ Real.exp (-2 * (k : ℝ) * Real.log (b : ℝ)) := Real.exp_le_exp.mpr h2
        _ = (Real.exp (-(k : ℝ) * Real.log (b : ℝ))) ^ 2 := by
              rw [← Real.exp_nat_mul]
              congr 1
              ring
        _ = ((b : ℝ) ^ k)⁻¹ ^ 2 := by
              congr 1
              rw [neg_mul, Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hb_pos_r k)]
    have hinv_le : ((b : ℝ) ^ k)⁻¹ ^ 2 ≤ 1 / (4 * (b : ℝ) ^ k) := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) (by nlinarith)
    linarith
  have helem_le : elemSymm P₀ α (2 * m + 1) ≤ 1 / (4 * (b : ℝ) ^ k) := by
    let K : ℕ := 2 * m + 1
    have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
    have hfac := factorial_mul_elemSymm_le P₀ α (fun r hr => (hα r hr).1) K
    have hfac_lb := pow_div_three_le_factorial K
    have hS_le : S ≤ 3 * (k : ℝ) * (ℓ : ℝ) := by
      have hkl1 : (1 : ℝ) ≤ (k : ℝ) * (ℓ : ℝ) := by
        have : 1 ≤ k * ℓ := Nat.mul_pos hk hℓ_pos
        exact_mod_cast this
      linarith
    have hratio : 3 * S / (K : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hKpos]
      have hKeq : (K : ℝ) = 20 * (k : ℝ) * (ℓ : ℝ) + 1 := by
        dsimp only [K, m]
        push_cast
        ring
      linarith
    have hS0 : 0 ≤ S := sum_nonneg fun r hr => (hα r hr).1
    have he1 : elemSymm P₀ α K ≤ (1 / 2 : ℝ) ^ K := by
      have hKfac_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
      have hdiv : elemSymm P₀ α K ≤ S ^ K / (K.factorial : ℝ) :=
        (le_div_iff₀' hKfac_pos).mpr hfac
      have hpow_pos : (0 : ℝ) < ((K : ℝ) / 3) ^ K := by positivity
      calc
        elemSymm P₀ α K ≤ S ^ K / (K.factorial : ℝ) := hdiv
        _ ≤ S ^ K / ((K : ℝ) / 3) ^ K :=
              div_le_div_of_nonneg_left (pow_nonneg hS0 K) hpow_pos hfac_lb
        _ = (3 * S / (K : ℝ)) ^ K := by
              rw [← div_pow]
              congr 1
              field_simp
        _ ≤ (1 / 2 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) hratio K
    have hK_ge : 2 * k * ℓ ≤ K := by
      dsimp only [K, m]
      nlinarith
    have hhalf_le : (1 / 2 : ℝ) ^ K ≤ 1 / (4 * (b : ℝ) ^ k) := by
      have h1 : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ (2 * k * ℓ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_ge
      have hbk_lt : (b : ℝ) ^ k < (2 : ℝ) ^ (k * ℓ) := by
        have : b ^ k < (2 ^ ℓ) ^ k := Nat.pow_lt_pow_left hb_lt_2ℓ (by omega)
        rw [← pow_mul, mul_comm] at this
        exact_mod_cast this
      have h2 : (1 / 2 : ℝ) ^ (2 * k * ℓ) ≤ 1 / (4 * (b : ℝ) ^ k) := by
        rw [one_div_pow, one_div, one_div]
        refine inv_anti₀ (by positivity) ?_
        have hsq : (2 : ℝ) ^ (2 * k * ℓ) = ((2 : ℝ) ^ (k * ℓ)) ^ 2 := by
          rw [← pow_mul]
          congr 1
          ring
        rw [hsq]
        nlinarith
      linarith
    linarith
  dsimp only [m] at hbe helem_le
  have hsum_half : 1 / (4 * (b : ℝ) ^ k) + 1 / (4 * (b : ℝ) ^ k) = 1 / (2 * (b : ℝ) ^ k) := by
    field_simp [hbk_pos.ne']
    ring
  linarith

private lemma error_term_bound (b k ℓ h c : ℕ)
    (_hk : 1 ≤ k) (hb4 : 4 ≤ b) (hh_pos : 0 < h) (hc_pos : 0 < c) (hb_h : h ≤ b)
    (hb_lt_2ℓ : b < 2 ^ ℓ) (hℓ_pos : 0 < ℓ)
    (hc_le : c ≤ b ^ (k * Nat.sqrt b))
    (hE_le : 2 + k * ℓ + ℓ + 20 * k * ℓ ^ 2 * (k * Nat.sqrt b + 1) ≤ b) :
    ∑ j ∈ range (2 * (10 * k * ℓ) + 1), (c.choose j : ℝ) * (h : ℝ) ^ j ≤
      (2 ^ b : ℝ) / (4 * (b : ℝ) ^ k) := by
  let m : ℕ := 10 * k * ℓ
  have h2m1_le_b : 2 * m + 1 ≤ b := by
    have h2 : ℓ ≤ ℓ ^ 2 := Nat.le_self_pow (by omega) ℓ
    have h3 : 20 * k * ℓ ≤ 20 * k * ℓ ^ 2 := Nat.mul_le_mul_left (20 * k) h2
    have h4 : 20 * k * ℓ ^ 2 ≤ 20 * k * ℓ ^ 2 * (k * Nat.sqrt b + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h5 : 2 * m = 20 * k * ℓ := by dsimp only [m]; ring
    omega
  have hnat_err :
      4 * b ^ k * ∑ j ∈ range (2 * m + 1), c.choose j * h ^ j ≤ 2 ^ b := by
    have hsum_le : ∑ j ∈ range (2 * m + 1), c.choose j * h ^ j ≤
        (2 * m + 1) * (c * h) ^ (2 * m) := by
      calc
        ∑ j ∈ range (2 * m + 1), c.choose j * h ^ j
            ≤ ∑ _j ∈ range (2 * m + 1), (c * h) ^ (2 * m) := by
              refine sum_le_sum fun j hj => ?_
              have hjle : j ≤ 2 * m := Nat.lt_succ_iff.mp (mem_range.mp hj)
              have hch : c.choose j ≤ c ^ j := by
                rw [Nat.choose_eq_descFactorial_div_factorial]
                exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow c j)
              calc
                c.choose j * h ^ j ≤ c ^ j * h ^ j := Nat.mul_le_mul_right _ hch
                _ = (c * h) ^ j := (mul_pow c h j).symm
                _ ≤ (c * h) ^ (2 * m) :=
                      Nat.pow_le_pow_right (Nat.mul_pos hc_pos hh_pos) hjle
        _ = (2 * m + 1) * (c * h) ^ (2 * m) := by
              rw [sum_const, card_range, smul_eq_mul]
    have hbase_le : c * h ≤ 2 ^ (ℓ * (k * Nat.sqrt b + 1)) := by
      calc
        c * h ≤ b ^ (k * Nat.sqrt b) * b := Nat.mul_le_mul hc_le hb_h
        _ = b ^ (k * Nat.sqrt b + 1) := (pow_succ b _).symm
        _ ≤ (2 ^ ℓ) ^ (k * Nat.sqrt b + 1) := Nat.pow_le_pow_left hb_lt_2ℓ.le _
        _ = 2 ^ (ℓ * (k * Nat.sqrt b + 1)) := (pow_mul 2 ℓ _).symm
    have hpow_le : (c * h) ^ (2 * m) ≤ 2 ^ (20 * k * ℓ ^ 2 * (k * Nat.sqrt b + 1)) := by
      calc
        (c * h) ^ (2 * m) ≤ (2 ^ (ℓ * (k * Nat.sqrt b + 1))) ^ (2 * m) :=
              Nat.pow_le_pow_left hbase_le (2 * m)
        _ = 2 ^ (ℓ * (k * Nat.sqrt b + 1) * (2 * m)) := (pow_mul 2 _ _).symm
        _ = 2 ^ (20 * k * ℓ ^ 2 * (k * Nat.sqrt b + 1)) := by
              congr 1
              dsimp only [m]
              ring
    have hbk_le : b ^ k ≤ 2 ^ (k * ℓ) := by
      calc
        b ^ k ≤ (2 ^ ℓ) ^ k := Nat.pow_le_pow_left hb_lt_2ℓ.le k
        _ = 2 ^ (k * ℓ) := by rw [← pow_mul, mul_comm]
    have h2m1_le : 2 * m + 1 ≤ 2 ^ ℓ := h2m1_le_b.trans hb_lt_2ℓ.le
    calc
      4 * b ^ k * ∑ j ∈ range (2 * m + 1), c.choose j * h ^ j
          ≤ 2 ^ 2 * 2 ^ (k * ℓ) * (2 ^ ℓ * 2 ^ (20 * k * ℓ ^ 2 * (k * Nat.sqrt b + 1))) := by
            have h1 := Nat.mul_le_mul h2m1_le hpow_le
            have h2 := hsum_le.trans h1
            have h3 : 4 * b ^ k ≤ 2 ^ 2 * 2 ^ (k * ℓ) := Nat.mul_le_mul_left 4 hbk_le
            exact Nat.mul_le_mul h3 h2
      _ = 2 ^ (2 + k * ℓ + ℓ + 20 * k * ℓ ^ 2 * (k * Nat.sqrt b + 1)) := by
            rw [← pow_add, ← pow_add, ← pow_add]
            congr 1
            omega
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hE_le
  have hbk_pos_r : (0 : ℝ) < (b : ℝ) ^ k := by exact_mod_cast pow_pos (by omega : 0 < b) k
  rw [le_div_iff₀' (by positivity : (0 : ℝ) < 4 * (b : ℝ) ^ k)]
  exact_mod_cast hnat_err

theorem main_proof : OMA.R_oeis_a379652_R1.H2 := by
  classical
  intro p k hp hp2 hk
  have : Fact p.Prime := ⟨hp⟩
  let A : ℕ := 240 * p * (p - 1)
  have hA2 : 2 ≤ A := by
    dsimp only [A]
    have : 2 ≤ p - 1 := by omega
    nlinarith
  let dA : ℕ := Nat.log 2 A + 1
  have hdA_pos : 0 < dA := Nat.succ_pos _
  have hA_lt_pow : A < 2 ^ dA := Nat.lt_pow_succ_log_self (by omega : 1 < 2) A
  let h : ℕ := 16 * k * A * dA
  have hh_pos : 0 < h := by
    dsimp only [h]
    positivity
  let a : ZMod p := (((p - 1) / 2 : ℕ) : ZMod p)
  have hp_odd : 2 * ((p - 1) / 2) + 1 = p := by
    have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    omega
  have ha_unit : IsUnit a := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hdvd : p ∣ (p - 1) / 2 := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hpos : 0 < (p - 1) / 2 := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have ha_dvd : ∀ r : ℕ, (r : ZMod p) = a → p ∣ 2 * r + 1 := by
    intro r hr
    refine (ZMod.natCast_eq_zero_iff (2 * r + 1) p).mp ?_
    push_cast
    rw [hr]
    dsimp only [a]
    have h1 : (2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p) + 1 =
        ((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p) := by push_cast; rfl
    rw [h1, hp_odd, ZMod.natCast_self]
  obtain ⟨X₀, hX₀3, hmulti⟩ := ap_prime_multiblock_lower_bound p hp hp2 a ha_unit
  obtain ⟨M_err, hM_err⟩ := eventually_error_exp_le k
  let M : ℕ := max (max M_err (A ^ 4)) (max (max X₀ (2 * h + 1)) (max 4 h))
  refine ⟨h, M, hh_pos, fun b hb T hTcard hTlt F hF => ?_⟩
  have hb_err : M_err ≤ b := ((le_max_left _ _).trans (le_max_left _ _)).trans hb
  have hb_A4 : A ^ 4 ≤ b := ((le_max_right _ _).trans (le_max_left _ _)).trans hb
  have hb_X0 : X₀ ≤ b := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hb
  have hb_2h : 2 * h + 1 ≤ b := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hb
  have hb_4 : 4 ≤ b := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hb
  have hb_h : h ≤ b := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hb
  have hbk_ge_b : b ≤ b ^ k := Nat.le_self_pow (by omega : k ≠ 0) b
  have hbk_X0 : X₀ ≤ b ^ k := hb_X0.trans hbk_ge_b
  have hbk_2h : 2 * h + 1 ≤ b ^ k := hb_2h.trans hbk_ge_b
  have hbk_4 : 4 ≤ b ^ k := hb_4.trans hbk_ge_b
  let ℓ : ℕ := Nat.log 2 b + 1
  have hℓ_pos : 0 < ℓ := Nat.succ_pos _
  have hb_lt_2ℓ : b < 2 ^ ℓ := Nat.lt_pow_succ_log_self (by omega : 1 < 2) b
  let N : ℕ := Nat.log A (Nat.sqrt b)
  have hsqrt_ge : A ^ 2 ≤ Nat.sqrt b := by
    rw [Nat.le_sqrt]
    have : A ^ 2 * A ^ 2 = A ^ 4 := by ring
    omega
  have hN_ge2 : 2 ≤ N := Nat.le_log_of_pow_le (by omega : 1 < A) hsqrt_ge
  have hℓ_le_N : ℓ ≤ 4 * dA * N := by
    have h1 : Nat.sqrt b < A ^ (N + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < A) (Nat.sqrt b)
    have h2 : b < (A ^ (N + 1)) ^ 2 := by
      have hsq : b < (Nat.sqrt b + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt b
      exact lt_of_lt_of_le hsq (Nat.pow_le_pow_left h1 2)
    have h3 : 2 ^ (Nat.log 2 b) ≤ b := Nat.pow_log_le_self 2 (by omega)
    have h4 : (A ^ (N + 1)) ^ 2 < 2 ^ (2 * dA * (N + 1)) := by
      have hA_pow : A ^ (2 * (N + 1)) < (2 ^ dA) ^ (2 * (N + 1)) :=
        Nat.pow_lt_pow_left hA_lt_pow (by omega)
      calc
        (A ^ (N + 1)) ^ 2 = A ^ (2 * (N + 1)) := by rw [← pow_mul, mul_comm]
        _ < (2 ^ dA) ^ (2 * (N + 1)) := hA_pow
        _ = 2 ^ (2 * dA * (N + 1)) := by rw [← pow_mul]; congr 1; ring
    have h5 : 2 ^ (Nat.log 2 b) < 2 ^ (2 * dA * (N + 1)) := lt_of_le_of_lt h3 (lt_trans h2 h4)
    have h6 : Nat.log 2 b < 2 * dA * (N + 1) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h5
    dsimp only [ℓ]
    have : N + 1 ≤ 2 * N := by omega
    nlinarith
  let X : ℕ := b ^ k
  let U : ℕ := X ^ (A ^ N)
  let P_all : Finset ℕ := (Finset.Ioc X U).filter (fun r : ℕ => r.Prime ∧ (r : ZMod p) = a)
  let α : ℕ → ℝ := fun r => (h : ℝ) / (r : ℝ)
  have hα_Pall : ∀ r ∈ P_all, 0 ≤ α r ∧ α r ≤ 1 := by
    intro r hr
    rcases mem_filter.mp hr with ⟨hrIoc, hrp, _⟩
    have hrgt : X < r := (mem_Ioc.mp hrIoc).1
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hrp.pos
    refine ⟨by positivity, ?_⟩
    dsimp only [α]
    rw [div_le_one hrpos]
    exact_mod_cast (show h ≤ r by omega)
  have hsum_Pall : (2 * k * ℓ : ℝ) ≤ ∑ r ∈ P_all, α r := by
    have hraw := hmulti X N hbk_X0
    have hmul : (h : ℝ) * ((3 * (N : ℝ)) / (A : ℝ)) ≤ ∑ r ∈ P_all, α r := by
      have heq : ∑ r ∈ P_all, α r = (h : ℝ) * ∑ r ∈ P_all, (1 : ℝ) / (r : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => by dsimp only [α]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hraw (Nat.cast_nonneg h)
    have hApos_r : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
    have hcoeff : (2 * k * ℓ : ℝ) ≤ (h : ℝ) * ((3 * (N : ℝ)) / (A : ℝ)) := by
      have hheq : (h : ℝ) * ((3 * (N : ℝ)) / (A : ℝ)) = 48 * (k : ℝ) * (dA : ℝ) * (N : ℝ) := by
        dsimp only [h]
        push_cast
        field_simp [hApos_r.ne']
        ring
      rw [hheq]
      have hℓr : (ℓ : ℝ) ≤ 4 * (dA : ℝ) * (N : ℝ) := by exact_mod_cast hℓ_le_N
      have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  obtain ⟨P₀, hP₀sub, hS_lo, hS_hi⟩ :=
    exists_subset_sum_between P_all α hα_Pall (2 * (k : ℝ) * (ℓ : ℝ)) (by positivity) hsum_Pall
  have hP₀_card_pos : 0 < P₀.card := by
    rw [Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hS0 : ∑ r ∈ P₀, α r = 0 := by simp [hemp]
    have hpos : (0 : ℝ) < 2 * (k : ℝ) * (ℓ : ℝ) := by positivity
    linarith
  have hP₀_props : ∀ r ∈ P₀, r.Prime ∧ 2 < r ∧ ∀ t ∈ T, t < r := by
    intro r hr
    rcases mem_filter.mp (hP₀sub hr) with ⟨hrIoc, hrp, _⟩
    have hrgt : b ^ k < r := (mem_Ioc.mp hrIoc).1
    refine ⟨hrp, by omega, fun t ht => lt_trans (hTlt t ht) hrgt⟩
  have hP₀_card_le : P₀.card ≤ b ^ (k * Nat.sqrt b) := by
    have h1 : P₀.card ≤ U := by
      calc
        P₀.card ≤ P_all.card := card_le_card hP₀sub
        _ ≤ (Finset.Ioc X U).card := card_filter_le _ _
        _ = U - X := Nat.card_Ioc X U
        _ ≤ U := Nat.sub_le U X
    have h2 : U ≤ b ^ (k * Nat.sqrt b) := by
      dsimp only [U, X]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left k (Nat.pow_log_le_self A (Nat.sqrt_pos.mpr (by omega)).ne'))
    exact h1.trans h2
  have hF_sub_Y : F ⊆ range (2 ^ b + 1) := by
    intro q hq
    rw [mem_range]
    have := (hF q hq).1
    omega
  have hF_zero_hits : ∀ q ∈ F, ∀ r ∈ P₀, ¬ hitPrime h T r q := by
    intro q hq r hr hhit
    rcases hhit with ⟨t, ht, hdvd⟩
    rcases mem_filter.mp (hP₀sub hr) with ⟨hrIoc, hrp, hra⟩
    have hrgt : b ^ k < r := (mem_Ioc.mp hrIoc).1
    exact (hF q hq).2 t ht r hrp hrgt (ha_dvd r hra) hdvd
  have hbonf := bonferroni_hit_bound (2 ^ b + 1) h (10 * k * ℓ) T F P₀
    hTcard hP₀_props hF_sub_Y hF_zero_hits
  have hmain := main_term_bound b k ℓ P₀ α hk hb_4 hbk_4 hℓ_pos hb_lt_2ℓ
    (fun r hr => hα_Pall r (hP₀sub hr)) hS_lo hS_hi
  have herr := error_term_bound b k ℓ h P₀.card hk hb_4 hh_pos hP₀_card_pos hb_h
    hb_lt_2ℓ hℓ_pos hP₀_card_le (hM_err b hb_err)
  have hbk_pos_r : (0 : ℝ) < (b : ℝ) ^ k := by exact_mod_cast pow_pos (by omega : 0 < b) k
  have hY_nonneg : (0 : ℝ) ≤ ((2 ^ b + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hF_le_r : (F.card : ℝ) ≤
      ((2 ^ b + 1 : ℕ) : ℝ) / (2 * (b : ℝ) ^ k) + (2 ^ b : ℝ) / (4 * (b : ℝ) ^ k) := by
    have h1 : ((2 ^ b + 1 : ℕ) : ℝ) *
        (∑ j ∈ range (2 * (10 * k * ℓ) + 1), (-1 : ℝ) ^ j * elemSymm P₀ α j) ≤
        ((2 ^ b + 1 : ℕ) : ℝ) / (2 * (b : ℝ) ^ k) := by
      calc
        ((2 ^ b + 1 : ℕ) : ℝ) *
            (∑ j ∈ range (2 * (10 * k * ℓ) + 1), (-1 : ℝ) ^ j * elemSymm P₀ α j)
            ≤ ((2 ^ b + 1 : ℕ) : ℝ) * (1 / (2 * (b : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_left hmain hY_nonneg
        _ = ((2 ^ b + 1 : ℕ) : ℝ) / (2 * (b : ℝ) ^ k) := by ring
    linarith
  have hmul_bk : (b : ℝ) ^ k * (F.card : ℝ) ≤ (2 : ℝ) ^ b := by
    have h1 := mul_le_mul_of_nonneg_left hF_le_r hbk_pos_r.le
    have h2 : (b : ℝ) ^ k *
        (((2 ^ b + 1 : ℕ) : ℝ) / (2 * (b : ℝ) ^ k) + (2 ^ b : ℝ) / (4 * (b : ℝ) ^ k)) =
        (3 / 4 : ℝ) * (2 : ℝ) ^ b + 1 / 2 := by
      push_cast
      field_simp [hbk_pos_r.ne']
      ring
    have h2b_ge : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
      have : 2 ≤ 2 ^ b := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    linarith
  exact_mod_cast hmul_bk

end OeisA379652H2

theorem OMA.solution : OMA.R_oeis_a379652_R1.H2 := OeisA379652H2.main_proof
