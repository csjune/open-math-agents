import OMAStatements.S_mo_66390
import Mathlib.Data.Nat.Pairing

-- Problem: Is this observation about the Borel Hierarchy trivial?
-- Upstream: formal-conjectures statements/mo-66390.lean:0 (declaration OMA.S_mo_66390.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_66390

open Set
open OMA.S_mo_66390

private def finInter {α : Type*} (F : ℕ → Set α) : ℕ → Set α
  | 0 => univ
  | m + 1 => finInter F m ∩ F m

private def finUnion {α : Type*} (F : ℕ → Set α) : ℕ → Set α
  | 0 => ∅
  | m + 1 => finUnion F m ∪ F m

private lemma isSigma_empty_univ {α : Type*} [TopologicalSpace α] :
    ∀ k, IsSigma k (∅ : Set α) ∧ IsSigma k (univ : Set α)
  | 0 => ⟨isOpen_empty, isOpen_univ⟩
  | k + 1 => by
      have ih := isSigma_empty_univ (α := α) k
      refine ⟨⟨fun _ => ∅, fun _ => ?_, by simp⟩,
              ⟨fun _ => univ, fun _ => ?_, by ext x; simp⟩⟩
      · simpa only [compl_empty] using ih.2
      · simpa only [compl_univ] using ih.1

private lemma isSigma_union_inter {α : Type*} [TopologicalSpace α] :
    ∀ k,
      (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∪ t)) ∧
      (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∩ t))
  | 0 => ⟨fun _ _ hs ht => hs.union ht, fun _ _ hs ht => hs.inter ht⟩
  | k + 1 => by
      have ih := isSigma_union_inter (α := α) k
      refine ⟨?_, ?_⟩
      · intro s t ⟨A, hA, hs⟩ ⟨B, hB, ht⟩
        refine ⟨fun n => if n % 2 = 0 then A (n / 2) else B (n / 2), ?_, ?_⟩
        · intro n
          dsimp only
          split_ifs
          · exact hA _
          · exact hB _
        · rw [hs, ht]
          ext x
          simp only [mem_union, mem_iUnion]
          constructor
          · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
            · refine ⟨2 * i, ?_⟩
              have hm : (2 * i) % 2 = 0 := by omega
              have hd : (2 * i) / 2 = i := by omega
              simpa only [hm, ↓reduceIte, hd] using hi
            · refine ⟨2 * j + 1, ?_⟩
              have hm : (2 * j + 1) % 2 ≠ 0 := by omega
              have hd : (2 * j + 1) / 2 = j := by omega
              simpa only [hm, ↓reduceIte, hd] using hj
          · rintro ⟨n, hn⟩
            by_cases h : n % 2 = 0
            · exact Or.inl ⟨n / 2, by simpa only [h, ↓reduceIte] using hn⟩
            · exact Or.inr ⟨n / 2, by simpa only [h, ↓reduceIte] using hn⟩
      · intro s t ⟨A, hA, hs⟩ ⟨B, hB, ht⟩
        refine ⟨fun n => A (Nat.unpair n).1 ∩ B (Nat.unpair n).2, ?_, ?_⟩
        · intro n
          dsimp only
          rw [compl_inter]
          exact ih.1 _ _ (hA _) (hB _)
        · rw [hs, ht]
          ext x
          simp only [mem_inter_iff, mem_iUnion]
          constructor
          · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
            exact ⟨Nat.pair i j, by simpa only [Nat.unpair_pair] using And.intro hi hj⟩
          · rintro ⟨n, h1, h2⟩
            exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

private lemma isDelta_empty {α : Type*} [TopologicalSpace α] (n : ℕ) :
    IsDelta n (∅ : Set α) :=
  ⟨(isSigma_empty_univ (n - 1)).1, by simpa only [compl_empty] using (isSigma_empty_univ (n - 1)).2⟩

private lemma isDelta_univ {α : Type*} [TopologicalSpace α] (n : ℕ) :
    IsDelta n (univ : Set α) :=
  ⟨(isSigma_empty_univ (n - 1)).2, by simpa only [compl_univ] using (isSigma_empty_univ (n - 1)).1⟩

private lemma isDelta_union {α : Type*} [TopologicalSpace α] (n : ℕ) {s t : Set α}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∪ t) :=
  ⟨(isSigma_union_inter (n - 1)).1 s t hs.1 ht.1, by
    rw [compl_union]
    exact (isSigma_union_inter (n - 1)).2 sᶜ tᶜ hs.2 ht.2⟩

private lemma isDelta_inter {α : Type*} [TopologicalSpace α] (n : ℕ) {s t : Set α}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∩ t) :=
  ⟨(isSigma_union_inter (n - 1)).2 s t hs.1 ht.1, by
    rw [compl_inter]
    exact (isSigma_union_inter (n - 1)).1 sᶜ tᶜ hs.2 ht.2⟩

private lemma mem_finInter {α : Type*} (F : ℕ → Set α) (x : α) :
    ∀ m, x ∈ finInter F m ↔ ∀ i < m, x ∈ F i
  | 0 => by simp [finInter]
  | m + 1 => by
      simp only [finInter, mem_inter_iff, mem_finInter F x m]
      constructor
      · intro ⟨h1, h2⟩ i hi
        by_cases him : i < m
        · exact h1 i him
        · have heq : i = m := by omega
          simpa only [heq] using h2
      · intro h
        exact ⟨fun i hi => h i (by omega), h m (by omega)⟩

private lemma mem_finUnion {α : Type*} (F : ℕ → Set α) (x : α) :
    ∀ m, x ∈ finUnion F m ↔ ∃ i < m, x ∈ F i
  | 0 => by simp [finUnion]
  | m + 1 => by
      simp only [finUnion, mem_union, mem_finUnion F x m]
      constructor
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, by omega, hx⟩
        · exact ⟨m, by omega, hx⟩
      · rintro ⟨i, hi, hx⟩
        by_cases him : i < m
        · exact Or.inl ⟨i, him, hx⟩
        · have heq : i = m := by omega
          exact Or.inr (by simpa only [← heq] using hx)

private lemma isDelta_finInter {α : Type*} [TopologicalSpace α] (n : ℕ) (F : ℕ → Set α)
    (hF : ∀ i, IsDelta n (F i)) : ∀ m, IsDelta n (finInter F m)
  | 0 => isDelta_univ n
  | m + 1 => isDelta_inter n (isDelta_finInter n F hF m) (hF m)

private lemma isDelta_finUnion {α : Type*} [TopologicalSpace α] (n : ℕ) (F : ℕ → Set α)
    (hF : ∀ i, IsDelta n (F i)) : ∀ m, IsDelta n (finUnion F m)
  | 0 => isDelta_empty n
  | m + 1 => isDelta_union n (isDelta_finUnion n F hF m) (hF m)

private lemma exists_bound_lt (P : ℕ → ℕ → Prop) :
    ∀ k, (∀ i < k, ∃ j, P i j) → ∃ M, ∀ i < k, ∃ j < M, P i j
  | 0, _ => ⟨0, fun _ hi => by omega⟩
  | k + 1, h => by
      obtain ⟨M, hM⟩ := exists_bound_lt P k (fun i hi => h i (by omega))
      obtain ⟨j, hj⟩ := h k (by omega)
      refine ⟨max M (j + 1), fun i hi => ?_⟩
      by_cases hik : i < k
      · obtain ⟨j', hj', hp⟩ := hM i hik
        exact ⟨j', by omega, hp⟩
      · have heq : i = k := by omega
        subst heq
        exact ⟨j, by omega, hj⟩

end OMA.P_mo_66390

theorem OMA.solution : type_of% @OMA.S_mo_66390.main := by
  intro n _ S X Y hX hY hSX hSY
  let C : ℕ → Set (ℕ → ℕ) := fun m =>
    OMA.P_mo_66390.finUnion (fun i =>
      OMA.P_mo_66390.finInter (fun j => X i j) m ∩
      OMA.P_mo_66390.finInter (fun k => OMA.P_mo_66390.finUnion (fun j => Y k j) m) i) m
  have hC_delta : ∀ m, OMA.S_mo_66390.IsDelta n (C m) := fun m =>
    OMA.P_mo_66390.isDelta_finUnion n _ (fun i =>
      OMA.P_mo_66390.isDelta_inter n
        (OMA.P_mo_66390.isDelta_finInter n _ (fun j => hX i j) m)
        (OMA.P_mo_66390.isDelta_finInter n _ (fun k =>
          OMA.P_mo_66390.isDelta_finUnion n _ (fun j => hY k j) m) i)) m
  have hmem : ∀ x m, x ∈ C m ↔
      ∃ i < m, (∀ j < m, x ∈ X i j) ∧ (∀ k < i, ∃ j < m, x ∈ Y k j) := by
    intro x m
    simp only [C, OMA.P_mo_66390.mem_finUnion, Set.mem_inter_iff, OMA.P_mo_66390.mem_finInter]
  have h_in : ∀ x, x ∈ S → ∃ M, ∀ m ≥ M, x ∈ C m := by
    intro x hx
    have hxX : ∃ i, ∀ j, x ∈ X i j := by
      rw [hSX] at hx
      simpa only [Set.mem_iUnion, Set.mem_iInter] using hx
    have hxY : ∀ k, ∃ j, x ∈ Y k j := by
      rw [hSY] at hx
      simpa only [Set.mem_iInter, Set.mem_iUnion] using hx
    obtain ⟨i0, hi0⟩ := hxX
    obtain ⟨M0, hM0⟩ := OMA.P_mo_66390.exists_bound_lt (fun k j => x ∈ Y k j) i0 (fun k _ => hxY k)
    refine ⟨max (i0 + 1) M0, fun m hm => ?_⟩
    rw [hmem]
    refine ⟨i0, by omega, fun j _ => hi0 j, fun k hk => ?_⟩
    obtain ⟨j, hj, hxj⟩ := hM0 k hk
    exact ⟨j, by omega, hxj⟩
  have h_out : ∀ x, x ∉ S → ∃ M, ∀ m ≥ M, x ∉ C m := by
    intro x hx
    have hxY : ∃ k, ∀ j, x ∉ Y k j := by
      rw [hSY] at hx
      simpa only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] using hx
    have hxX : ∀ i, ∃ j, x ∉ X i j := by
      rw [hSX] at hx
      simpa only [Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall] using hx
    obtain ⟨k0, hk0⟩ := hxY
    obtain ⟨M0, hM0⟩ := OMA.P_mo_66390.exists_bound_lt (fun i j => x ∉ X i j) (k0 + 1)
      (fun i _ => hxX i)
    refine ⟨M0, fun m hm hxm => ?_⟩
    rw [hmem] at hxm
    obtain ⟨i, _, h1, h2⟩ := hxm
    by_cases hik : i ≤ k0
    · obtain ⟨j, hj, hxj⟩ := hM0 i (by omega)
      exact hxj (h1 j (by omega))
    · obtain ⟨j, _, hxj⟩ := h2 k0 (by omega)
      exact hk0 j hxj
  refine ⟨fun i j => C (i + j), fun i j => hC_delta (i + j), ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      obtain ⟨M, hM⟩ := h_in x hx
      exact ⟨M, fun j => hM (M + j) (by omega)⟩
    · rintro ⟨i, hi⟩
      by_contra hx
      obtain ⟨M, hM⟩ := h_out x hx
      exact hM (i + M) (by omega) (hi M)
  · ext x
    simp only [Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hx i
      obtain ⟨M, hM⟩ := h_in x hx
      exact ⟨M, hM (i + M) (by omega)⟩
    · intro h
      by_contra hx
      obtain ⟨M, hM⟩ := h_out x hx
      obtain ⟨j, hj⟩ := h M
      exact hM (M + j) (by omega) hj
