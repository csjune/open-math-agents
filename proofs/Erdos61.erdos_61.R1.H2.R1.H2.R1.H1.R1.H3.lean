import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos61.erdos_61.R1.H2.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos61.erdos_61.R1.H2.R1.H2.R1.H1.R1
-- Credit: @csjune

/-!
# Erdős–Hajnal Property for the Bull Graph

Proves `OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H1_R1.H3`: there exists `k : ℕ` such that every
bull-free graph on `n` vertices (for sufficiently large `n`) has a clique or independent set of size
at least `n ^ (1 / (k + 1))`.

The proof follows the iterative sparsification method of Nguyen, Scott, and Seymour (2023),
specialized to strictly bull-free graphs:
1. `paw` and `pawᶜ` are viral with exponent `d = 17` (from `K₂` via two single-vertex joins).
2. Rödl's theorem for bull-free graphs at a fixed density threshold `ε₀ = 4⁻¹⁰`, proved via
   Mathlib's `szemeredi_regularity`, a 5-vertex induced bull embedding lemma, and 3-color Ramsey.
3. For strictly bull-free sparse hosts, the leaf lemma and blockade growth yield either a
   low-`paw` subset or a completely anticomplete (or completely complete) blockade.
4. Iterative sparsification yields the Bull Dichotomy: either a polynomial-sized homogeneous set
   via greedy independent set/clique, or a completely complete/anticomplete polynomial blockade.
5. Strong induction on `s + t` converts the Bull Dichotomy into the polynomial Ramsey bound
   `M₀ * (2 * s * t) ^ (2 * b * d) ≤ n → s ≤ α(G) ∨ t ≤ ω(G)`.
-/

open SimpleGraph Finset Filter
open scoped BigOperators

namespace OMA.BullEH

/- ## Hoisted definitions -/

/-- The 5-vertex bull graph (triangle `0-1-2` with pendant edges `0-3` and `1-4`). -/
private def bullGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v : Fin 5 =>
    (u.val, v.val) ∈ ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)} : Finset (ℕ × ℕ))

/-- Computable adjacency matrix of `bullGraph`. -/
private def bullAdjB (i j : Fin 5) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 1 && (b == 2 || b == 4))

/-- Self-complementarity involution of `bullGraph`: `0 ↔ 3`, `1 ↔ 4`, `2 ↔ 2`. -/
private def bullSwap : Equiv.Perm (Fin 5) where
  toFun := ![3, 4, 2, 1, 0]
  invFun := ![4, 3, 2, 0, 1]
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide

/-- `G` has no induced copy of `bullGraph` inside `U`. -/
private def BullFreeOn {V : Type} (G : SimpleGraph V) (U : Finset V) : Prop :=
  ¬ ∃ g : Fin 5 ↪ V, (∀ i, g i ∈ U) ∧ bullGraph = G.comap g

/-- Adding a universal vertex `0` to a graph on `Fin m`. -/
private def joinOne {m : ℕ} (H : SimpleGraph (Fin m)) : SimpleGraph (Fin (m + 1)) where
  Adj i j :=
    (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) ∨
      ∃ (a b : Fin m), i = a.succ ∧ j = b.succ ∧ H.Adj a b
  symm := ⟨fun i j h => by
    rcases h with ⟨rfl, hj⟩ | ⟨rfl, hi⟩ | ⟨a, b, rfl, rfl, hab⟩
    · exact Or.inr (Or.inl ⟨rfl, hj⟩)
    · exact Or.inl ⟨rfl, hi⟩
    · exact Or.inr (Or.inr ⟨b, a, rfl, rfl, hab.symm⟩)⟩
  loopless := ⟨fun i h => by
    rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨a, b, ha, hb, hab⟩
    · exact hi rfl
    · exact hi rfl
    · have : a = b := Fin.succ_injective _ (ha.symm.trans hb)
      exact hab.ne this⟩

/-- The 4-vertex paw graph `K₁ + (K₂ ∪ K₁)` with edges `0-1, 0-2, 0-3, 2-3`. -/
private def pawGraph : SimpleGraph (Fin 4) :=
  joinOne ((joinOne (⊥ : SimpleGraph (Fin 2)))ᶜ)

/-- Finset of labeled induced copies of `H` in `G[U]`. -/
private noncomputable def indCopies {m : ℕ} (H : SimpleGraph (Fin m)) {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) : Finset (Fin m → V) :=
  open scoped Classical in
  (Fintype.piFinset fun _ : Fin m => U).filter fun f =>
    Function.Injective f ∧ ∀ i j, H.Adj i j ↔ G.Adj (f i) (f j)

/-- Number of labeled induced copies of `H` in `G[U]`. -/
private noncomputable def indCount {m : ℕ} (H : SimpleGraph (Fin m)) {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) : ℕ :=
  (indCopies H G U).card

/-- Every vertex in `U` has at most `ε * |U|` neighbors in `U`. -/
private def IsSparseOn {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (ε : ℝ) :
    Prop :=
  open scoped Classical in
  ∀ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) ≤ ε * U.card

/-- Either `G[U]` or `Gᶜ[U]` has maximum degree at most `ε * |U|`. -/
private def IsRestricted {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (ε : ℝ) :
    Prop :=
  IsSparseOn G U ε ∨ IsSparseOn Gᶜ U ε

/-- `H` is viral with integer exponent `d`. -/
private def IsViral {m : ℕ} (H : SimpleGraph (Fin m)) (d : ℕ) : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
    ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
      (indCount H G U : ℝ) ≤ (ε ^ d * U.card) ^ m →
      ∃ S ⊆ U, (ε ^ d * U.card : ℝ) ≤ S.card ∧ IsRestricted G S ε

/-- A completely anticomplete or completely complete `(k, w)`-blockade inside `U`. -/
private def PureBlockade {V : Type} (G : SimpleGraph V) (U : Finset V) (k : ℕ) (w : ℝ) : Prop :=
  ∃ B : Fin k → Finset V,
    (∀ i, B i ⊆ U) ∧
    (∀ i, w ≤ (B i).card) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ((∀ i j, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, ¬ G.Adj u v) ∨
     (∀ i j, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, G.Adj u v))

/-- `G[U]` contains an independent set of size at least `s`. -/
private def HasIndep {V : Type} (G : SimpleGraph V) (U : Finset V) (s : ℕ) : Prop :=
  ∃ I ⊆ U, s ≤ I.card ∧ G.IsIndepSet (I : Set V)

/-- `G[U]` contains a clique of size at least `t`. -/
private def HasClique {V : Type} (G : SimpleGraph V) (U : Finset V) (t : ℕ) : Prop :=
  ∃ K ⊆ U, t ≤ K.card ∧ G.IsClique (K : Set V)

/-- Erdős–Szekeres 2-color Ramsey upper bound. -/
private def ramsey2 (s t : ℕ) : ℕ :=
  (s + t - 2).choose (s - 1)

/- ## Part 1: Basic graph utilities, greedy independent set, and Ramsey bounds -/

private lemma bullGraph_adj_iff (i j : Fin 5) :
    bullGraph.Adj i j ↔ bullAdjB i j = true := by
  fin_cases i <;> fin_cases j <;>
    simp [bullGraph, SimpleGraph.fromRel_adj, bullAdjB]

private lemma bullSwap_adj (i j : Fin 5) :
    bullGraph.Adj i j ↔ bullGraphᶜ.Adj (bullSwap i) (bullSwap j) := by
  simp only [SimpleGraph.compl_adj, bullGraph_adj_iff]
  fin_cases i <;> fin_cases j <;> decide

open scoped Classical

private lemma bullFreeOn_mono {V : Type} {G : SimpleGraph V} {U₁ U₂ : Finset V}
    (h : BullFreeOn G U₂) (hsub : U₁ ⊆ U₂) : BullFreeOn G U₁ :=
  fun ⟨g, hgU, hcomap⟩ => h ⟨g, fun i => hsub (hgU i), hcomap⟩

private lemma bullFreeOn_compl {V : Type} {G : SimpleGraph V} {U : Finset V}
    (h : BullFreeOn G U) : BullFreeOn Gᶜ U := by
  rintro ⟨g, hgU, hcomap⟩
  apply h
  refine ⟨bullSwap.toEmbedding.trans g, fun i => hgU (bullSwap i), ?_⟩
  ext i j
  change bullGraph.Adj i j ↔ G.Adj (g (bullSwap i)) (g (bullSwap j))
  rw [bullSwap_adj i j]
  have h1 : bullGraph.Adj (bullSwap i) (bullSwap j) ↔ Gᶜ.Adj (g (bullSwap i)) (g (bullSwap j)) :=
    iff_of_eq (congrArg (fun H : SimpleGraph (Fin 5) => H.Adj (bullSwap i) (bullSwap j)) hcomap)
  simp only [SimpleGraph.compl_adj] at h1 ⊢
  constructor
  · rintro ⟨hne, hna⟩
    have hgne : g (bullSwap i) ≠ g (bullSwap j) := g.injective.ne hne
    by_contra hng
    exact hna (h1.mpr ⟨hgne, hng⟩)
  · intro hadj
    refine ⟨fun heq => hadj.ne (congrArg g heq), fun hb => ?_⟩
    exact (h1.mp hb).2 hadj

private lemma isRestricted_compl {V : Type} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
    {ε : ℝ} : IsRestricted Gᶜ U ε ↔ IsRestricted G U ε := by
  simp only [IsRestricted, compl_compl, or_comm]

private lemma hasClique_iff_hasIndep_compl {V : Type} {G : SimpleGraph V} {U : Finset V}
    {t : ℕ} : HasClique G U t ↔ HasIndep Gᶜ U t := by
  constructor <;> rintro ⟨S, hSU, ht, hS⟩ <;> refine ⟨S, hSU, ht, ?_⟩
  · intro u hu v hv hne hadj
    exact hadj.2 (hS hu hv hne)
  · intro u hu v hv hne
    by_contra hna
    exact hS hu hv hne ⟨hne, hna⟩

private lemma hasIndep_compl_iff_hasClique {V : Type} {G : SimpleGraph V} {U : Finset V}
    {t : ℕ} : HasIndep Gᶜ U t ↔ HasClique G U t :=
  hasClique_iff_hasIndep_compl.symm

private lemma hasIndep_mono {V : Type} {G : SimpleGraph V} {U₁ U₂ : Finset V} {s : ℕ}
    (h : HasIndep G U₁ s) (hsub : U₁ ⊆ U₂) : HasIndep G U₂ s :=
  let ⟨I, hI, hs, hi⟩ := h; ⟨I, hI.trans hsub, hs, hi⟩

private lemma hasClique_mono {V : Type} {G : SimpleGraph V} {U₁ U₂ : Finset V} {t : ℕ}
    (h : HasClique G U₁ t) (hsub : U₁ ⊆ U₂) : HasClique G U₂ t :=
  let ⟨K, hK, ht, hk⟩ := h; ⟨K, hK.trans hsub, ht, hk⟩

private lemma pureBlockade_compl {V : Type} {G : SimpleGraph V} {U : Finset V} {k : ℕ} {w : ℝ}
    (h : PureBlockade Gᶜ U k w) : PureBlockade G U k w := by
  rcases h with ⟨B, hBU, hw, hdisj, hanti | hcomp⟩
  · refine ⟨B, hBU, hw, hdisj, Or.inr ?_⟩
    intro i j hij u hu v hv
    have huv : u ≠ v := fun heq => Finset.disjoint_left.mp (hdisj i j hij) hu (heq ▸ hv)
    by_contra hna
    exact hanti i j hij u hu v hv ⟨huv, hna⟩
  · refine ⟨B, hBU, hw, hdisj, Or.inl ?_⟩
    intro i j hij u hu v hv hadj
    exact (hcomp i j hij u hu v hv).2 hadj

/-- Greedy independent set bound: if every vertex in `U` has at most `D` neighbors in `U`,
then `U` has an independent set `I` with `(D + 1) * |I| ≥ |U|`. -/
private lemma greedy_indep {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (D : ℝ) (_hD : 0 ≤ D) :
    ∀ (U : Finset V), (∀ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) ≤ D) →
      ∃ I ⊆ U, G.IsIndepSet (I : Set V) ∧ (U.card : ℝ) ≤ (D + 1) * I.card := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h n ih =>
    intro hdeg
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, Subset.rfl, fun _ h => by simp at h, by rw [← hcard]; simp⟩
    · let R := U.filter fun w => w ≠ v ∧ ¬ G.Adj v w
      have hR_sub : R ⊆ U := filter_subset _ _
      have hR_lt : R.card < n := by
        rw [← hcard]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR_sub, fun heq => by
          have : v ∈ R := heq ▸ hv
          exact (mem_filter.mp this).2.1 rfl⟩)
      have hR_deg : ∀ w ∈ R, ((R.filter (G.Adj w)).card : ℝ) ≤ D := fun w hw =>
        le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hR_sub)))
          (hdeg w (hR_sub hw))
      obtain ⟨I, hIR, hIind, hIcard⟩ := ih R.card hR_lt R rfl hR_deg
      have hvI : v ∉ I := fun h => (mem_filter.mp (hIR h)).2.1 rfl
      refine ⟨insert v I, insert_subset hv (hIR.trans hR_sub), ?_, ?_⟩
      · intro x hx y hy hxy hadj
        simp only [mem_coe, mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact hxy rfl
        · exact (mem_filter.mp (hIR hy)).2.2 hadj
        · exact (mem_filter.mp (hIR hx)).2.2 hadj.symm
        · exact hIind hx hy hxy hadj
      · have hU_sub : U ⊆ insert v (U.filter (G.Adj v) ∪ R) := by
          intro w hw
          simp only [mem_insert, mem_union, mem_filter, R]
          by_cases hwv : w = v
          · exact Or.inl hwv
          · by_cases hadj : G.Adj v w
            · exact Or.inr (Or.inl ⟨hw, hadj⟩)
            · exact Or.inr (Or.inr ⟨hw, hwv, hadj⟩)
        have hU_le : U.card ≤ 1 + (U.filter (G.Adj v)).card + R.card := by
          calc U.card ≤ (insert v (U.filter (G.Adj v) ∪ R)).card := card_le_card hU_sub
            _ ≤ (U.filter (G.Adj v) ∪ R).card + 1 := card_insert_le _ _
            _ ≤ (U.filter (G.Adj v)).card + R.card + 1 := by
                have := card_union_le (U.filter (G.Adj v)) R; omega
            _ = 1 + (U.filter (G.Adj v)).card + R.card := by omega
        have hdegv : ((U.filter (G.Adj v)).card : ℝ) ≤ D := hdeg v hv
        have hU_real : (U.card : ℝ) ≤ 1 + ((U.filter (G.Adj v)).card : ℝ) + (R.card : ℝ) := by
          exact_mod_cast hU_le
        rw [← hcard, card_insert_of_notMem hvI, Nat.cast_add, Nat.cast_one]
        have hexp : (D + 1) * ((I.card : ℝ) + 1) = (D + 1) * (I.card : ℝ) + D + 1 := by ring
        linarith only [hU_real, hdegv, hIcard, hexp]

/-- Erdős–Szekeres 2-color Ramsey theorem on a finset `U`. -/
private lemma ramsey2_bound :
    ∀ (k s t : ℕ), s + t = k → 1 ≤ s → 1 ≤ t →
      ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
        ramsey2 s t ≤ U.card → HasIndep G U s ∨ HasClique G U t := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s t hst hs1 ht1 V _ G U hcard
    by_cases hs : s = 1
    · left
      have hpos : 0 < U.card := by
        subst hs; simp only [ramsey2, Nat.sub_self, Nat.choose_zero_right] at hcard; omega
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact ⟨{v}, singleton_subset_iff.mpr hv, by simp [hs], by simp [SimpleGraph.IsIndepSet]⟩
    · by_cases ht : t = 1
      · right
        have hpos : 0 < U.card := by
          subst ht
          have hch : ramsey2 s 1 = 1 := by
            simp only [ramsey2]
            rw [show s + 1 - 2 = s - 1 by omega, Nat.choose_self]
          omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        exact ⟨{v}, singleton_subset_iff.mpr hv, by simp [ht], by simp [SimpleGraph.IsClique]⟩
      · have hs2 : 2 ≤ s := by omega
        have ht2 : 2 ≤ t := by omega
        have hpos : 0 < U.card := by
          have hc : 0 < ramsey2 s t := Nat.choose_pos (by omega)
          omega
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        let N := U.filter fun w => G.Adj v w
        let M := U.filter fun w => w ≠ v ∧ ¬ G.Adj v w
        have hNM_disj : Disjoint N M := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
        have hNM_eq : N ∪ M = U.erase v := by
          ext w
          simp only [mem_union, mem_filter, mem_erase, N, M]
          constructor
          · rintro (⟨hw, hadj⟩ | ⟨hw, hne, _⟩)
            · exact ⟨hadj.ne.symm, hw⟩
            · exact ⟨hne, hw⟩
          · rintro ⟨hne, hw⟩
            by_cases hadj : G.Adj v w
            · exact Or.inl ⟨hw, hadj⟩
            · exact Or.inr ⟨hw, hne, hadj⟩
        have hsum : N.card + M.card = U.card - 1 := by
          rw [← card_union_of_disjoint hNM_disj, hNM_eq, card_erase_of_mem hv]
        have hpascal : ramsey2 (s - 1) t + ramsey2 s (t - 1) = ramsey2 s t := by
          simp only [ramsey2]
          have h1 : s - 1 + t - 2 = s + t - 3 := by omega
          have h2 : s + (t - 1) - 2 = s + t - 3 := by omega
          have h3 : s + t - 2 = (s + t - 3) + 1 := by omega
          have h4 : s - 1 = (s - 2) + 1 := by omega
          have h5 : s - 1 - 1 = s - 2 := by omega
          rw [h1, h2, h3, h5, h4, Nat.choose_succ_succ]
        by_cases hM : ramsey2 (s - 1) t ≤ M.card
        · rcases ih (k - 1) (by omega) (s - 1) t (by omega) (by omega) ht1 G M hM with
            ⟨I, hIM, hIc, hIind⟩ | hK
          · left
            have hvI : v ∉ I := fun h => (mem_filter.mp (hIM h)).2.1 rfl
            refine ⟨insert v I, insert_subset hv (hIM.trans (filter_subset _ _)), ?_, ?_⟩
            · rw [card_insert_of_notMem hvI]; omega
            · intro x hx y hy hxy hadj
              simp only [mem_coe, mem_insert] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact hxy rfl
              · exact (mem_filter.mp (hIM hy)).2.2 hadj
              · exact (mem_filter.mp (hIM hx)).2.2 hadj.symm
              · exact hIind hx hy hxy hadj
          · exact Or.inr (hasClique_mono hK (filter_subset _ _))
        · have hN : ramsey2 s (t - 1) ≤ N.card := by omega
          rcases ih (k - 1) (by omega) s (t - 1) (by omega) hs1 (by omega) G N hN with
            hI | ⟨K, hKN, hKc, hKcl⟩
          · exact Or.inl (hasIndep_mono hI (filter_subset _ _))
          · right
            have hvK : v ∉ K := fun h => (mem_filter.mp (hKN h)).2.ne rfl
            refine ⟨insert v K, insert_subset hv (hKN.trans (filter_subset _ _)), ?_, ?_⟩
            · rw [card_insert_of_notMem hvK]; omega
            · intro x hx y hy hxy
              simp only [mem_coe, mem_insert] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact (hxy rfl).elim
              · exact (mem_filter.mp (hKN hy)).2
              · exact (mem_filter.mp (hKN hx)).2.symm
              · exact hKcl hx hy hxy

/-- 3-color Ramsey on a finset `U`: any two disjoint symmetric relations `Blue`, `Red` yield a
`Blue`-clique of size `m`, a `Red`-clique of size `m`, or a `(neither)`-clique of size `5`. -/
private lemma ramsey3_5 {V : Type} [DecidableEq V] (m : ℕ) (hm : 1 ≤ m)
    (G_green G_blue : SimpleGraph V) (U : Finset V)
    (hcard : ramsey2 (ramsey2 m m) 5 ≤ U.card) :
    HasClique G_green U 5 ∨
      HasClique G_blue U m ∨
      HasIndep (G_green ⊔ G_blue) U m := by
  rcases ramsey2_bound (ramsey2 m m + 5) (ramsey2 m m) 5 rfl
      (Nat.choose_pos (by omega)) (by omega) G_green U hcard with
    ⟨W, hWU, hWcard, hWind⟩ | hG5
  · rcases ramsey2_bound (m + m) m m rfl hm hm G_blue W hWcard with
      ⟨I, hIW, hIc, hIind⟩ | hB
    · right; right
      refine ⟨I, hIW.trans hWU, hIc, ?_⟩
      intro u hu v hv hne hadj
      rcases hadj with hg | hb
      · exact hWind (hIW hu) (hIW hv) hne hg
      · exact hIind hu hv hne hb
    · exact Or.inr (Or.inl (hasClique_mono hB hWU))
  · exact Or.inl hG5

/- ## Part 2: `paw` and `pawᶜ` are viral with exponent `d = 17` -/

private lemma isViral_mono {m d₁ d₂ : ℕ} {H : SimpleGraph (Fin m)}
    (h : IsViral H d₁) (hd : d₁ ≤ d₂) : IsViral H d₂ := by
  intro ε hε0 hεhalf V _ G U hcnt
  have hpow : ε ^ d₂ ≤ ε ^ d₁ := pow_le_pow_of_le_one hε0.le (by linarith) hd
  have hcnt' : (indCount H G U : ℝ) ≤ (ε ^ d₁ * U.card) ^ m :=
    hcnt.trans (pow_le_pow_left₀ (by positivity) (by gcongr) m)
  obtain ⟨S, hSU, hScard, hSres⟩ := h ε hε0 hεhalf G U hcnt'
  exact ⟨S, hSU, le_trans (by gcongr) hScard, hSres⟩

private lemma indCount_compl {m : ℕ} (H : SimpleGraph (Fin m)) {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (U : Finset V) : indCount Hᶜ G U = indCount H Gᶜ U := by
  unfold indCount indCopies
  congr 1
  ext f
  simp only [mem_filter, Fintype.mem_piFinset]
  refine and_congr_right fun _ => and_congr_right fun hinj => ?_
  constructor <;> intro h i j
  · have := h i j
    simp only [SimpleGraph.compl_adj, hinj.ne_iff] at this ⊢
    by_cases hij : i = j
    · subst hij; simp
    · tauto
  · have := h i j
    simp only [SimpleGraph.compl_adj, hinj.ne_iff] at this ⊢
    by_cases hij : i = j
    · subst hij; simp
    · tauto

private lemma isViral_compl {m d : ℕ} {H : SimpleGraph (Fin m)}
    (h : IsViral H d) : IsViral Hᶜ d := by
  intro ε hε0 hεhalf V _ G U hcnt
  rw [indCount_compl] at hcnt
  obtain ⟨S, hSU, hScard, hSres⟩ := h ε hε0 hεhalf Gᶜ U hcnt
  exact ⟨S, hSU, hScard, isRestricted_compl.mp hSres⟩

private lemma indCount_top_two {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) :
    indCount (⊤ : SimpleGraph (Fin 2)) G U = ∑ v ∈ U, (U.filter (G.Adj v)).card := by
  unfold indCount indCopies
  rw [← card_sigma]
  refine Finset.card_bij
    (fun f _ => (⟨f 0, f 1⟩ : Σ _ : V, V))
    (fun f hf => ?_) (fun f₁ hf₁ f₂ hf₂ heq => ?_) (fun p hp => ?_)
  · simp only [mem_filter, Fintype.mem_piFinset, mem_sigma] at hf ⊢
    refine ⟨hf.1 0, hf.1 1, ?_⟩
    exact (hf.2.2 0 1).mp (by decide)
  · simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    ext i; fin_cases i
    · exact heq.1
    · exact heq.2
  · simp only [mem_sigma, mem_filter] at hp
    refine ⟨![p.1, p.2], ?_, rfl⟩
    simp only [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => by fin_cases i; exact hp.1; exact hp.2.1, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hp.2.2.ne hij).elim
      · exact (hp.2.2.ne hij.symm).elim
      · rfl
    · intro i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        SimpleGraph.top_adj, ne_eq, SimpleGraph.irrefl,
        Fin.zero_eta, Fin.mk_one]
      · exact iff_of_true (by decide) hp.2.2
      · exact iff_of_true (by decide) hp.2.2.symm

private lemma isViral_top_two : IsViral (⊤ : SimpleGraph (Fin 2)) 3 := by
  intro ε hε0 hεhalf V _ G U hcnt
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨∅, Subset.rfl, by simp, Or.inl (fun _ h => by simp at h)⟩
  have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hUne.card_pos
  rw [indCount_top_two] at hcnt
  let B := U.filter fun v => ε / 2 * U.card < ((U.filter (G.Adj v)).card : ℝ)
  have hBsum : (B.card : ℝ) * (ε / 2 * U.card) ≤ ∑ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) := by
    calc (B.card : ℝ) * (ε / 2 * U.card)
        = ∑ _ ∈ B, (ε / 2 * U.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ B, ((U.filter (G.Adj v)).card : ℝ) :=
          sum_le_sum fun v hv => (mem_filter.mp hv).2.le
      _ ≤ ∑ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hsum_le : ∑ v ∈ U, ((U.filter (G.Adj v)).card : ℝ) ≤ ε ^ 6 * (U.card : ℝ) ^ 2 := by
    calc ∑ v ∈ U, ((U.filter (G.Adj v)).card : ℝ)
        = ((∑ v ∈ U, (U.filter (G.Adj v)).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (ε ^ 3 * U.card) ^ 2 := hcnt
      _ = ε ^ 6 * (U.card : ℝ) ^ 2 := by ring
  have hB_le : (B.card : ℝ) ≤ (1 / 2 : ℝ) * U.card := by
    have h1 : (B.card : ℝ) * (ε / 2 * U.card) ≤ ε ^ 6 * (U.card : ℝ) ^ 2 := hBsum.trans hsum_le
    have h2 : ε ^ 5 ≤ 1 / 4 := by
      have : ε ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ hε0.le hεhalf.le 5
      linarith
    have h3 : ε ^ 6 * (U.card : ℝ) ^ 2 ≤ ((1 / 2 : ℝ) * U.card) * (ε / 2 * U.card) := by
      have : ε ^ 6 ≤ ε / 4 := by
        calc ε ^ 6 = ε * ε ^ 5 := by ring
          _ ≤ ε * (1 / 4) := by gcongr
          _ = ε / 4 := by ring
      nlinarith [sq_nonneg (U.card : ℝ)]
    have hpos : 0 < ε / 2 * U.card := by positivity
    nlinarith
  let S := U \ B
  have hSB_sub : B ⊆ U := filter_subset _ _
  have hScard : (1 / 2 : ℝ) * U.card ≤ S.card := by
    have hcard_eq : S.card + B.card = U.card := card_sdiff_add_card_eq_card hSB_sub
    have : (S.card : ℝ) + B.card = U.card := by exact_mod_cast hcard_eq
    linarith
  have hε3_le : ε ^ 3 ≤ 1 / 2 := by
    have : ε ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hε0.le hεhalf.le 3
    linarith
  refine ⟨S, sdiff_subset, by nlinarith, Or.inl ?_⟩
  intro v hv
  have hvU : v ∈ U := (mem_sdiff.mp hv).1
  have hvB : v ∉ B := (mem_sdiff.mp hv).2
  have hdegv : ((U.filter (G.Adj v)).card : ℝ) ≤ ε / 2 * U.card := by
    by_contra hlt
    push Not at hlt
    exact hvB (mem_filter.mpr ⟨hvU, hlt⟩)
  have hle : ((S.filter (G.Adj v)).card : ℝ) ≤ ((U.filter (G.Adj v)).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))
  nlinarith

private lemma isViral_joinOne {m d₂ : ℕ} {H₂ : SimpleGraph (Fin m)} (hH₂ : IsViral H₂ d₂) :
    IsViral (joinOne H₂) (d₂ + 7) := by
  intro ε hε0 hεhalf V _ G U hcnt
  by_contra hno
  push Not at hno
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact (hno ∅ Subset.rfl (by simp)).elim (Or.inl (fun _ h => by simp at h))
  have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hUne.card_pos
  have hε1 : ε ≤ 1 := by linarith
  -- Step 1: U has many edges because K₂ is viral with d = 3 ≤ d₂ + 7.
  have hK2_gt : (ε ^ 3 * U.card) ^ 2 < (indCount (⊤ : SimpleGraph (Fin 2)) G U : ℝ) := by
    by_contra hle
    push Not at hle
    obtain ⟨S, hSU, hSc, hSr⟩ := isViral_top_two ε hε0 hεhalf G U hle
    have hpow : ε ^ (d₂ + 7) ≤ ε ^ 3 := pow_le_pow_of_le_one hε0.le hε1 (by omega)
    exact hno S hSU (le_trans (by gcongr) hSc) hSr
  rw [indCount_top_two] at hK2_gt
  -- Step 2: Find many high-degree vertices T.
  let T := U.filter fun v => ε ^ 7 * U.card ≤ ((U.filter (G.Adj v)).card : ℝ)
  have hT_sub : T ⊆ U := filter_subset _ _
  have hsum_sdiff : ∑ v ∈ U \ T, ((U.filter (G.Adj v)).card : ℝ) ≤ ε ^ 7 * (U.card : ℝ) ^ 2 := by
    calc ∑ v ∈ U \ T, ((U.filter (G.Adj v)).card : ℝ)
        ≤ ∑ _ ∈ U \ T, (ε ^ 7 * U.card) := sum_le_sum fun v hv => by
          have hvU := (mem_sdiff.mp hv).1
          have hvT := (mem_sdiff.mp hv).2
          by_contra hgt; push Not at hgt
          exact hvT (mem_filter.mpr ⟨hvU, hgt.le⟩)
      _ = ((U \ T).card : ℝ) * (ε ^ 7 * U.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (U.card : ℝ) * (ε ^ 7 * U.card) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity)
      _ = ε ^ 7 * (U.card : ℝ) ^ 2 := by ring
  have hsum_split :
      ∑ v ∈ T, ((U.filter (G.Adj v)).card : ℝ) + ∑ v ∈ U \ T, ((U.filter (G.Adj v)).card : ℝ) =
      ((∑ v ∈ U, (U.filter (G.Adj v)).card : ℕ) : ℝ) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hT_sub]; push_cast; rfl
  have hT_sum_gt : ε ^ 7 * (U.card : ℝ) ^ 2 < ∑ v ∈ T, ((U.filter (G.Adj v)).card : ℝ) := by
    have hε6 : ε ^ 6 * (U.card : ℝ) ^ 2 = (ε ^ 3 * U.card) ^ 2 := by ring
    have hdiff : 2 * ε ^ 7 < ε ^ 6 := by
      calc 2 * ε ^ 7 = (2 * ε) * ε ^ 6 := by ring
        _ < 1 * ε ^ 6 := by gcongr; linarith
        _ = ε ^ 6 := one_mul _
    nlinarith [sq_nonneg (U.card : ℝ)]
  have hT_sum_le : ∑ v ∈ T, ((U.filter (G.Adj v)).card : ℝ) ≤ (T.card : ℝ) * U.card := by
    calc ∑ v ∈ T, ((U.filter (G.Adj v)).card : ℝ)
        ≤ ∑ _ ∈ T, (U.card : ℝ) := sum_le_sum fun v _ =>
          Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      _ = (T.card : ℝ) * U.card := by rw [sum_const, nsmul_eq_mul]
  have hT_card_gt : ε ^ 7 * U.card < T.card := by nlinarith
  -- Step 3: For each v ∈ T, N_U(v) has many copies of H₂.
  have hAv_gt : ∀ v ∈ T,
      (ε ^ (d₂ + 7) * U.card) ^ m < (indCount H₂ G (U.filter (G.Adj v)) : ℝ) := by
    intro v hv
    have hv_deg : ε ^ 7 * U.card ≤ ((U.filter (G.Adj v)).card : ℝ) := (mem_filter.mp hv).2
    have hpow_le : ε ^ (d₂ + 7) * U.card ≤ ε ^ d₂ * ((U.filter (G.Adj v)).card : ℝ) := by
      calc ε ^ (d₂ + 7) * U.card = ε ^ d₂ * (ε ^ 7 * U.card) := by rw [pow_add, mul_assoc]
        _ ≤ ε ^ d₂ * ((U.filter (G.Adj v)).card : ℝ) := by gcongr
    by_contra hle
    push Not at hle
    have hle' : (indCount H₂ G (U.filter (G.Adj v)) : ℝ) ≤
        (ε ^ d₂ * ((U.filter (G.Adj v)).card : ℝ)) ^ m :=
      hle.trans (pow_le_pow_left₀ (by positivity) hpow_le m)
    obtain ⟨S, hSA, hSc, hSr⟩ := hH₂ ε hε0 hεhalf G (U.filter (G.Adj v)) hle'
    exact hno S (hSA.trans (filter_subset _ _)) (hpow_le.trans hSc) hSr
  -- Step 4: Every (v ∈ T, f ∈ indCopies H₂ G (N_U(v))) gives a distinct copy of joinOne H₂ in U.
  have hjoin_ge :
      ∑ v ∈ T, indCount H₂ G (U.filter (G.Adj v)) ≤ indCount (joinOne H₂) G U := by
    unfold indCount
    rw [← card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => Fin.cons p.1 p.2) ?_ ?_
    · intro p hp
      rw [mem_coe, Finset.mem_sigma] at hp
      obtain ⟨hvT, hfc⟩ := hp
      simp only [mem_coe, indCopies, mem_filter, Fintype.mem_piFinset] at hfc ⊢
      rcases hfc with ⟨hfp, hfinj, hfadj⟩
      have hvU : p.1 ∈ U := hT_sub hvT
      refine ⟨fun i => Fin.cases hvU (fun j => (hfp j).1) i, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun _ => rfl) (fun j' hij => ?_) j
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact ((hfp j').2.ne hij).elim
        · refine Fin.cases (fun hij => ?_) (fun j' hij => ?_) j
          · simp only [Fin.cons_zero, Fin.cons_succ] at hij
            exact ((hfp i').2.ne hij.symm).elim
          · simp only [Fin.cons_succ] at hij
            exact congrArg Fin.succ (hfinj hij)
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Fin.cons_zero, SimpleGraph.irrefl]
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact iff_of_true (Or.inl ⟨rfl, Fin.succ_ne_zero j'⟩) (hfp j').2
        · refine Fin.cases ?_ (fun j' => ?_) j
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact iff_of_true (Or.inr (Or.inl ⟨rfl, Fin.succ_ne_zero i'⟩))
              (hfp i').2.symm
          · simp only [Fin.cons_succ]
            constructor
            · rintro (⟨h0, _⟩ | ⟨h0, _⟩ | ⟨a, b, ha, hb, hab⟩)
              · exact (Fin.succ_ne_zero i' h0).elim
              · exact (Fin.succ_ne_zero j' h0).elim
              · rw [← Fin.succ_injective _ ha, ← Fin.succ_injective _ hb] at hab
                exact (hfadj i' j').mp hab
            · intro hadj
              exact Or.inr (Or.inr ⟨i', j', rfl, rfl, (hfadj i' j').mpr hadj⟩)
    · intro p₁ _ p₂ _ heq
      have h0 : p₁.1 = p₂.1 := by simpa using congrFun heq 0
      cases p₁; cases p₂; dsimp at h0; subst h0
      congr 1
      ext i
      simpa using congrFun heq i.succ
  -- Step 5: Combine the bounds for a contradiction.
  have hjoin_gt : (ε ^ (d₂ + 7) * U.card) ^ (m + 1) < (indCount (joinOne H₂) G U : ℝ) := by
    have hTne : T.Nonempty := card_pos.mp (by
      have : (0 : ℝ) < T.card := lt_trans (by positivity) hT_card_gt
      exact_mod_cast this)
    have hsum_gt : (T.card : ℝ) * (ε ^ (d₂ + 7) * U.card) ^ m <
        ∑ v ∈ T, (indCount H₂ G (U.filter (G.Adj v)) : ℝ) := by
      calc (T.card : ℝ) * (ε ^ (d₂ + 7) * U.card) ^ m
          = ∑ _ ∈ T, (ε ^ (d₂ + 7) * U.card) ^ m := by rw [sum_const, nsmul_eq_mul]
        _ < ∑ v ∈ T, (indCount H₂ G (U.filter (G.Adj v)) : ℝ) :=
            sum_lt_sum_of_nonempty hTne hAv_gt
    have hcast : ∑ v ∈ T, (indCount H₂ G (U.filter (G.Adj v)) : ℝ) ≤
        (indCount (joinOne H₂) G U : ℝ) := by exact_mod_cast hjoin_ge
    have hpow_le : ε ^ (d₂ + 7) * U.card ≤ ε ^ 7 * U.card := by
      have : ε ^ (d₂ + 7) ≤ ε ^ 7 := pow_le_pow_of_le_one hε0.le hε1 (by omega)
      gcongr
    have hbase_le : (ε ^ (d₂ + 7) * U.card) ^ (m + 1) ≤
        (T.card : ℝ) * (ε ^ (d₂ + 7) * U.card) ^ m := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (hpow_le.trans hT_card_gt.le) (by positivity)
    linarith
  linarith

private lemma isViral_paw : IsViral pawGraph 17 := by
  have h1 : IsViral (⊥ : SimpleGraph (Fin 2)) 3 := by
    have := isViral_compl isViral_top_two
    simpa only [compl_top] using this
  exact isViral_joinOne (isViral_compl (isViral_joinOne h1))

private lemma isViral_paw_compl : IsViral pawGraphᶜ 17 :=
  isViral_compl isViral_paw

/- ## Part 3: Szemerédi Regularity → Rödl's Theorem for bull-free graphs -/

/-- In a `δ`-uniform pair `(A, B)` of disjoint nonempty finsets with edge density in `[η, 1 - η]`,
fewer than `δ * |A|` vertices in `A' ⊆ A` have fewer than `(η - δ) * |B'|` neighbors (or
non-neighbors) in a large subset `B' ⊆ B`. -/
private lemma regular_bad_lt {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {A B A' B' : Finset V} {δ η : ℝ}
    (_hdisj : Disjoint A B) (hApos : 0 < A.card) (hBpos : 0 < B.card)
    (hδ : 0 < δ) (hreg : G.IsUniform δ A B)
    (hdlo : η ≤ (G.edgeDensity A B : ℝ)) (hdhi : (G.edgeDensity A B : ℝ) ≤ 1 - η)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hB'card : (B.card : ℝ) * δ ≤ B'.card) (wantAdj : Bool) :
    ((A'.filter fun u =>
        ((B'.filter fun w => (G.Adj u w ↔ wantAdj = true)).card : ℝ) <
          (η - δ) * B'.card).card : ℝ) < (A.card : ℝ) * δ := by
  let Bad := A'.filter fun u =>
    ((B'.filter fun w => (G.Adj u w ↔ wantAdj = true)).card : ℝ) < (η - δ) * B'.card
  by_contra hge
  push Not at hge
  have hBad_sub : Bad ⊆ A := (filter_subset _ _).trans hA'
  have hBad_pos : (0 : ℝ) < Bad.card :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hApos) hδ) hge
  have hB'_pos : (0 : ℝ) < B'.card :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hBpos) hδ) hB'card
  have hBad_ne : Bad.Nonempty := card_pos.mp (by exact_mod_cast hBad_pos)
  have hunif : |(G.edgeDensity Bad B' : ℝ) - (G.edgeDensity A B : ℝ)| < δ := by
    have := hreg hBad_sub hB' hge hB'card
    simpa [Rat.cast_sub, Rat.cast_abs] using this
  have hinter_eq : (G.interedges Bad B').card =
      ∑ u ∈ Bad, (B'.filter (G.Adj u)).card := by
    rw [SimpleGraph.interedges, Rel.interedges]
    rw [← card_sigma]
    refine Finset.card_bij (fun p _ => (⟨p.1, p.2⟩ : Σ _ : V, V))
      (fun p hp => by
        simp only [mem_filter, mem_product, mem_sigma] at hp ⊢
        exact ⟨hp.1.1, hp.1.2, hp.2⟩)
      (fun p₁ _ p₂ _ h => by
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Prod.ext h.1 h.2)
      (fun p hp => by
        simp only [mem_sigma, mem_filter] at hp
        exact ⟨(p.1, p.2), mem_filter.mpr ⟨mem_product.mpr ⟨hp.1, hp.2.1⟩, hp.2.2⟩, rfl⟩)
  have hdens : (G.edgeDensity Bad B' : ℝ) =
      ((G.interedges Bad B').card : ℝ) / ((Bad.card : ℝ) * (B'.card : ℝ)) := by
    have hq := G.card_interedges_div_card Bad B'
    have hr : (((G.interedges Bad B').card : ℚ) / ((Bad.card : ℚ) * (B'.card : ℚ)) : ℝ) =
        (G.edgeDensity Bad B' : ℝ) := by exact_mod_cast hq
    simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hr.symm
  cases wantAdj
  · -- wantAdj = false: vertices in Bad have few non-neighbors, hence too many neighbors
    have hsum_gt : (Bad.card : ℝ) * ((1 - η + δ) * B'.card) < ((G.interedges Bad B').card : ℝ) := by
      rw [hinter_eq, Nat.cast_sum]
      calc (Bad.card : ℝ) * ((1 - η + δ) * B'.card)
          = ∑ _ ∈ Bad, ((1 - η + δ) * B'.card) := by rw [sum_const, nsmul_eq_mul]
        _ < ∑ u ∈ Bad, ((B'.filter (G.Adj u)).card : ℝ) :=
            sum_lt_sum_of_nonempty hBad_ne fun u hu => by
              have hbadu := (mem_filter.mp hu).2
              simp only [Bool.false_eq_true, iff_false] at hbadu
              have hsplit : (B'.filter (G.Adj u)).card + (B'.filter fun w => ¬ G.Adj u w).card =
                  B'.card := card_filter_add_card_filter_not _
              have hsplitR : ((B'.filter (G.Adj u)).card : ℝ) +
                  ((B'.filter fun w => ¬ G.Adj u w).card : ℝ) = B'.card := by
                exact_mod_cast hsplit
              linarith
    have hdens_gt : 1 - η + δ < (G.edgeDensity Bad B' : ℝ) := by
      rw [hdens, lt_div_iff₀ (mul_pos hBad_pos hB'_pos)]
      linarith
    have habs : (G.edgeDensity Bad B' : ℝ) - (G.edgeDensity A B : ℝ) < δ :=
      (abs_lt.mp hunif).2
    linarith
  · -- wantAdj = true: vertices in Bad have too few neighbors
    have hsum_lt : ((G.interedges Bad B').card : ℝ) < (Bad.card : ℝ) * ((η - δ) * B'.card) := by
      rw [hinter_eq, Nat.cast_sum]
      calc ∑ u ∈ Bad, ((B'.filter (G.Adj u)).card : ℝ)
          < ∑ _ ∈ Bad, ((η - δ) * B'.card) :=
            sum_lt_sum_of_nonempty hBad_ne fun u hu => by
              have hbadu := (mem_filter.mp hu).2
              simpa using hbadu
        _ = (Bad.card : ℝ) * ((η - δ) * B'.card) := by rw [sum_const, nsmul_eq_mul]
    have hdens_lt : (G.edgeDensity Bad B' : ℝ) < η - δ := by
      rw [hdens, div_lt_iff₀ (mul_pos hBad_pos hB'_pos)]
      linarith
    have habs : -δ < (G.edgeDensity Bad B' : ℝ) - (G.edgeDensity A B : ℝ) :=
      (abs_lt.mp hunif).1
    linarith

/-- Five pairwise disjoint nonempty `δ`-uniform parts with all pairwise densities in `[η, 1 - η]`
contain an induced bull whenever `4 * δ < (η / 2) ^ 3`. -/
private lemma bull_from_five_regular {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (P : Fin 5 → Finset V) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hδ_small : 4 * δ < (η / 2) ^ 3) (hδ_half : δ ≤ η / 2)
    (hne : ∀ i, 0 < (P i).card)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hreg : ∀ i j, i ≠ j → G.IsUniform δ (P i) (P j))
    (hdlo : ∀ i j, i ≠ j → η ≤ (G.edgeDensity (P i) (P j) : ℝ))
    (hdhi : ∀ i j, i ≠ j → (G.edgeDensity (P i) (P j) : ℝ) ≤ 1 - η) :
    ∃ g : Fin 5 ↪ V, (∀ i, g i ∈ P i) ∧ bullGraph = G.comap g := by
  have hη2_pos : 0 < η / 2 := by positivity
  have hη2_le : η / 2 ≤ η - δ := by linarith
  have hη2_le1 : η / 2 ≤ 1 := by
    have h01 := hdlo 0 1 (by decide)
    have h01' := hdhi 0 1 (by decide)
    linarith
  have hδ_lt_1 : δ < 1 := by
    have h1 : (η / 2) ^ 3 ≤ 1 := pow_le_one₀ hη2_pos.le hη2_le1
    linarith only [hδ_small, h1, hδ]
  have hη2_pow3_le1 : (η / 2) ^ 3 ≤ η / 2 := by
    calc (η / 2) ^ 3 = (η / 2) * (η / 2) ^ 2 := by ring
      _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hη2_pos.le hη2_le1) hη2_pos.le
      _ = η / 2 := mul_one _
  have hη2_pow3_le2 : (η / 2) ^ 3 ≤ (η / 2) ^ 2 := by
    calc (η / 2) ^ 3 = (η / 2) ^ 2 * (η / 2) := by ring
      _ ≤ (η / 2) ^ 2 * 1 := mul_le_mul_of_nonneg_left hη2_le1 (sq_nonneg _)
      _ = (η / 2) ^ 2 := mul_one _
  have hδ_le_p1 : δ ≤ η / 2 := hδ_half
  have hδ_le_p2 : δ ≤ (η / 2) ^ 2 := by linarith only [hδ_small, hη2_pow3_le2, hδ]
  have hδ_le_p3 : δ ≤ (η / 2) ^ 3 := by linarith only [hδ_small, hδ]
  -- Step 0: pick v0 ∈ P 0 good for P 1 (adj), P 2 (adj), P 3 (adj), P 4 (non-adj).
  let B01 := (P 0).filter fun u =>
    (((P 1).filter fun w => (G.Adj u w ↔ true = true)).card : ℝ) < (η - δ) * (P 1).card
  let B02 := (P 0).filter fun u =>
    (((P 2).filter fun w => (G.Adj u w ↔ true = true)).card : ℝ) < (η - δ) * (P 2).card
  let B03 := (P 0).filter fun u =>
    (((P 3).filter fun w => (G.Adj u w ↔ true = true)).card : ℝ) < (η - δ) * (P 3).card
  let B04 := (P 0).filter fun u =>
    (((P 4).filter fun w => (G.Adj u w ↔ false = true)).card : ℝ) < (η - δ) * (P 4).card
  have hB01 : (B01.card : ℝ) < (P 0).card * δ :=
    regular_bad_lt G (hdisj 0 1 (by decide)) (hne 0) (hne 1) hδ (hreg 0 1 (by decide))
      (hdlo 0 1 (by decide)) (hdhi 0 1 (by decide)) Subset.rfl Subset.rfl
      (by simpa using mul_le_mul_of_nonneg_left hδ_lt_1.le (Nat.cast_nonneg (α := ℝ) (P 1).card)) true
  have hB02 : (B02.card : ℝ) < (P 0).card * δ :=
    regular_bad_lt G (hdisj 0 2 (by decide)) (hne 0) (hne 2) hδ (hreg 0 2 (by decide))
      (hdlo 0 2 (by decide)) (hdhi 0 2 (by decide)) Subset.rfl Subset.rfl
      (by simpa using mul_le_mul_of_nonneg_left hδ_lt_1.le (Nat.cast_nonneg (α := ℝ) (P 2).card)) true
  have hB03 : (B03.card : ℝ) < (P 0).card * δ :=
    regular_bad_lt G (hdisj 0 3 (by decide)) (hne 0) (hne 3) hδ (hreg 0 3 (by decide))
      (hdlo 0 3 (by decide)) (hdhi 0 3 (by decide)) Subset.rfl Subset.rfl
      (by simpa using mul_le_mul_of_nonneg_left hδ_lt_1.le (Nat.cast_nonneg (α := ℝ) (P 3).card)) true
  have hB04 : (B04.card : ℝ) < (P 0).card * δ :=
    regular_bad_lt G (hdisj 0 4 (by decide)) (hne 0) (hne 4) hδ (hreg 0 4 (by decide))
      (hdlo 0 4 (by decide)) (hdhi 0 4 (by decide)) Subset.rfl Subset.rfl
      (by simpa using mul_le_mul_of_nonneg_left hδ_lt_1.le (Nat.cast_nonneg (α := ℝ) (P 4).card)) false
  have hv0_ex : ((P 0) \ (B01 ∪ B02 ∪ B03 ∪ B04)).Nonempty := by
    rw [← card_pos]
    have hU_le : ((B01 ∪ B02 ∪ B03 ∪ B04).card : ℝ) < (P 0).card := by
      have h1 : (B01 ∪ B02 ∪ B03 ∪ B04).card ≤ B01.card + B02.card + B03.card + B04.card := by
        calc (B01 ∪ B02 ∪ B03 ∪ B04).card
            ≤ (B01 ∪ B02 ∪ B03).card + B04.card := card_union_le _ _
          _ ≤ (B01 ∪ B02).card + B03.card + B04.card := Nat.add_le_add_right (card_union_le _ _) _
          _ ≤ B01.card + B02.card + B03.card + B04.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _
      have h1R : ((B01 ∪ B02 ∪ B03 ∪ B04).card : ℝ) ≤
          B01.card + B02.card + B03.card + B04.card := by exact_mod_cast h1
      have h4δ : 4 * δ < 1 := by
        have : (η / 2) ^ 3 ≤ 1 := pow_le_one₀ hη2_pos.le hη2_le1
        linarith only [hδ_small, this]
      have hm0 := mul_lt_mul_of_pos_left h4δ (Nat.cast_pos (α := ℝ).mpr (hne 0))
      linarith only [h1R, hB01, hB02, hB03, hB04, hm0]
    have hlt : (B01 ∪ B02 ∪ B03 ∪ B04).card < (P 0).card := by exact_mod_cast hU_le
    have hle : (P 0).card ≤ ((P 0) \ (B01 ∪ B02 ∪ B03 ∪ B04)).card +
        (B01 ∪ B02 ∪ B03 ∪ B04).card := card_le_card_sdiff_add_card
    omega
  obtain ⟨v0, hv0⟩ := hv0_ex
  have hv0P : v0 ∈ P 0 := (mem_sdiff.mp hv0).1
  have hv0_nb : v0 ∉ B01 ∧ v0 ∉ B02 ∧ v0 ∉ B03 ∧ v0 ∉ B04 := by
    have h := (mem_sdiff.mp hv0).2
    simp only [mem_union, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  let W11 := (P 1).filter (G.Adj v0)
  let W12 := (P 2).filter (G.Adj v0)
  let W13 := (P 3).filter (G.Adj v0)
  let W14 := (P 4).filter (fun w => ¬ G.Adj v0 w)
  have hW11 : (η / 2) * (P 1).card ≤ W11.card := by
    have h : ¬ ((W11.card : ℝ) < (η - δ) * (P 1).card) := fun hlt =>
      hv0_nb.1 (mem_filter.mpr ⟨hv0P, by simpa [W11] using hlt⟩)
    push Not at h
    exact le_trans (mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)) h
  have hW12 : (η / 2) * (P 2).card ≤ W12.card := by
    have h : ¬ ((W12.card : ℝ) < (η - δ) * (P 2).card) := fun hlt =>
      hv0_nb.2.1 (mem_filter.mpr ⟨hv0P, by simpa [W12] using hlt⟩)
    push Not at h
    exact le_trans (mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)) h
  have hW13 : (η / 2) * (P 3).card ≤ W13.card := by
    have h : ¬ ((W13.card : ℝ) < (η - δ) * (P 3).card) := fun hlt =>
      hv0_nb.2.2.1 (mem_filter.mpr ⟨hv0P, by simpa [W13] using hlt⟩)
    push Not at h
    exact le_trans (mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)) h
  have hW14 : (η / 2) * (P 4).card ≤ W14.card := by
    have h : ¬ ((W14.card : ℝ) < (η - δ) * (P 4).card) := fun hlt =>
      hv0_nb.2.2.2 (mem_filter.mpr ⟨hv0P, by simpa [W14] using hlt⟩)
    push Not at h
    exact le_trans (mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)) h
  -- Step 1: pick v1 ∈ W11 good for W12 (adj), W13 (non-adj), W14 (adj).
  let B12 := W11.filter fun u =>
    ((W12.filter fun w => (G.Adj u w ↔ true = true)).card : ℝ) < (η - δ) * W12.card
  let B13 := W11.filter fun u =>
    ((W13.filter fun w => (G.Adj u w ↔ false = true)).card : ℝ) < (η - δ) * W13.card
  let B14 := W11.filter fun u =>
    ((W14.filter fun w => (G.Adj u w ↔ true = true)).card : ℝ) < (η - δ) * W14.card
  have hB12 : (B12.card : ℝ) < (P 1).card * δ :=
    regular_bad_lt G (hdisj 1 2 (by decide)) (hne 1) (hne 2) hδ (hreg 1 2 (by decide))
      (hdlo 1 2 (by decide)) (hdhi 1 2 (by decide)) (filter_subset _ _) (filter_subset _ _)
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hδ_le_p1 (Nat.cast_nonneg _)) hW12) true
  have hB13 : (B13.card : ℝ) < (P 1).card * δ :=
    regular_bad_lt G (hdisj 1 3 (by decide)) (hne 1) (hne 3) hδ (hreg 1 3 (by decide))
      (hdlo 1 3 (by decide)) (hdhi 1 3 (by decide)) (filter_subset _ _) (filter_subset _ _)
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hδ_le_p1 (Nat.cast_nonneg _)) hW13) false
  have hB14 : (B14.card : ℝ) < (P 1).card * δ :=
    regular_bad_lt G (hdisj 1 4 (by decide)) (hne 1) (hne 4) hδ (hreg 1 4 (by decide))
      (hdlo 1 4 (by decide)) (hdhi 1 4 (by decide)) (filter_subset _ _) (filter_subset _ _)
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hδ_le_p1 (Nat.cast_nonneg _)) hW14) true
  have hv1_ex : (W11 \ (B12 ∪ B13 ∪ B14)).Nonempty := by
    rw [← card_pos]
    have hU_le : ((B12 ∪ B13 ∪ B14).card : ℝ) < W11.card := by
      have h1 : (B12 ∪ B13 ∪ B14).card ≤ B12.card + B13.card + B14.card := by
        calc (B12 ∪ B13 ∪ B14).card ≤ (B12 ∪ B13).card + B14.card := card_union_le _ _
          _ ≤ B12.card + B13.card + B14.card := Nat.add_le_add_right (card_union_le _ _) _
      have h1R : ((B12 ∪ B13 ∪ B14).card : ℝ) ≤ B12.card + B13.card + B14.card := by
        exact_mod_cast h1
      have h3δ : 3 * δ < η / 2 := by linarith only [hδ_small, hη2_pow3_le1, hδ]
      have hm1 := mul_lt_mul_of_pos_right h3δ (Nat.cast_pos (α := ℝ).mpr (hne 1))
      linarith only [h1R, hB12, hB13, hB14, hW11, hm1]
    have hlt : (B12 ∪ B13 ∪ B14).card < W11.card := by exact_mod_cast hU_le
    have hle : W11.card ≤ (W11 \ (B12 ∪ B13 ∪ B14)).card + (B12 ∪ B13 ∪ B14).card :=
      card_le_card_sdiff_add_card
    omega
  obtain ⟨v1, hv1⟩ := hv1_ex
  have hv1W : v1 ∈ W11 := (mem_sdiff.mp hv1).1
  have hv1_nb : v1 ∉ B12 ∧ v1 ∉ B13 ∧ v1 ∉ B14 := by
    have h := (mem_sdiff.mp hv1).2
    simp only [mem_union, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  let W22 := W12.filter (G.Adj v1)
  let W23 := W13.filter (fun w => ¬ G.Adj v1 w)
  let W24 := W14.filter (G.Adj v1)
  have hW22 : (η / 2) ^ 2 * (P 2).card ≤ W22.card := by
    have h : ¬ ((W22.card : ℝ) < (η - δ) * W12.card) := fun hlt =>
      hv1_nb.1 (mem_filter.mpr ⟨hv1W, by simpa [W22] using hlt⟩)
    push Not at h
    calc (η / 2) ^ 2 * (P 2).card = (η / 2) * ((η / 2) * (P 2).card) := by ring
      _ ≤ (η / 2) * W12.card := mul_le_mul_of_nonneg_left hW12 hη2_pos.le
      _ ≤ (η - δ) * W12.card := mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)
      _ ≤ W22.card := h
  have hW23 : (η / 2) ^ 2 * (P 3).card ≤ W23.card := by
    have h : ¬ ((W23.card : ℝ) < (η - δ) * W13.card) := fun hlt =>
      hv1_nb.2.1 (mem_filter.mpr ⟨hv1W, by simpa [W23] using hlt⟩)
    push Not at h
    calc (η / 2) ^ 2 * (P 3).card = (η / 2) * ((η / 2) * (P 3).card) := by ring
      _ ≤ (η / 2) * W13.card := mul_le_mul_of_nonneg_left hW13 hη2_pos.le
      _ ≤ (η - δ) * W13.card := mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)
      _ ≤ W23.card := h
  have hW24 : (η / 2) ^ 2 * (P 4).card ≤ W24.card := by
    have h : ¬ ((W24.card : ℝ) < (η - δ) * W14.card) := fun hlt =>
      hv1_nb.2.2 (mem_filter.mpr ⟨hv1W, by simpa [W24] using hlt⟩)
    push Not at h
    calc (η / 2) ^ 2 * (P 4).card = (η / 2) * ((η / 2) * (P 4).card) := by ring
      _ ≤ (η / 2) * W14.card := mul_le_mul_of_nonneg_left hW14 hη2_pos.le
      _ ≤ (η - δ) * W14.card := mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)
      _ ≤ W24.card := h
  -- Step 2: pick v2 ∈ W22 good for W23 (non-adj), W24 (non-adj).
  let B23 := W22.filter fun u =>
    ((W23.filter fun w => (G.Adj u w ↔ false = true)).card : ℝ) < (η - δ) * W23.card
  let B24 := W22.filter fun u =>
    ((W24.filter fun w => (G.Adj u w ↔ false = true)).card : ℝ) < (η - δ) * W24.card
  have hB23 : (B23.card : ℝ) < (P 2).card * δ :=
    regular_bad_lt G (hdisj 2 3 (by decide)) (hne 2) (hne 3) hδ (hreg 2 3 (by decide))
      (hdlo 2 3 (by decide)) (hdhi 2 3 (by decide))
      ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hδ_le_p2 (Nat.cast_nonneg _)) hW23) false
  have hB24 : (B24.card : ℝ) < (P 2).card * δ :=
    regular_bad_lt G (hdisj 2 4 (by decide)) (hne 2) (hne 4) hδ (hreg 2 4 (by decide))
      (hdlo 2 4 (by decide)) (hdhi 2 4 (by decide))
      ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hδ_le_p2 (Nat.cast_nonneg _)) hW24) false
  have hv2_ex : (W22 \ (B23 ∪ B24)).Nonempty := by
    rw [← card_pos]
    have hU_le : ((B23 ∪ B24).card : ℝ) < W22.card := by
      have h1R : ((B23 ∪ B24).card : ℝ) ≤ B23.card + B24.card := by
        exact_mod_cast card_union_le B23 B24
      have h2δ : 2 * δ < (η / 2) ^ 2 := by linarith only [hδ_small, hη2_pow3_le2, hδ]
      have hm2 := mul_lt_mul_of_pos_right h2δ (Nat.cast_pos (α := ℝ).mpr (hne 2))
      linarith only [h1R, hB23, hB24, hW22, hm2]
    have hlt : (B23 ∪ B24).card < W22.card := by exact_mod_cast hU_le
    have hle : W22.card ≤ (W22 \ (B23 ∪ B24)).card + (B23 ∪ B24).card :=
      card_le_card_sdiff_add_card
    omega
  obtain ⟨v2, hv2⟩ := hv2_ex
  have hv2W : v2 ∈ W22 := (mem_sdiff.mp hv2).1
  have hv2_nb : v2 ∉ B23 ∧ v2 ∉ B24 := by
    have h := (mem_sdiff.mp hv2).2
    simp only [mem_union, not_or] at h
    exact h
  let W33 := W23.filter (fun w => ¬ G.Adj v2 w)
  let W34 := W24.filter (fun w => ¬ G.Adj v2 w)
  have hW33 : (η / 2) ^ 3 * (P 3).card ≤ W33.card := by
    have h : ¬ ((W33.card : ℝ) < (η - δ) * W23.card) := fun hlt =>
      hv2_nb.1 (mem_filter.mpr ⟨hv2W, by simpa [W33] using hlt⟩)
    push Not at h
    calc (η / 2) ^ 3 * (P 3).card = (η / 2) * ((η / 2) ^ 2 * (P 3).card) := by ring
      _ ≤ (η / 2) * W23.card := mul_le_mul_of_nonneg_left hW23 hη2_pos.le
      _ ≤ (η - δ) * W23.card := mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)
      _ ≤ W33.card := h
  have hW34 : (η / 2) ^ 3 * (P 4).card ≤ W34.card := by
    have h : ¬ ((W34.card : ℝ) < (η - δ) * W24.card) := fun hlt =>
      hv2_nb.2 (mem_filter.mpr ⟨hv2W, by simpa [W34] using hlt⟩)
    push Not at h
    calc (η / 2) ^ 3 * (P 4).card = (η / 2) * ((η / 2) ^ 2 * (P 4).card) := by ring
      _ ≤ (η / 2) * W24.card := mul_le_mul_of_nonneg_left hW24 hη2_pos.le
      _ ≤ (η - δ) * W24.card := mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)
      _ ≤ W34.card := h
  -- Step 3: pick v3 ∈ W33 good for W34 (non-adj).
  let B34 := W33.filter fun u =>
    ((W34.filter fun w => (G.Adj u w ↔ false = true)).card : ℝ) < (η - δ) * W34.card
  have hB34 : (B34.card : ℝ) < (P 3).card * δ :=
    regular_bad_lt G (hdisj 3 4 (by decide)) (hne 3) (hne 4) hδ (hreg 3 4 (by decide))
      (hdlo 3 4 (by decide)) (hdhi 3 4 (by decide))
      (((filter_subset _ _).trans (filter_subset _ _)).trans (filter_subset _ _))
      (((filter_subset _ _).trans (filter_subset _ _)).trans (filter_subset _ _))
      (le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hδ_le_p3 (Nat.cast_nonneg _)) hW34) false
  have hv3_ex : (W33 \ B34).Nonempty := by
    rw [← card_pos]
    have hU_le : (B34.card : ℝ) < W33.card := by
      have h1δ : δ < (η / 2) ^ 3 := by linarith only [hδ_small, hδ]
      have hm3 := mul_lt_mul_of_pos_right h1δ (Nat.cast_pos (α := ℝ).mpr (hne 3))
      linarith only [hB34, hW33, hm3]
    have hlt : B34.card < W33.card := by exact_mod_cast hU_le
    have hle : W33.card ≤ (W33 \ B34).card + B34.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨v3, hv3⟩ := hv3_ex
  have hv3W : v3 ∈ W33 := (mem_sdiff.mp hv3).1
  have hv3_nb : v3 ∉ B34 := (mem_sdiff.mp hv3).2
  let W44 := W34.filter (fun w => ¬ G.Adj v3 w)
  have hW44 : (η / 2) ^ 4 * (P 4).card ≤ W44.card := by
    have h : ¬ ((W44.card : ℝ) < (η - δ) * W34.card) := fun hlt =>
      hv3_nb (mem_filter.mpr ⟨hv3W, by simpa [W44] using hlt⟩)
    push Not at h
    calc (η / 2) ^ 4 * (P 4).card = (η / 2) * ((η / 2) ^ 3 * (P 4).card) := by ring
      _ ≤ (η / 2) * W34.card := mul_le_mul_of_nonneg_left hW34 hη2_pos.le
      _ ≤ (η - δ) * W34.card := mul_le_mul_of_nonneg_right hη2_le (Nat.cast_nonneg _)
      _ ≤ W44.card := h
  have hv4_ex : W44.Nonempty := by
    rw [← card_pos]
    have hpos : (0 : ℝ) < W44.card := lt_of_lt_of_le (by
      have := Nat.cast_pos (α := ℝ).mpr (hne 4); positivity) hW44
    exact_mod_cast hpos
  obtain ⟨v4, hv4W⟩ := hv4_ex
  -- Extract memberships and pairwise adjacencies for (v0, v1, v2, v3, v4).
  have hv1P : v1 ∈ P 1 := (mem_filter.mp hv1W).1
  have ha01 : G.Adj v0 v1 := (mem_filter.mp hv1W).2
  have hv2W12 : v2 ∈ W12 := (mem_filter.mp hv2W).1
  have ha12 : G.Adj v1 v2 := (mem_filter.mp hv2W).2
  have hv2P : v2 ∈ P 2 := (mem_filter.mp hv2W12).1
  have ha02 : G.Adj v0 v2 := (mem_filter.mp hv2W12).2
  have hv3W23 : v3 ∈ W23 := (mem_filter.mp hv3W).1
  have hna23 : ¬ G.Adj v2 v3 := (mem_filter.mp hv3W).2
  have hv3W13 : v3 ∈ W13 := (mem_filter.mp hv3W23).1
  have hna13 : ¬ G.Adj v1 v3 := (mem_filter.mp hv3W23).2
  have hv3P : v3 ∈ P 3 := (mem_filter.mp hv3W13).1
  have ha03 : G.Adj v0 v3 := (mem_filter.mp hv3W13).2
  have hv4W34 : v4 ∈ W34 := (mem_filter.mp hv4W).1
  have hna34 : ¬ G.Adj v3 v4 := (mem_filter.mp hv4W).2
  have hv4W24 : v4 ∈ W24 := (mem_filter.mp hv4W34).1
  have hna24 : ¬ G.Adj v2 v4 := (mem_filter.mp hv4W34).2
  have hv4W14 : v4 ∈ W14 := (mem_filter.mp hv4W24).1
  have ha14 : G.Adj v1 v4 := (mem_filter.mp hv4W24).2
  have hv4P : v4 ∈ P 4 := (mem_filter.mp hv4W14).1
  have hna04 : ¬ G.Adj v0 v4 := (mem_filter.mp hv4W14).2
  let f : Fin 5 → V := ![v0, v1, v2, v3, v4]
  have hfP : ∀ i, f i ∈ P i := fun i => by
    fin_cases i <;> assumption
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    exact Finset.disjoint_left.mp (hdisj i j hne_ij) (hfP i) (hij ▸ hfP j)
  refine ⟨⟨f, hfinj⟩, hfP, ?_⟩
  ext i j
  change bullGraph.Adj i j ↔ G.Adj (f i) (f j)
  rw [bullGraph_adj_iff]
  fin_cases i <;> fin_cases j <;> simp only [f, bullAdjB] <;>
    first
    | exact iff_of_false (by decide) (SimpleGraph.irrefl _)
    | exact iff_of_true (by decide) (by assumption)
    | exact iff_of_true (by decide) (SimpleGraph.Adj.symm (by assumption))
    | exact iff_of_false (by decide) (by assumption)
    | exact iff_of_false (by decide) (fun h => by have := h.symm; contradiction)

/-- Helper: from `m` pairwise disjoint parts of sizes `s ≤ |P i| ≤ s + 1` (`s ≥ 2`) whose
pairwise edge densities in `G` are all `< η` (with `3 / m + η ≤ ε₀ / 4`), extract a subset `S`
with `IsSparseOn G S ε₀` and `|S| ≥ (1 / 2) * (m * s)`. -/
private lemma sparse_from_blue_clique {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    {m s : ℕ} {η ε₀ : ℝ} (hm : 1 ≤ m) (hs : 2 ≤ s) (hη0 : 0 ≤ η) (hε₀ : 0 < ε₀)
    (hη_bound : (3 : ℝ) / m + η ≤ ε₀ / 4)
    (P : Fin m → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hlo : ∀ i, s ≤ (P i).card) (hhi : ∀ i, (P i).card ≤ s + 1)
    (hdens : ∀ i j, i ≠ j → (G.edgeDensity (P i) (P j) : ℝ) ≤ η) :
    ∃ S ⊆ Finset.univ.biUnion P,
      (1 / 2 : ℝ) * (m * s : ℕ) ≤ S.card ∧ IsSparseOn G S ε₀ := by
  let T := Finset.univ.biUnion P
  have hTcard_eq : T.card = ∑ i : Fin m, (P i).card :=
    card_biUnion fun i _ j _ hij => hdisj i j hij
  have hTcard_ge : m * s ≤ T.card := by
    rw [hTcard_eq]
    calc m * s = ∑ _ : Fin m, s := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ i : Fin m, (P i).card := sum_le_sum fun i _ => hlo i
  have hTpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hTcard_ge)
  -- Bound ∑ u ∈ T, deg_T(u) by intra-part pairs + inter-part edges.
  have hdeg_sum_nat :
      ∑ u ∈ T, (T.filter (G.Adj u)).card ≤
        ∑ i : Fin m, (P i).card * (P i).card +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (G.interedges (P i) (P j)).card := by
    rw [sum_biUnion fun i _ j _ hij => hdisj i j hij]
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hsplit_u : ∀ u ∈ P i,
        (T.filter (G.Adj u)).card ≤
          (P i).card + ∑ j ∈ Finset.univ.erase i, ((P j).filter (G.Adj u)).card := by
      intro u _
      have hsub : T.filter (G.Adj u) ⊆
          P i ∪ (Finset.univ.erase i).biUnion (fun j => (P j).filter (G.Adj u)) := by
        intro w hw
        obtain ⟨hwT, hadj⟩ := mem_filter.mp hw
        obtain ⟨j, _, hwj⟩ := mem_biUnion.mp hwT
        by_cases hji : j = i
        · exact mem_union_left _ (hji ▸ hwj)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hji, mem_univ j⟩,
            mem_filter.mpr ⟨hwj, hadj⟩⟩)
      calc (T.filter (G.Adj u)).card
          ≤ (P i ∪ (Finset.univ.erase i).biUnion (fun j => (P j).filter (G.Adj u))).card :=
            card_le_card hsub
        _ ≤ (P i).card + ((Finset.univ.erase i).biUnion (fun j => (P j).filter (G.Adj u))).card :=
            card_union_le _ _
        _ ≤ (P i).card + ∑ j ∈ Finset.univ.erase i, ((P j).filter (G.Adj u)).card := by
            gcongr; exact card_biUnion_le
    calc ∑ u ∈ P i, (T.filter (G.Adj u)).card
        ≤ ∑ u ∈ P i, ((P i).card + ∑ j ∈ Finset.univ.erase i, ((P j).filter (G.Adj u)).card) :=
          sum_le_sum hsplit_u
      _ = (P i).card * (P i).card +
          ∑ j ∈ Finset.univ.erase i, ∑ u ∈ P i, ((P j).filter (G.Adj u)).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm]
      _ = (P i).card * (P i).card +
          ∑ j ∈ Finset.univ.erase i, (G.interedges (P i) (P j)).card := by
          congr 1; refine sum_congr rfl fun j _ => ?_
          rw [SimpleGraph.interedges, Rel.interedges, ← card_sigma]
          refine Finset.card_bij (fun p _ => (p.1, p.2))
            (fun p hp => by
              simp only [mem_sigma, mem_filter, mem_product] at hp ⊢
              exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
            (fun p₁ _ p₂ _ h => by
              cases p₁; cases p₂; simp only [Prod.mk.injEq] at h
              exact Sigma.ext h.1 (heq_of_eq h.2))
            (fun p hp => by
              simp only [mem_filter, mem_product] at hp
              exact ⟨⟨p.1, p.2⟩, mem_sigma.mpr ⟨hp.1.1, mem_filter.mpr ⟨hp.1.2, hp.2⟩⟩, rfl⟩)
  have hintra_le : (∑ i : Fin m, ((P i).card : ℝ) * (P i).card) ≤
      (3 / (m : ℝ)) * (T.card : ℝ) ^ 2 := by
    have hs3 : ((s + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * (s : ℝ) ^ 2 := by
      have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
      push_cast; nlinarith
    have h1 : (∑ i : Fin m, ((P i).card : ℝ) * (P i).card) ≤ (m : ℝ) * (3 * (s : ℝ) ^ 2) := by
      calc ∑ i : Fin m, ((P i).card : ℝ) * (P i).card
          ≤ ∑ _ : Fin m, (((s + 1 : ℕ) : ℝ) ^ 2) := sum_le_sum fun i _ => by
            have hi : ((P i).card : ℝ) ≤ (s + 1 : ℕ) := Nat.cast_le.mpr (hhi i)
            nlinarith [Nat.cast_nonneg (α := ℝ) (P i).card]
        _ = (m : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (m : ℝ) * (3 * (s : ℝ) ^ 2) := by gcongr
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hT_sq : ((m : ℝ) * (s : ℝ)) ^ 2 ≤ (T.card : ℝ) ^ 2 := by
      have : (m : ℝ) * s ≤ T.card := by exact_mod_cast hTcard_ge
      exact pow_le_pow_left₀ (by positivity) this 2
    calc ∑ i : Fin m, ((P i).card : ℝ) * (P i).card
        ≤ (m : ℝ) * (3 * (s : ℝ) ^ 2) := h1
      _ = (3 / (m : ℝ)) * ((m : ℝ) * s) ^ 2 := by field_simp
      _ ≤ (3 / (m : ℝ)) * (T.card : ℝ) ^ 2 := by gcongr
  have hinter_le :
      (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ((G.interedges (P i) (P j)).card : ℝ)) ≤
        η * (T.card : ℝ) ^ 2 := by
    calc ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ((G.interedges (P i) (P j)).card : ℝ)
        ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (η * ((P i).card : ℝ) * (P j).card) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
          have hij : i ≠ j := (mem_erase.mp hj).1.symm
          have hq := G.card_interedges_div_card (P i) (P j)
          have hr : ((G.interedges (P i) (P j)).card : ℝ) / (((P i).card : ℝ) * (P j).card) =
              (G.edgeDensity (P i) (P j) : ℝ) := by
            have : (((G.interedges (P i) (P j)).card : ℚ) /
                (((P i).card : ℚ) * (P j).card) : ℝ) = (G.edgeDensity (P i) (P j) : ℝ) := by
              exact_mod_cast hq
            simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using this
          have hpos : (0 : ℝ) < ((P i).card : ℝ) * (P j).card := by
            have hi : (0 : ℝ) < (P i).card := Nat.cast_pos.mpr (by have := hlo i; omega)
            have hj' : (0 : ℝ) < (P j).card := Nat.cast_pos.mpr (by have := hlo j; omega)
            positivity
          have hd := hdens i j hij
          rw [← hr, div_le_iff₀ hpos] at hd
          linarith
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, (η * ((P i).card : ℝ) * (P j).card) := by
          refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
            fun j _ _ => mul_nonneg (mul_nonneg hη0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = η * (∑ i : Fin m, ((P i).card : ℝ)) ^ 2 := by
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => by ring
      _ = η * (T.card : ℝ) ^ 2 := by rw [hTcard_eq]; push_cast; rfl
  have hsum_le : ∑ u ∈ T, ((T.filter (G.Adj u)).card : ℝ) ≤ (ε₀ / 4) * (T.card : ℝ) ^ 2 := by
    have hcast : ∑ u ∈ T, ((T.filter (G.Adj u)).card : ℝ) ≤
        ∑ i : Fin m, ((P i).card : ℝ) * (P i).card +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ((G.interedges (P i) (P j)).card : ℝ) := by
      exact_mod_cast hdeg_sum_nat
    nlinarith [sq_nonneg (T.card : ℝ)]
  -- Delete vertices with degree > (ε₀ / 2) * |T|.
  let Bad := T.filter fun u => (ε₀ / 2) * T.card < ((T.filter (G.Adj u)).card : ℝ)
  have hBad_le : (Bad.card : ℝ) ≤ (1 / 2 : ℝ) * T.card := by
    have h1 : (Bad.card : ℝ) * ((ε₀ / 2) * T.card) ≤ ∑ u ∈ T, ((T.filter (G.Adj u)).card : ℝ) := by
      calc (Bad.card : ℝ) * ((ε₀ / 2) * T.card)
          = ∑ _ ∈ Bad, ((ε₀ / 2) * T.card) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Bad, ((T.filter (G.Adj u)).card : ℝ) :=
            sum_le_sum fun u hu => (mem_filter.mp hu).2.le
        _ ≤ ∑ u ∈ T, ((T.filter (G.Adj u)).card : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hpos : 0 < (ε₀ / 2) * T.card := by positivity
    nlinarith
  let S := T \ Bad
  have hScard : (1 / 2 : ℝ) * T.card ≤ S.card := by
    have hcard_eq : S.card + Bad.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have : (S.card : ℝ) + Bad.card = T.card := by exact_mod_cast hcard_eq
    linarith
  refine ⟨S, sdiff_subset, le_trans (by
    have : ((m * s : ℕ) : ℝ) ≤ T.card := Nat.cast_le.mpr hTcard_ge
    linarith) hScard, ?_⟩
  intro u hu
  have huT : u ∈ T := (mem_sdiff.mp hu).1
  have huB : u ∉ Bad := (mem_sdiff.mp hu).2
  have hdegu : ((T.filter (G.Adj u)).card : ℝ) ≤ (ε₀ / 2) * T.card := by
    by_contra hgt; push Not at hgt; exact huB (mem_filter.mpr ⟨huT, hgt⟩)
  have hle : ((S.filter (G.Adj u)).card : ℝ) ≤ ((T.filter (G.Adj u)).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))
  have hbound : ((S.filter (G.Adj u)).card : ℝ) ≤ ε₀ * S.card := by nlinarith
  convert hbound

/-- Rödl's theorem for strictly bull-free graphs at any fixed `ε₀ ∈ (0, 1/2)`. -/
private lemma rodl_bull_free (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₀_half : ε₀ < 1 / 2) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
      BullFreeOn G U →
      ∃ S ⊆ U, c' * U.card ≤ S.card ∧ IsRestricted G S ε₀ := by
  let m : ℕ := Nat.ceil (24 / ε₀) + 2
  have hm2 : 2 ≤ m := by omega
  have hm_ge : 24 / ε₀ ≤ m := le_trans (Nat.le_ceil _) (by norm_cast; omega)
  let η : ℝ := ε₀ / 8
  have hη_def : η = ε₀ / 8 := rfl
  have hη : 0 < η := by positivity
  have hη_bound : (3 : ℝ) / m + η ≤ ε₀ / 4 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h1 : (3 : ℝ) / m ≤ ε₀ / 8 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 8)]
      have h24 : 24 ≤ (m : ℝ) * ε₀ := (div_le_iff₀ hε₀).mp hm_ge
      linarith
    linarith [hη_def]
  let R3 : ℕ := ramsey2 (ramsey2 m m) 5
  have hR3_pos : 1 ≤ R3 := Nat.choose_pos (by
    have : 1 ≤ ramsey2 m m := Nat.choose_pos (by omega)
    omega)
  let l : ℕ := 4 * R3
  let δ : ℝ := min ((η / 2) ^ 4 / 8) (1 / (8 * (R3 : ℝ)))
  have hδ : 0 < δ := lt_min (by positivity) (by
    have : (0 : ℝ) < R3 := Nat.cast_pos.mpr hR3_pos; positivity)
  have hδ_le1 : δ ≤ (η / 2) ^ 4 / 8 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / (8 * (R3 : ℝ)) := min_le_right _ _
  have hη2_lt1 : η / 2 < 1 := by linarith [hη_def]
  have hδ_small : 4 * δ < (η / 2) ^ 3 := by
    have hη2_pos : 0 < η / 2 := by positivity
    have h1 : (η / 2) ^ 4 ≤ (η / 2) ^ 3 := by
      calc (η / 2) ^ 4 = (η / 2) ^ 3 * (η / 2) := by ring
        _ ≤ (η / 2) ^ 3 * 1 := by gcongr
        _ = (η / 2) ^ 3 := mul_one _
    have h2 : 0 < (η / 2) ^ 3 := pow_pos hη2_pos 3
    linarith
  have hδ_half : δ ≤ η / 2 := by
    have hη2_pos : 0 < η / 2 := by positivity
    have : (η / 2) ^ 4 ≤ η / 2 := by
      calc (η / 2) ^ 4 = (η / 2) * (η / 2) ^ 3 := by ring
        _ ≤ (η / 2) * 1 := by
          gcongr; exact pow_le_one₀ hη2_pos.le hη2_lt1.le
        _ = η / 2 := mul_one _
    linarith
  let M : ℕ := SzemerediRegularity.bound δ l
  have hM_pos : 0 < M := SzemerediRegularity.bound_pos _ _
  refine ⟨1 / (4 * (M : ℝ)), by positivity, ?_⟩
  intro V _ G U hbf
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact ⟨∅, Subset.rfl, by simp, Or.inl (fun _ h => by simp at h)⟩
  by_cases hsmall : U.card < 2 * M
  · obtain ⟨v, hv⟩ := hUne
    refine ⟨{v}, singleton_subset_iff.mpr hv, ?_, Or.inl ?_⟩
    · rw [card_singleton, Nat.cast_one]
      have hUle : (U.card : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hsmall.le
      have hMposR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    · intro x hx
      rw [mem_singleton.mp hx]
      have : ({v} : Finset V).filter (G.Adj v) = ∅ := by
        ext w; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
        rintro rfl; exact fun h => G.irrefl h
      rw [this, card_empty, Nat.cast_zero]
      positivity
  push Not at hsmall
  -- Work on the subtype α = {v : V // v ∈ U} to apply Mathlib's szemeredi_regularity.
  let α := {v : V // v ∈ U}
  let H : SimpleGraph α := G.induce (U : Set V)
  have hcard_α : Fintype.card α = U.card := Fintype.card_coe U
  have hl_le : l ≤ Fintype.card α := by
    rw [hcard_α]
    have h1 : l ≤ M := (SzemerediRegularity.le_initialBound δ l).trans
      (SzemerediRegularity.initialBound_le_bound δ l)
    omega
  obtain ⟨P, hPeq, hlP, hPM, hPunif⟩ := szemeredi_regularity H hδ hl_le
  let t := P.parts.card
  -- Find R3 pairwise δ-uniform parts via greedy independent set on the non-uniformity graph.
  let Irreg : SimpleGraph (Finset α) :=
    SimpleGraph.fromRel fun A B => ¬ H.IsUniform δ A B
  have hIrreg_adj : ∀ A B : Finset α, Irreg.Adj A B ↔ A ≠ B ∧ ¬ H.IsUniform δ A B := by
    intro A B
    simp only [Irreg, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, fun hu => h hu.symm⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, Or.inl h⟩
  have hsum_irreg : ∑ A ∈ P.parts, (P.parts.filter (Irreg.Adj A)).card =
      (P.nonUniforms H δ).card := by
    rw [← card_sigma]
    refine Finset.card_bij (fun p _ => (p.1, p.2))
      (fun p hp => by
        simp only [mem_sigma, mem_filter, Finpartition.mk_mem_nonUniforms] at hp ⊢
        obtain ⟨h1, h2, hadj⟩ := hp
        obtain ⟨hne, hnu⟩ := (hIrreg_adj _ _).mp hadj
        exact ⟨h1, h2, hne, hnu⟩)
      (fun p₁ _ p₂ _ h => by
        cases p₁; cases p₂; simp only [Prod.mk.injEq] at h
        exact Sigma.ext h.1 (heq_of_eq h.2))
      (fun ⟨A, B⟩ hp => by
        simp only [Finpartition.mk_mem_nonUniforms] at hp
        exact ⟨⟨A, B⟩, mem_sigma.mpr ⟨hp.1, mem_filter.mpr
          ⟨hp.2.1, (hIrreg_adj _ _).mpr ⟨hp.2.2.1, hp.2.2.2⟩⟩⟩, rfl⟩)
  have hsum_irreg_le : (∑ A ∈ P.parts, ((P.parts.filter (Irreg.Adj A)).card : ℝ)) ≤
      (t : ℝ) ^ 2 * δ := by
    have h1 : ((P.nonUniforms H δ).card : ℝ) ≤ ((t * (t - 1) : ℕ) : ℝ) * δ := hPunif
    have h2 : ((t * (t - 1) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 := by
      have : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      have : ((t * (t - 1) : ℕ) : ℝ) ≤ ((t * t : ℕ) : ℝ) := Nat.cast_le.mpr this
      simpa [sq] using this
    calc ∑ A ∈ P.parts, ((P.parts.filter (Irreg.Adj A)).card : ℝ)
        = ((P.nonUniforms H δ).card : ℝ) := by exact_mod_cast hsum_irreg
      _ ≤ ((t * (t - 1) : ℕ) : ℝ) * δ := h1
      _ ≤ (t : ℝ) ^ 2 * δ := by gcongr
  let BadP := P.parts.filter fun A => 2 * δ * t < ((P.parts.filter (Irreg.Adj A)).card : ℝ)
  have hBadP_le : (BadP.card : ℝ) ≤ (t : ℝ) / 2 := by
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    have h1 : (BadP.card : ℝ) * (2 * δ * t) ≤
        ∑ A ∈ P.parts, ((P.parts.filter (Irreg.Adj A)).card : ℝ) := by
      calc (BadP.card : ℝ) * (2 * δ * t)
          = ∑ _ ∈ BadP, (2 * δ * t) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ BadP, ((P.parts.filter (Irreg.Adj A)).card : ℝ) :=
            sum_le_sum fun A hA => (mem_filter.mp hA).2.le
        _ ≤ ∑ A ∈ P.parts, ((P.parts.filter (Irreg.Adj A)).card : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hpos : 0 < 2 * δ * t := by positivity
    have hmul : (BadP.card : ℝ) * (2 * δ * t) ≤ ((t : ℝ) / 2) * (2 * δ * t) := by
      have heq : ((t : ℝ) / 2) * (2 * δ * t) = (t : ℝ) ^ 2 * δ := by ring
      linarith only [h1, hsum_irreg_le, heq]
    exact le_of_mul_le_mul_right hmul hpos
  let GoodP := P.parts \ BadP
  have hGoodP_ge : (t : ℝ) / 2 ≤ GoodP.card := by
    have hcard_eq : GoodP.card + BadP.card = t := card_sdiff_add_card_eq_card (filter_subset _ _)
    have : (GoodP.card : ℝ) + BadP.card = t := by exact_mod_cast hcard_eq
    linarith
  have hGoodP_deg : ∀ A ∈ GoodP, ((GoodP.filter (Irreg.Adj A)).card : ℝ) ≤ 2 * δ * t := by
    intro A hA
    have hAP : A ∈ P.parts := (mem_sdiff.mp hA).1
    have hAB : A ∉ BadP := (mem_sdiff.mp hA).2
    have hle1 : ((P.parts.filter (Irreg.Adj A)).card : ℝ) ≤ 2 * δ * t := by
      by_contra hgt; push Not at hgt; exact hAB (mem_filter.mpr ⟨hAP, hgt⟩)
    exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sdiff_subset))) hle1
  obtain ⟨Q, hQsub, hQind, hQcard⟩ :=
    greedy_indep Irreg (2 * δ * t) (by positivity) GoodP (by convert hGoodP_deg)
  have hQ_ge_R3 : R3 ≤ Q.card := by
    have ht_ge : (4 * R3 : ℝ) ≤ t := by exact_mod_cast hlP
    have h2δR : 2 * δ * (R3 : ℝ) ≤ 1 / 4 := by
      have hRpos : (0 : ℝ) < R3 := Nat.cast_pos.mpr hR3_pos
      have : δ * (8 * (R3 : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ_le2
      linarith
    have hmul : (R3 : ℝ) * (2 * δ * t + 1) ≤ (t : ℝ) / 2 := by
      have h1 : (R3 : ℝ) * (2 * δ * t) = (2 * δ * (R3 : ℝ)) * t := by ring
      have h2 : (2 * δ * (R3 : ℝ)) * t ≤ (1 / 4 : ℝ) * t :=
        mul_le_mul_of_nonneg_right h2δR (Nat.cast_nonneg _)
      linarith only [ht_ge, h1, h2]
    have hQ_R : (R3 : ℝ) ≤ Q.card := by
      have hpos : 0 < 2 * δ * t + 1 := by positivity
      have hle : (R3 : ℝ) * (2 * δ * t + 1) ≤ (Q.card : ℝ) * (2 * δ * t + 1) := by
        linarith only [hmul, hGoodP_ge, hQcard]
      exact le_of_mul_le_mul_right hle hpos
    exact_mod_cast hQ_R
  have hQ_parts : Q ⊆ P.parts := hQsub.trans sdiff_subset
  have hQ_unif : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → H.IsUniform δ A B := by
    intro A hA B hB hne
    by_contra hnu
    exact hQind hA hB hne ((hIrreg_adj A B).mpr ⟨hne, hnu⟩)
  -- Apply 3-color Ramsey to Q with Green = η ≤ d ≤ 1 - η, Blue = d < η, Red = d > 1 - η.
  let GreenG : SimpleGraph (Finset α) :=
    SimpleGraph.fromRel fun A B =>
      η ≤ (H.edgeDensity A B : ℝ) ∧ (H.edgeDensity A B : ℝ) ≤ 1 - η
  let BlueG : SimpleGraph (Finset α) :=
    SimpleGraph.fromRel fun A B => (H.edgeDensity A B : ℝ) < η
  have hGreen_adj : ∀ A B, GreenG.Adj A B ↔
      A ≠ B ∧ η ≤ (H.edgeDensity A B : ℝ) ∧ (H.edgeDensity A B : ℝ) ≤ 1 - η := by
    intro A B
    simp only [GreenG, SimpleGraph.fromRel_adj, SimpleGraph.edgeDensity_comm H B A, or_self]
  have hBlue_adj : ∀ A B, BlueG.Adj A B ↔ A ≠ B ∧ (H.edgeDensity A B : ℝ) < η := by
    intro A B
    simp only [BlueG, SimpleGraph.fromRel_adj, SimpleGraph.edgeDensity_comm H B A, or_self]
  -- Helper: each part in P.parts has size s ≤ |A| ≤ s + 1 with s ≥ 2.
  let s : ℕ := U.card / t
  have hs2 : 2 ≤ s := by
    have ht_pos : 0 < t := by omega
    have hle : 2 * t ≤ U.card := by omega
    exact (Nat.le_div_iff_mul_le ht_pos).mpr hle
  have hpart_bounds : ∀ A ∈ P.parts, s ≤ A.card ∧ A.card ≤ s + 1 := by
    intro A hA
    have hlo := hPeq.average_le_card_part hA
    have hhi := hPeq.card_part_le_average_add_one hA
    rw [card_univ, hcard_α] at hlo hhi
    exact ⟨hlo, hhi⟩
  -- Run 3-color Ramsey on Q.
  rcases ramsey3_5 m (by omega) GreenG BlueG Q hQ_ge_R3 with
    ⟨K5, hK5Q, hK5card, hK5cl⟩ | ⟨Km, hKmQ, hKmcard, hKmcl⟩ | ⟨Km, hKmQ, hKmcard, hKmind⟩
  · -- Case 1: Green K_5 → induced bull in H → contradicts BullFreeOn G U!
    obtain ⟨K5', hK5'sub, hK5'card⟩ := exists_subset_card_eq hK5card
    let e5 : Fin 5 ≃ K5' := (Fintype.equivFinOfCardEq (by simp [hK5'card])).symm
    let F5 : Fin 5 → Finset α := fun i => (e5 i).1
    have hF5Q : ∀ i, F5 i ∈ Q := fun i => hK5Q (hK5'sub (e5 i).2)
    have hF5inj : Function.Injective F5 := fun i j hij => e5.injective (Subtype.ext hij)
    obtain ⟨g, _, hgcomap⟩ := bull_from_five_regular H F5 hδ hη hδ_small hδ_half
      (fun i => (P.nonempty_of_mem_parts (hQ_parts (hF5Q i))).card_pos)
      (fun i j hij => P.disjoint (hQ_parts (hF5Q i)) (hQ_parts (hF5Q j)) (hF5inj.ne hij))
      (fun i j hij => hQ_unif _ (hF5Q i) _ (hF5Q j) (hF5inj.ne hij))
      (fun i j hij => ((hGreen_adj _ _).mp (hK5cl (hK5'sub (e5 i).2) (hK5'sub (e5 j).2)
        (hF5inj.ne hij))).2.1)
      (fun i j hij => ((hGreen_adj _ _).mp (hK5cl (hK5'sub (e5 i).2) (hK5'sub (e5 j).2)
        (hF5inj.ne hij))).2.2)
    exfalso
    apply hbf
    refine ⟨g.trans (Function.Embedding.subtype _), fun i => (g i).2, ?_⟩
    ext i j
    change bullGraph.Adj i j ↔ G.Adj (g i).1 (g j).1
    exact iff_of_eq (congrArg (fun X : SimpleGraph (Fin 5) => X.Adj i j) hgcomap)
  · -- Case 2: Blue K_m → sparse subset in H → sparse subset in G[U].
    obtain ⟨Km', hKm'sub, hKm'card⟩ := exists_subset_card_eq hKmcard
    let em : Fin m ≃ Km' := (Fintype.equivFinOfCardEq (by simp [hKm'card])).symm
    let Fm : Fin m → Finset α := fun i => (em i).1
    have hFmQ : ∀ i, Fm i ∈ Q := fun i => hKmQ (hKm'sub (em i).2)
    have hFminj : Function.Injective Fm := fun i j hij => em.injective (Subtype.ext hij)
    obtain ⟨Sα, _, hSαcard, hSαsp⟩ := sparse_from_blue_clique H (by omega) hs2 hη.le hε₀ hη_bound Fm
      (fun i j hij => P.disjoint (hQ_parts (hFmQ i)) (hQ_parts (hFmQ j)) (hFminj.ne hij))
      (fun i => (hpart_bounds _ (hQ_parts (hFmQ i))).1)
      (fun i => (hpart_bounds _ (hQ_parts (hFmQ i))).2)
      (fun i j hij => ((hBlue_adj _ _).mp (hKmcl (hKm'sub (em i).2) (hKm'sub (em j).2)
        (hFminj.ne hij))).2.le)
    let S : Finset V := Sα.map (Function.Embedding.subtype _)
    have hScard_eq : S.card = Sα.card := card_map _
    refine ⟨S, fun v hv => by
      obtain ⟨⟨w, hw⟩, _, rfl⟩ := mem_map.mp hv; exact hw, ?_, Or.inl ?_⟩
    · rw [hScard_eq]
      have hs_ge : (U.card : ℝ) / (2 * (M : ℝ)) ≤ s := by
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
        have hM_ge_t : (t : ℝ) ≤ M := Nat.cast_le.mpr hPM
        have hdiv : U.card ≤ t * s + t := by
          have h1 := Nat.div_add_mod U.card t
          have h2 := Nat.mod_lt U.card (show 0 < t by omega)
          change t * s + U.card % t = U.card at h1
          omega
        have hts : t ≤ t * s := Nat.le_mul_of_pos_right t (by omega)
        have h2ts : U.card ≤ 2 * (t * s) := by omega
        have h2tsR : (U.card : ℝ) ≤ 2 * (t : ℝ) * s := by
          have : (U.card : ℝ) ≤ ((2 * (t * s) : ℕ) : ℝ) := Nat.cast_le.mpr h2ts
          push_cast at this; linarith
        have h2MsR : (U.card : ℝ) ≤ 2 * (M : ℝ) * s := by
          have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
          have h1 : 2 * (t : ℝ) * s ≤ 2 * (M : ℝ) * s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ge_t (by norm_num)) hs0
          linarith only [h2tsR, h1]
        rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hM_pos))]
        linarith only [h2MsR]
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hms : (s : ℝ) ≤ ((m * s : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        simpa using mul_le_mul_of_nonneg_right hm_ge1 (Nat.cast_nonneg (α := ℝ) s)
      have hMposR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      calc 1 / (4 * (M : ℝ)) * (U.card : ℝ)
          = (1 / 2 : ℝ) * ((U.card : ℝ) / (2 * (M : ℝ))) := by ring
        _ ≤ (1 / 2 : ℝ) * (s : ℝ) := mul_le_mul_of_nonneg_left hs_ge (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((m * s : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hms (by norm_num)
        _ ≤ (Sα.card : ℝ) := hSαcard
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
      have hfilt : (S.filter (G.Adj a.1)).card = (Sα.filter (H.Adj a)).card := by
        refine Finset.card_bij (fun w hw => ⟨w, by
          obtain ⟨⟨u, hu⟩, _, rfl⟩ := mem_map.mp (mem_filter.mp hw).1; exact hu⟩)
          (fun w hw => by
            obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
            obtain ⟨⟨u, hu⟩, huS, rfl⟩ := mem_map.mp hwS
            exact mem_filter.mpr ⟨huS, hadj⟩)
          (fun w₁ _ w₂ _ h => congrArg Subtype.val h)
          (fun b hb => by
            obtain ⟨hbS, hadj⟩ := mem_filter.mp hb
            exact ⟨b.1, mem_filter.mpr ⟨mem_map.mpr ⟨b, hbS, rfl⟩, hadj⟩, Subtype.eta b _⟩)
      have hgoal : ((Sα.filter (H.Adj a)).card : ℝ) ≤ ε₀ * Sα.card := by convert hSαsp a ha
      rw [← hScard_eq, ← hfilt] at hgoal
      simp only [Function.Embedding.subtype_apply]
      convert hgoal using 2
      congr 1
  · -- Case 3: Red K_m (independent set in Green ⊔ Blue, so density > 1 - η) → sparse subset in Hᶜ.
    obtain ⟨Km', hKm'sub, hKm'card⟩ := exists_subset_card_eq hKmcard
    let em : Fin m ≃ Km' := (Fintype.equivFinOfCardEq (by simp [hKm'card])).symm
    let Fm : Fin m → Finset α := fun i => (em i).1
    have hFmQ : ∀ i, Fm i ∈ Q := fun i => hKmQ (hKm'sub (em i).2)
    have hFminj : Function.Injective Fm := fun i j hij => em.injective (Subtype.ext hij)
    have hred : ∀ i j, i ≠ j → (Hᶜ.edgeDensity (Fm i) (Fm j) : ℝ) ≤ η := by
      intro i j hij
      have hne_ij : Fm i ≠ Fm j := hFminj.ne hij
      have hna : ¬ (GreenG ⊔ BlueG).Adj (Fm i) (Fm j) :=
        hKmind (hKm'sub (em i).2) (hKm'sub (em j).2) hne_ij
      have hnotG : ¬ GreenG.Adj (Fm i) (Fm j) := fun h => hna (Or.inl h)
      have hnotB : ¬ BlueG.Adj (Fm i) (Fm j) := fun h => hna (Or.inr h)
      have hge_η : η ≤ (H.edgeDensity (Fm i) (Fm j) : ℝ) := by
        by_contra hlt; push Not at hlt; exact hnotB ((hBlue_adj _ _).mpr ⟨hne_ij, hlt⟩)
      have hgt_1mη : 1 - η < (H.edgeDensity (Fm i) (Fm j) : ℝ) := by
        by_contra hle; push Not at hle; exact hnotG ((hGreen_adj _ _).mpr ⟨hne_ij, hge_η, hle⟩)
      have hdisj_ij : Disjoint (Fm i) (Fm j) :=
        P.disjoint (hQ_parts (hFmQ i)) (hQ_parts (hFmQ j)) hne_ij
      have hsum_ie : (H.interedges (Fm i) (Fm j)).card + (Hᶜ.interedges (Fm i) (Fm j)).card =
          (Fm i).card * (Fm j).card := by
        rw [← card_product]
        have hdisj_ie : Disjoint (H.interedges (Fm i) (Fm j)) (Hᶜ.interedges (Fm i) (Fm j)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [SimpleGraph.interedges, Rel.interedges, mem_filter] at h1 h2
          exact h2.2.2 h1.2
        rw [← card_union_of_disjoint hdisj_ie]
        congr 1
        ext ⟨u, v⟩
        simp only [mem_union, SimpleGraph.interedges, Rel.interedges, mem_filter, mem_product,
          SimpleGraph.compl_adj]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro ⟨hu, hv⟩
          have huv : u ≠ v := fun heq => Finset.disjoint_left.mp hdisj_ij hu (heq ▸ hv)
          by_cases hadj : H.Adj u v
          · exact Or.inl ⟨⟨hu, hv⟩, hadj⟩
          · exact Or.inr ⟨⟨hu, hv⟩, huv, hadj⟩
      have hpos_ij : (0 : ℝ) < ((Fm i).card : ℝ) * (Fm j).card := by
        have hi := (P.nonempty_of_mem_parts (hQ_parts (hFmQ i))).card_pos
        have hj := (P.nonempty_of_mem_parts (hQ_parts (hFmQ j))).card_pos
        exact mul_pos (Nat.cast_pos.mpr hi) (Nat.cast_pos.mpr hj)
      have hd1 : (H.edgeDensity (Fm i) (Fm j) : ℝ) =
          ((H.interedges (Fm i) (Fm j)).card : ℝ) / (((Fm i).card : ℝ) * (Fm j).card) := by
        have hq := H.card_interedges_div_card (Fm i) (Fm j)
        have hr : (((H.interedges (Fm i) (Fm j)).card : ℚ) /
            (((Fm i).card : ℚ) * (Fm j).card) : ℝ) = (H.edgeDensity (Fm i) (Fm j) : ℝ) := by
          exact_mod_cast hq
        simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hr.symm
      have hd2 : (Hᶜ.edgeDensity (Fm i) (Fm j) : ℝ) =
          ((Hᶜ.interedges (Fm i) (Fm j)).card : ℝ) / (((Fm i).card : ℝ) * (Fm j).card) := by
        have hq := Hᶜ.card_interedges_div_card (Fm i) (Fm j)
        have hr : (((Hᶜ.interedges (Fm i) (Fm j)).card : ℚ) /
            (((Fm i).card : ℚ) * (Fm j).card) : ℝ) = (Hᶜ.edgeDensity (Fm i) (Fm j) : ℝ) := by
          exact_mod_cast hq
        simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hr.symm
      have hsum_R : ((H.interedges (Fm i) (Fm j)).card : ℝ) +
          ((Hᶜ.interedges (Fm i) (Fm j)).card : ℝ) = ((Fm i).card : ℝ) * (Fm j).card := by
        exact_mod_cast hsum_ie
      have hd_sum : (H.edgeDensity (Fm i) (Fm j) : ℝ) + (Hᶜ.edgeDensity (Fm i) (Fm j) : ℝ) = 1 := by
        rw [hd1, hd2, ← add_div, hsum_R, div_self hpos_ij.ne']
      linarith
    obtain ⟨Sα, _, hSαcard, hSαsp⟩ := sparse_from_blue_clique Hᶜ (by omega) hs2 hη.le hε₀ hη_bound Fm
      (fun i j hij => P.disjoint (hQ_parts (hFmQ i)) (hQ_parts (hFmQ j)) (hFminj.ne hij))
      (fun i => (hpart_bounds _ (hQ_parts (hFmQ i))).1)
      (fun i => (hpart_bounds _ (hQ_parts (hFmQ i))).2)
      hred
    let S : Finset V := Sα.map (Function.Embedding.subtype _)
    have hScard_eq : S.card = Sα.card := card_map _
    refine ⟨S, fun v hv => by
      obtain ⟨⟨w, hw⟩, _, rfl⟩ := mem_map.mp hv; exact hw, ?_, Or.inr ?_⟩
    · rw [hScard_eq]
      have hs_ge : (U.card : ℝ) / (2 * (M : ℝ)) ≤ s := by
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
        have hM_ge_t : (t : ℝ) ≤ M := Nat.cast_le.mpr hPM
        have hdiv : U.card ≤ t * s + t := by
          have h1 := Nat.div_add_mod U.card t
          have h2 := Nat.mod_lt U.card (show 0 < t by omega)
          change t * s + U.card % t = U.card at h1
          omega
        have hts : t ≤ t * s := Nat.le_mul_of_pos_right t (by omega)
        have h2ts : U.card ≤ 2 * (t * s) := by omega
        have h2tsR : (U.card : ℝ) ≤ 2 * (t : ℝ) * s := by
          have : (U.card : ℝ) ≤ ((2 * (t * s) : ℕ) : ℝ) := Nat.cast_le.mpr h2ts
          push_cast at this; linarith
        have h2MsR : (U.card : ℝ) ≤ 2 * (M : ℝ) * s := by
          have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
          have h1 : 2 * (t : ℝ) * s ≤ 2 * (M : ℝ) * s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ge_t (by norm_num)) hs0
          linarith only [h2tsR, h1]
        rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hM_pos))]
        linarith only [h2MsR]
      have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hms : (s : ℝ) ≤ ((m * s : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        simpa using mul_le_mul_of_nonneg_right hm_ge1 (Nat.cast_nonneg (α := ℝ) s)
      have hMposR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      calc 1 / (4 * (M : ℝ)) * (U.card : ℝ)
          = (1 / 2 : ℝ) * ((U.card : ℝ) / (2 * (M : ℝ))) := by ring
        _ ≤ (1 / 2 : ℝ) * (s : ℝ) := mul_le_mul_of_nonneg_left hs_ge (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((m * s : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hms (by norm_num)
        _ ≤ (Sα.card : ℝ) := hSαcard
    · intro v hv
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
      have hfilt : (S.filter (Gᶜ.Adj a.1)).card = (Sα.filter (Hᶜ.Adj a)).card := by
        refine Finset.card_bij (fun w hw => ⟨w, by
          obtain ⟨⟨u, hu⟩, _, rfl⟩ := mem_map.mp (mem_filter.mp hw).1; exact hu⟩)
          (fun w hw => by
            obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
            obtain ⟨⟨u, hu⟩, huS, rfl⟩ := mem_map.mp hwS
            exact mem_filter.mpr ⟨huS, ⟨fun heq => hadj.1 (congrArg Subtype.val heq), hadj.2⟩⟩)
          (fun w₁ _ w₂ _ h => congrArg Subtype.val h)
          (fun b hb => by
            obtain ⟨hbS, hadj⟩ := mem_filter.mp hb
            exact ⟨b.1, mem_filter.mpr ⟨mem_map.mpr ⟨b, hbS, rfl⟩,
              ⟨fun heq => hadj.1 (Subtype.ext heq), hadj.2⟩⟩, Subtype.eta b _⟩)
      have hgoal : ((Sα.filter (Hᶜ.Adj a)).card : ℝ) ≤ ε₀ * Sα.card := by convert hSαsp a ha
      rw [← hScard_eq, ← hfilt] at hgoal
      simp only [Function.Embedding.subtype_apply]
      convert hgoal using 2
      congr 1
      exact Finset.filter_congr_decidable _ _ _

/- ## Part 4: Strictly bull-free Leaf Lemma (5.1) and Blockade Growth (5.2) -/

private lemma pawGraph_adj_vals :
    pawGraph.Adj 0 1 ∧ pawGraph.Adj 0 2 ∧ pawGraph.Adj 0 3 ∧ pawGraph.Adj 2 3 ∧
      ¬ pawGraph.Adj 1 2 ∧ ¬ pawGraph.Adj 1 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inl ⟨rfl, by decide⟩
  · exact Or.inl ⟨rfl, by decide⟩
  · exact Or.inl ⟨rfl, by decide⟩
  · refine Or.inr (Or.inr ⟨1, 2, rfl, rfl, ⟨by decide, ?_⟩⟩)
    rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨a, b, _, _, hab⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact hab
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨a, b, ha, hb, hab⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · have ha0 : a = 0 := Fin.succ_injective _ ha.symm
      have hb1 : b = 1 := Fin.succ_injective _ hb.symm
      subst ha0; subst hb1
      exact hab.2 (Or.inl ⟨rfl, by decide⟩)
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨a, b, ha, hb, hab⟩)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · have ha0 : a = 0 := Fin.succ_injective _ ha.symm
      have hb2 : b = 2 := Fin.succ_injective _ hb.symm
      subst ha0; subst hb2
      exact hab.2 (Or.inl ⟨rfl, by decide⟩)

/-- Key bull-free fact: if `f` is an induced `pawGraph` in `S ⊆ U` and `v ∈ U \ S` has no
neighbor among `{f 0, f 1, f 3}`, then `v` cannot be adjacent to `f 2`. -/
private lemma bull_free_no_leaf_edge {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {U S : Finset V} (hbf : BullFreeOn G U) (hSU : S ⊆ U)
    {f : Fin 4 → V} (hf : f ∈ indCopies pawGraph G S)
    {v : V} (hvU : v ∈ U) (hvS : v ∉ S)
    (hn0 : ¬ G.Adj (f 0) v) (hn1 : ¬ G.Adj (f 1) v) (hn3 : ¬ G.Adj (f 3) v) :
    ¬ G.Adj (f 2) v := by
  intro hadj
  obtain ⟨hfS, hfinj, hfadj⟩ := mem_filter.mp hf
  rw [Fintype.mem_piFinset] at hfS
  obtain ⟨p01, p02, p03, p23, pn12, pn13⟩ := pawGraph_adj_vals
  have ga01 : G.Adj (f 0) (f 1) := (hfadj 0 1).mp p01
  have ga02 : G.Adj (f 0) (f 2) := (hfadj 0 2).mp p02
  have ga03 : G.Adj (f 0) (f 3) := (hfadj 0 3).mp p03
  have ga23 : G.Adj (f 2) (f 3) := (hfadj 2 3).mp p23
  have gna12 : ¬ G.Adj (f 1) (f 2) := fun h => pn12 ((hfadj 1 2).mpr h)
  have gna13 : ¬ G.Adj (f 1) (f 3) := fun h => pn13 ((hfadj 1 3).mpr h)
  -- Bull embedding: 0 ↦ f 0, 1 ↦ f 2, 2 ↦ f 3, 3 ↦ f 1, 4 ↦ v.
  let g : Fin 5 → V := ![f 0, f 2, f 3, f 1, v]
  have hginj : Function.Injective g := by
    intro i j hij
    have hv_ne : ∀ k : Fin 4, f k ≠ v := fun k heq => hvS (heq ▸ hfS k)
    fin_cases i <;> fin_cases j <;>
      simp only [g] at hij
    all_goals first
      | rfl
      | exact absurd (hfinj hij) (by decide)
      | exact (hv_ne _ hij).elim
      | exact (hv_ne _ hij.symm).elim
  apply hbf
  refine ⟨⟨g, hginj⟩, fun i => by
    fin_cases i
    · exact hSU (hfS 0)
    · exact hSU (hfS 2)
    · exact hSU (hfS 3)
    · exact hSU (hfS 1)
    · exact hvU, ?_⟩
  ext i j
  change bullGraph.Adj i j ↔ G.Adj (g i) (g j)
  rw [bullGraph_adj_iff]
  fin_cases i <;> fin_cases j <;>
    simp only [g, bullAdjB] <;>
    first
    | exact iff_of_false (by decide) (SimpleGraph.irrefl _)
    | exact iff_of_true (by decide) (by assumption)
    | exact iff_of_true (by decide) (SimpleGraph.Adj.symm (by assumption))
    | exact iff_of_false (by decide) (by assumption)
    | exact iff_of_false (by decide) (fun h => by have := h.symm; contradiction)

/-- Bull-free Leaf Lemma (specialized Lemma 5.1): in a bull-free `y`-sparse host `U`
(`0 < y ≤ 1 / 10`, `2 ≤ a`), either there is `S ⊆ U` with `|S| ≥ y |U|` and
`indCount pawGraph G S ≤ y ^ (a - 2) * |S| ^ 4`, or there are disjoint `A, B ⊆ U` completely
anticomplete to each other with `|A| ≥ y ^ a * |U|` and `|B| ≥ (1 - 5 * y) * |U|`. -/
private lemma bull_leaf_lemma {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    {y : ℝ} {a : ℕ} (hy0 : 0 < y) (hy10 : y ≤ 1 / 10) (ha : 2 ≤ a)
    (hbf : BullFreeOn G U) (hsp : IsSparseOn G U y) :
    (∃ S ⊆ U, y * U.card ≤ S.card ∧ (indCount pawGraph G S : ℝ) ≤ y ^ (a - 2) * (S.card : ℝ) ^ 4) ∨
    (∃ A B : Finset V, A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
      y ^ a * U.card ≤ A.card ∧ (1 - 5 * y) * U.card ≤ B.card ∧
      ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) := by
  by_cases hU0 : U = ∅
  · subst hU0
    exact Or.inl ⟨∅, Subset.rfl, by simp, by
      have : indCount pawGraph G (∅ : Finset V) = 0 := by
        unfold indCount indCopies
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro f hf
        have := (Fintype.mem_piFinset.mp (mem_filter.mp hf).1) 0
        simp at this
      simp [this]⟩
  have hUne : U.Nonempty := nonempty_iff_ne_empty.mpr hU0
  by_cases hyU : y * U.card ≤ 1
  · obtain ⟨w, hw⟩ := hUne
    refine Or.inl ⟨{w}, singleton_subset_iff.mpr hw, by simpa using hyU, ?_⟩
    have hcnt0 : indCount pawGraph G ({w} : Finset V) = 0 := by
      unfold indCount indCopies
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro f hf
      have hfS := Fintype.mem_piFinset.mp (mem_filter.mp hf).1
      have h0 : f 0 = w := mem_singleton.mp (hfS 0)
      have h1 : f 1 = w := mem_singleton.mp (hfS 1)
      exact absurd ((mem_filter.mp hf).2.1 (h0.trans h1.symm)) (by decide)
    rw [hcnt0, Nat.cast_zero]; positivity
  push Not at hyU
  by_cases hyaU : y ^ a * U.card ≤ 1
  · obtain ⟨w, hw⟩ := hUne
    let B := U.filter fun v => v ≠ w ∧ ¬ G.Adj w v
    refine Or.inr ⟨{w}, B, singleton_subset_iff.mpr hw, filter_subset _ _, ?_, ?_, ?_, ?_⟩
    · rw [disjoint_singleton_left]; intro h; exact (mem_filter.mp h).2.1 rfl
    · simpa using hyaU
    · have hsub : U ⊆ insert w (U.filter (G.Adj w) ∪ B) := by
        intro v hv
        simp only [mem_insert, mem_union, mem_filter, B]
        by_cases hvw : v = w
        · exact Or.inl hvw
        · by_cases hadj : G.Adj w v
          · exact Or.inr (Or.inl ⟨hv, hadj⟩)
          · exact Or.inr (Or.inr ⟨hv, hvw, hadj⟩)
      have hle : U.card ≤ 1 + (U.filter (G.Adj w)).card + B.card := by
        calc U.card ≤ (insert w (U.filter (G.Adj w) ∪ B)).card := card_le_card hsub
          _ ≤ (U.filter (G.Adj w) ∪ B).card + 1 := card_insert_le _ _
          _ ≤ (U.filter (G.Adj w)).card + B.card + 1 := by
              have := card_union_le (U.filter (G.Adj w)) B; omega
          _ = 1 + (U.filter (G.Adj w)).card + B.card := by omega
      have hleR : (U.card : ℝ) ≤ 1 + ((U.filter (G.Adj w)).card : ℝ) + B.card := by
        exact_mod_cast hle
      have hdegw := hsp w hw
      linarith
    · intro u hu v hv
      rw [mem_singleton.mp hu]
      exact (mem_filter.mp hv).2.2
  push Not at hyaU
  -- Main case: 1 < y^a * |U| and 1 < y * |U|. Pick S ⊆ U of size ⌈y * |U|⌉.
  let s : ℕ := Nat.ceil (y * U.card)
  have hs_le_U : s ≤ U.card := by
    have h1 : (s : ℝ) < y * U.card + 1 := Nat.ceil_lt_add_one (by positivity)
    have h10 : y * U.card ≤ (1 / 10 : ℝ) * U.card :=
      mul_le_mul_of_nonneg_right hy10 (Nat.cast_nonneg _)
    have h2 : (s : ℝ) < U.card := by linarith
    exact Nat.le_of_lt (by exact_mod_cast h2)
  obtain ⟨S, hSU, hScard⟩ := exists_subset_card_eq hs_le_U
  have hSge : y * U.card ≤ S.card := by
    rw [hScard]; exact Nat.le_ceil _
  by_cases hlow : (indCount pawGraph G S : ℝ) ≤ y ^ (a - 2) * (S.card : ℝ) ^ 4
  · exact Or.inl ⟨S, hSU, hSge, hlow⟩
  push Not at hlow
  -- Pigeonhole over triples (f 0, f 1, f 3) ∈ S × S × S.
  let Triples := S ×ˢ (S ×ˢ S)
  let extSet : V × V × V → Finset (Fin 4 → V) := fun t =>
    (indCopies pawGraph G S).filter fun f => (f 0, f 1, f 3) = t
  have hpart : (indCopies pawGraph G S).card = ∑ t ∈ Triples, (extSet t).card := by
    rw [← card_biUnion]
    · congr 1
      ext f
      simp only [mem_biUnion, extSet, mem_filter, mem_product, Triples]
      constructor
      · intro hf
        have hfS := Fintype.mem_piFinset.mp (mem_filter.mp hf).1
        exact ⟨(f 0, f 1, f 3), ⟨hfS 0, hfS 1, hfS 3⟩, hf, rfl⟩
      · rintro ⟨_, _, hf, _⟩; exact hf
    · intro t₁ _ t₂ _ hne
      change Disjoint (extSet t₁) (extSet t₂)
      rw [Finset.disjoint_left]; intro f h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hTriples_card : Triples.card = S.card ^ 3 := by
    simp only [Triples, card_product]; ring
  have hTriples_ne : Triples.Nonempty := by
    rw [← card_pos, hTriples_card]
    have hSpos : 0 < S.card := by
      have : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hSge
      exact_mod_cast this
    positivity
  obtain ⟨t, htT, ht_max⟩ := exists_max_image Triples (fun t => (extSet t).card) hTriples_ne
  have hmax_gt : y ^ (a - 2) * S.card < ((extSet t).card : ℝ) := by
    have hsum_le : (indCount pawGraph G S : ℝ) ≤ (S.card : ℝ) ^ 3 * ((extSet t).card : ℝ) := by
      have h1 : (indCopies pawGraph G S).card ≤ Triples.card * (extSet t).card := by
        rw [hpart]
        calc ∑ x ∈ Triples, (extSet x).card
            ≤ ∑ _ ∈ Triples, (extSet t).card := sum_le_sum fun x hx => ht_max x hx
          _ = Triples.card * (extSet t).card := by rw [sum_const, smul_eq_mul]
      have h1R : (indCount pawGraph G S : ℝ) ≤ (Triples.card : ℝ) * (extSet t).card := by
        exact_mod_cast h1
      rw [hTriples_card, Nat.cast_pow] at h1R
      exact h1R
    have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le (by positivity) hSge
    have hS3pos : (0 : ℝ) < (S.card : ℝ) ^ 3 := pow_pos hSpos 3
    have hpow4 : y ^ (a - 2) * (S.card : ℝ) ^ 4 = (S.card : ℝ) ^ 3 * (y ^ (a - 2) * S.card) := by
      ring
    nlinarith
  -- Let A = {f 2 | f ∈ extSet t} ⊆ S, and B = {v ∈ U \ S | v non-adj to t.1, t.2.1, t.2.2}.
  let A := (extSet t).image fun f => f 2
  have hA_card : A.card = (extSet t).card := by
    refine card_image_of_injOn fun f₁ hf₁ f₂ hf₂ heq => ?_
    have h1 := (mem_filter.mp hf₁).2
    have h2 := (mem_filter.mp hf₂).2
    have h013 : (f₁ 0, f₁ 1, f₁ 3) = (f₂ 0, f₂ 1, f₂ 3) := h1.trans h2.symm
    ext i
    fin_cases i
    · exact congrArg Prod.fst h013
    · exact congrArg (Prod.fst ∘ Prod.snd) h013
    · exact heq
    · exact congrArg (Prod.snd ∘ Prod.snd) h013
  have hA_sub_S : A ⊆ S := by
    intro u hu
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hu
    exact Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hf).1).1 2
  have hA_ge : y ^ a * U.card ≤ A.card := by
    rw [hA_card]
    have hpow : y ^ a = y * (y ^ (a - 2) * y) := by
      have ha2 : a = (a - 2) + 2 := by omega
      conv_lhs => rw [ha2]
      ring
    have h1 : y ^ (a - 2) * (y * U.card) ≤ y ^ (a - 2) * S.card := by gcongr
    have h2 : y ^ a * U.card ≤ y ^ (a - 2) * (y * U.card) := by
      rw [hpow]
      have hy1 : y ≤ 1 := by linarith
      have : y * (y ^ (a - 2) * y) * U.card ≤ 1 * (y ^ (a - 2) * y) * U.card := by
        gcongr
      linarith
    linarith
  let B := (U \ S).filter fun v => ¬ G.Adj t.1 v ∧ ¬ G.Adj t.2.1 v ∧ ¬ G.Adj t.2.2 v
  have ht1U : t.1 ∈ U := hSU (mem_product.mp htT).1
  have ht2U : t.2.1 ∈ U := hSU (mem_product.mp (mem_product.mp htT).2).1
  have ht3U : t.2.2 ∈ U := hSU (mem_product.mp (mem_product.mp htT).2).2
  have hB_ge : (1 - 5 * y) * U.card ≤ B.card := by
    have hsub : U \ S ⊆ B ∪ U.filter (G.Adj t.1) ∪ U.filter (G.Adj t.2.1) ∪
        U.filter (G.Adj t.2.2) := by
      intro v hv
      have hvU := (mem_sdiff.mp hv).1
      simp only [mem_union, mem_filter, B]
      by_cases h1 : G.Adj t.1 v
      · exact Or.inl (Or.inl (Or.inr ⟨hvU, h1⟩))
      · by_cases h2 : G.Adj t.2.1 v
        · exact Or.inl (Or.inr ⟨hvU, h2⟩)
        · by_cases h3 : G.Adj t.2.2 v
          · exact Or.inr ⟨hvU, h3⟩
          · exact Or.inl (Or.inl (Or.inl ⟨hv, h1, h2, h3⟩))
    have hle : (U \ S).card ≤ B.card + (U.filter (G.Adj t.1)).card +
        (U.filter (G.Adj t.2.1)).card + (U.filter (G.Adj t.2.2)).card := by
      calc (U \ S).card
          ≤ (B ∪ U.filter (G.Adj t.1) ∪ U.filter (G.Adj t.2.1) ∪ U.filter (G.Adj t.2.2)).card :=
            card_le_card hsub
        _ ≤ (B ∪ U.filter (G.Adj t.1) ∪ U.filter (G.Adj t.2.1)).card +
            (U.filter (G.Adj t.2.2)).card := card_union_le _ _
        _ ≤ (B ∪ U.filter (G.Adj t.1)).card + (U.filter (G.Adj t.2.1)).card +
            (U.filter (G.Adj t.2.2)).card :=
              Nat.add_le_add_right (card_union_le (B ∪ U.filter (G.Adj t.1)) (U.filter (G.Adj t.2.1))) _
        _ ≤ B.card + (U.filter (G.Adj t.1)).card + (U.filter (G.Adj t.2.1)).card +
            (U.filter (G.Adj t.2.2)).card :=
              Nat.add_le_add_right (Nat.add_le_add_right (card_union_le B (U.filter (G.Adj t.1))) _) _
    have hcard_eq : (U \ S).card + S.card = U.card := card_sdiff_add_card_eq_card hSU
    have hleR : (U.card : ℝ) - S.card ≤ B.card + ((U.filter (G.Adj t.1)).card : ℝ) +
        ((U.filter (G.Adj t.2.1)).card : ℝ) + ((U.filter (G.Adj t.2.2)).card : ℝ) := by
      have h1 : ((U \ S).card : ℝ) + S.card = U.card := by exact_mod_cast hcard_eq
      have h2 : ((U \ S).card : ℝ) ≤ B.card + ((U.filter (G.Adj t.1)).card : ℝ) +
          ((U.filter (G.Adj t.2.1)).card : ℝ) + ((U.filter (G.Adj t.2.2)).card : ℝ) := by
        exact_mod_cast hle
      linarith
    have hSlt : (S.card : ℝ) < 2 * y * U.card := by
      rw [hScard]
      have := Nat.ceil_lt_add_one (a := y * U.card) (by positivity)
      linarith
    have hd1 := hsp t.1 ht1U
    have hd2 := hsp t.2.1 ht2U
    have hd3 := hsp t.2.2 ht3U
    linarith
  refine Or.inr ⟨A, B, hA_sub_S.trans hSU, (filter_subset _ _).trans sdiff_subset,
    disjoint_of_subset_left hA_sub_S (disjoint_of_subset_right (filter_subset _ _)
      disjoint_sdiff), hA_ge, hB_ge, ?_⟩
  intro u hu v hv
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hu
  obtain ⟨hf_copy, hf_eq⟩ := mem_filter.mp hf
  obtain ⟨hv_sdiff, hn1, hn2, hn3⟩ := mem_filter.mp hv
  have hf0 : f 0 = t.1 := congrArg Prod.fst hf_eq
  have hf1 : f 1 = t.2.1 := congrArg (Prod.fst ∘ Prod.snd) hf_eq
  have hf3 : f 3 = t.2.2 := congrArg (Prod.snd ∘ Prod.snd) hf_eq
  exact bull_free_no_leaf_edge hbf hSU hf_copy (mem_sdiff.mp hv_sdiff).1 (mem_sdiff.mp hv_sdiff).2
    (hf0.symm ▸ hn1) (hf1.symm ▸ hn2) (hf3.symm ▸ hn3)

/-- Elementary convexity bound: `4 ^ (-u) ≤ 1 - u` for `u ∈ [0, 1 / 2]`. -/
private lemma rpow_four_neg_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    (4 : ℝ) ^ (-u) ≤ 1 - u := by
  have h2u : 0 ≤ 2 * u := by linarith
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h4half : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
    rw [Real.rpow_neg h4pos.le, show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
      rw [← Real.sqrt_eq_rpow]; norm_num]
    norm_num
  have hlin : (4 : ℝ) ^ (-u) ≤
      (1 - 2 * u) * (4 : ℝ) ^ (0 : ℝ) + (2 * u) * (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h := convexOn_exp.2 (Set.mem_univ (Real.log 4 * 0))
      (Set.mem_univ (Real.log 4 * (-(1 / 2 : ℝ)))) (by linarith : 0 ≤ 1 - 2 * u) h2u (by ring)
    simp only [smul_eq_mul] at h
    rw [show (1 - 2 * u) * (Real.log 4 * 0) + 2 * u * (Real.log 4 * -(1 / 2)) =
      Real.log 4 * (-u) by ring] at h
    simpa only [Real.rpow_def_of_pos h4pos] using h
  rw [Real.rpow_zero, h4half] at hlin
  linarith

/-- Bull-free Blockade Growth (specialized Lemma 5.2): in a bull-free `y²`-sparse host `U`
(`0 < y ≤ 4⁻⁵`, `2 ≤ a`), either there is `S ⊆ U` with `|S| ≥ y² |U|` and
`indCount pawGraph G S ≤ y ^ (a - 2) * |S| ^ 4`, or there is a completely anticomplete
`(⌈y⁻¹⌉, y ^ (a + 1) * |U|)`-blockade in `U`. -/
private lemma bull_blockade_growth {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    {y : ℝ} {a : ℕ} (hy0 : 0 < y) (hyc : y ≤ (4 : ℝ)⁻¹ ^ 5) (ha : 2 ≤ a)
    (hbf : BullFreeOn G U) (hsp : IsSparseOn G U (y ^ 2)) :
    (∃ S ⊆ U, y ^ 2 * U.card ≤ S.card ∧
      (indCount pawGraph G S : ℝ) ≤ y ^ (a - 2) * (S.card : ℝ) ^ 4) ∨
    (∃ B : Fin (Nat.ceil y⁻¹) → Finset V,
      (∀ i, B i ⊆ U) ∧
      (∀ i, y ^ (a + 1) * U.card ≤ (B i).card) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, ¬ G.Adj u v)) := by
  have hy10 : y ≤ 1 / 10 := by
    have : ((4 : ℝ)⁻¹ ^ 5 : ℝ) = 1 / 1024 := by norm_num
    linarith
  by_cases hU0 : U = ∅
  · subst hU0
    exact Or.inl ⟨∅, Subset.rfl, by simp, by
      have : indCount pawGraph G (∅ : Finset V) = 0 := by
        unfold indCount indCopies
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro f hf
        have := (Fintype.mem_piFinset.mp (mem_filter.mp hf).1) 0
        simp at this
      simp [this]⟩
  have hUne : U.Nonempty := nonempty_iff_ne_empty.mpr hU0
  by_cases hy2U : y ^ 2 * U.card ≤ 1
  · obtain ⟨w, hw⟩ := hUne
    refine Or.inl ⟨{w}, singleton_subset_iff.mpr hw, by simpa using hy2U, ?_⟩
    have hcnt0 : indCount pawGraph G ({w} : Finset V) = 0 := by
      unfold indCount indCopies
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro f hf
      have hfS := Fintype.mem_piFinset.mp (mem_filter.mp hf).1
      have h0 : f 0 = w := mem_singleton.mp (hfS 0)
      have h1 : f 1 = w := mem_singleton.mp (hfS 1)
      exact absurd ((mem_filter.mp hf).2.1 (h0.trans h1.symm)) (by decide)
    rw [hcnt0, Nat.cast_zero]; positivity
  push Not at hy2U
  by_cases hya1U : y ^ (a + 1) * U.card ≤ 1
  · -- Small U case: greedy independent set has size ≥ ⌈y⁻¹⌉, yielding singleton blocks!
    obtain ⟨I, hIU, hIind, hIcard⟩ := greedy_indep G (y ^ 2 * U.card) (by positivity) U hsp
    have hI_ge : Nat.ceil y⁻¹ ≤ I.card := by
      have h1 : (U.card : ℝ) ≤ 2 * (y ^ 2 * U.card) * I.card := by nlinarith
      have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hUne.card_pos
      have h2 : 1 / (2 * y ^ 2) ≤ I.card := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h3 : (Nat.ceil y⁻¹ : ℝ) < y⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h4 : y⁻¹ + 1 ≤ 1 / (2 * y ^ 2) := by
        have : 1 / (2 * y ^ 2) - (y⁻¹ + 1) = (1 - 2 * y - 2 * y ^ 2) / (2 * y ^ 2) := by
          field_simp; ring
        have hnum : 0 ≤ 1 - 2 * y - 2 * y ^ 2 := by nlinarith
        have hdiv : 0 ≤ (1 - 2 * y - 2 * y ^ 2) / (2 * y ^ 2) := by positivity
        linarith
      have h5 : (Nat.ceil y⁻¹ : ℝ) ≤ I.card := by linarith
      exact_mod_cast h5
    obtain ⟨I', hI'I, hI'card⟩ := exists_subset_card_eq hI_ge
    let eI : Fin (Nat.ceil y⁻¹) ≃ I' := (Fintype.equivFinOfCardEq (by simp [hI'card])).symm
    refine Or.inr ⟨fun i => {(eI i).1}, fun i => singleton_subset_iff.mpr (hIU (hI'I (eI i).2)),
      fun i => by simpa using hya1U, ?_, ?_⟩
    · intro i j hij
      rw [disjoint_singleton]
      exact fun heq => hij (eI.injective (Subtype.ext heq))
    · intro i j hij u hu v hv
      rw [mem_singleton.mp hu, mem_singleton.mp hv]
      exact hIind (hI'I (eI i).2) (hI'I (eI j).2) (fun heq => hij (eI.injective (Subtype.ext heq)))
  push Not at hya1U
  -- Main case: grow the blockade step-by-step up to K = ⌈y⁻¹⌉.
  by_contra hboth
  rw [not_or] at hboth
  rcases hboth with ⟨hno_S, hno_B⟩
  let K : ℕ := Nat.ceil y⁻¹
  have hstep : ∀ k ≤ K,
      ∃ (B : Fin k → Finset V) (R : Finset V),
        (∀ i, B i ⊆ U) ∧ R ⊆ U ∧
        (∀ i, y ^ (a + 1) * U.card ≤ (B i).card) ∧
        (1 - 5 * y) ^ k * U.card ≤ R.card ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        (∀ i, Disjoint (B i) R) ∧
        (∀ i j, i ≠ j → ∀ u ∈ B i, ∀ v ∈ B j, ¬ G.Adj u v) ∧
        (∀ i, ∀ u ∈ B i, ∀ v ∈ R, ¬ G.Adj u v) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Fin.elim0, U, fun i => i.elim0, Subset.rfl, fun i => i.elim0, by simp,
        fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hkK
      obtain ⟨B, R, hBU, hRU, hBcard, hRcard, hBdisj, hBRdisj, hBanti, hBRanti⟩ :=
        ih (Nat.le_of_succ_le hkK)
      -- Since k < ⌈y⁻¹⌉, we have k < y⁻¹, hence (1 - 5y)^k ≥ 4^(-5yk) ≥ 4^(-5) ≥ y.
      have hk_lt : (k : ℝ) < y⁻¹ := by
        by_contra hge; push Not at hge
        have : K ≤ k := Nat.ceil_le.mpr hge
        omega
      have h5yk : 5 * y * k ≤ 5 := by
        have : y * k < 1 := by
          have := mul_lt_mul_of_pos_left hk_lt hy0
          rwa [mul_inv_cancel₀ hy0.ne'] at this
        linarith
      have hpow_ge_y : y ≤ (1 - 5 * y) ^ k := by
        have hbase : (4 : ℝ) ^ (-(5 * y)) ≤ 1 - 5 * y :=
          rpow_four_neg_le_one_sub (by positivity) (by linarith)
        have h4pos : (0 : ℝ) < 4 := by norm_num
        calc y ≤ (4 : ℝ)⁻¹ ^ 5 := hyc
          _ = (4 : ℝ) ^ (-(5 : ℝ)) := by
              rw [Real.rpow_neg h4pos.le, inv_pow, ← Real.rpow_natCast]; norm_num
          _ ≤ (4 : ℝ) ^ (-(5 * y * k)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = ((4 : ℝ) ^ (-(5 * y))) ^ k := by
              rw [← Real.rpow_mul_natCast h4pos.le]; congr 1; ring
          _ ≤ (1 - 5 * y) ^ k := pow_le_pow_left₀ (by positivity) hbase k
      have hR_ge_yU : y * U.card ≤ R.card := by
        calc y * U.card ≤ (1 - 5 * y) ^ k * U.card := by gcongr
          _ ≤ R.card := hRcard
      have hR_sp : IsSparseOn G R y := by
        intro v hv
        have h1 : ((R.filter (G.Adj v)).card : ℝ) ≤ ((U.filter (G.Adj v)).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hRU))
        have h2 : ((U.filter (G.Adj v)).card : ℝ) ≤ y ^ 2 * U.card := hsp v (hRU hv)
        calc ((R.filter (G.Adj v)).card : ℝ) ≤ y ^ 2 * U.card := h1.trans h2
          _ = y * (y * U.card) := by ring
          _ ≤ y * R.card := by gcongr
      rcases bull_leaf_lemma G R hy0 hy10 ha (bullFreeOn_mono hbf hRU) hR_sp with
        ⟨S, hSR, hSc, hSpaw⟩ | ⟨A, R', hAR, hR'R, hAR'disj, hAcard, hR'card, hAR'anti⟩
      · exfalso
        have hSge : y ^ 2 * U.card ≤ S.card := by
          calc y ^ 2 * U.card = y * (y * U.card) := by ring
            _ ≤ y * R.card := by gcongr
            _ ≤ S.card := hSc
        exact hno_S ⟨S, hSR.trans hRU, hSge, hSpaw⟩
      · refine ⟨Fin.snoc B A, R', ?_, hR'R.trans hRU, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]; exact hAR.trans hRU
          · simp only [Fin.snoc_castSucc]; exact hBU j
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]
            calc y ^ (a + 1) * U.card = y ^ a * (y * U.card) := by rw [pow_succ]; ring
              _ ≤ y ^ a * R.card := by gcongr
              _ ≤ A.card := hAcard
          · simp only [Fin.snoc_castSucc]; exact hBcard j
        · calc (1 - 5 * y) ^ (k + 1) * U.card
              = (1 - 5 * y) * ((1 - 5 * y) ^ k * U.card) := by rw [pow_succ']; ring
            _ ≤ (1 - 5 * y) * R.card := by gcongr; linarith
            _ ≤ R'.card := hR'card
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ => ?_) j
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            exact (disjoint_of_subset_right hAR (hBRdisj j')).symm
          · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
            · simp only [Fin.snoc_last, Fin.snoc_castSucc]
              exact disjoint_of_subset_right hAR (hBRdisj i')
            · simp only [Fin.snoc_castSucc]
              exact hBdisj i' j' (fun heq => h (congrArg Fin.castSucc heq))
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last]; exact hAR'disj
          · simp only [Fin.snoc_castSucc]; exact disjoint_of_subset_right hR'R (hBRdisj j)
        · intro i j hij u hu v hv
          revert hij u hu v hv
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun h => (h rfl).elim) (fun j' _ u hu v hv => ?_) j
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hu hv
            exact fun hadj => hBRanti j' v hv u (hAR hu) hadj.symm
          · refine Fin.lastCases (fun _ u hu v hv => ?_) (fun j' h u hu v hv => ?_) j
            · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hu hv
              exact hBRanti i' u hu v (hAR hv)
            · simp only [Fin.snoc_castSucc] at hu hv
              exact hBanti i' j' (fun heq => h (congrArg Fin.castSucc heq)) u hu v hv
        · intro i u hu v hv
          revert u hu v hv
          refine Fin.lastCases ?_ (fun j => ?_) i
          · intro u hu v hv
            simp only [Fin.snoc_last] at hu
            exact hAR'anti u hu v hv
          · intro u hu v hv
            simp only [Fin.snoc_castSucc] at hu
            exact hBRanti j u hu v (hR'R hv)
  obtain ⟨B, _, hBU, _, hBcard, _, hBdisj, _, hBanti, _⟩ := hstep K le_rfl
  exact hno_B ⟨B, hBU, hBcard, hBdisj, hBanti⟩

/- ## Part 5: Iterative Sparsification → Bull Dichotomy -/

/-- Single iterative-sparsification step advancing from `Sᵢ` to `Sᵢ₊₁` when no pure blockade exists. -/
private lemma bull_iter_step (c : ℝ) (d a b i : ℕ)
    (hc_eq : c = (4 : ℝ)⁻¹ ^ 5) (hd17 : 17 ≤ d) (ha_eq : a = 10 * d ^ 2)
    (hb_eq : b = a + 4 * d + 1) (hi1' : 1 ≤ i)
    {V : Type} [DecidableEq V] (G : SimpleGraph V) (U Si : Finset V)
    (hbf : BullFreeOn G U) (hSiU : Si ⊆ U)
    (hSicard : c ^ (4 * d ^ i) * U.card ≤ Si.card)
    (hSires : IsRestricted G Si (c ^ (2 * d ^ (i - 1))))
    (hy_big : 1 < (c ^ (d ^ (i - 1))) ^ (2 * b * d) * U.card)
    (hno_blk : ∀ k : ℕ, 2 ≤ k → 1 ≤ (U.card : ℝ) / (k : ℝ) ^ b →
      ¬ PureBlockade G U k ((U.card : ℝ) / (k : ℝ) ^ b)) :
    ∃ S' ⊆ U, c ^ (4 * d ^ (i + 1)) * U.card ≤ S'.card ∧
      IsRestricted G S' (c ^ (2 * d ^ i)) := by
  have hc0 : 0 < c := by rw [hc_eq]; positivity
  have hc_lt_half : c < 1 / 2 := by rw [hc_eq]; norm_num
  have hc_lt1 : c < 1 := by rw [hc_eq]; norm_num
  have hb1 : 1 ≤ b := by omega
  have hpaw : IsViral pawGraph d := isViral_mono isViral_paw hd17
  have hpawc : IsViral pawGraphᶜ d := isViral_mono isViral_paw_compl hd17
  let y : ℝ := c ^ (d ^ (i - 1))
  have hy0 : 0 < y := pow_pos hc0 _
  have hyc : y ≤ c := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hc0.le hc_lt1.le (Nat.one_le_pow (i - 1) d (by omega))
  have hy2_eq : y ^ 2 = c ^ (2 * d ^ (i - 1)) := by
    simp only [y, ← pow_mul]; congr 1; ring
  have hSicard_y : y ^ (4 * d) * U.card ≤ Si.card := by
    have : y ^ (4 * d) = c ^ (4 * d ^ i) := by
      simp only [y, ← pow_mul]
      congr 1
      have : d ^ (i - 1) * d = d ^ i := by
        conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      calc d ^ (i - 1) * (4 * d) = 4 * (d ^ (i - 1) * d) := by ring
        _ = 4 * d ^ i := by rw [this]
    rwa [this]
  have hreject_blk : ∀ (G' : SimpleGraph V),
      (∀ k w, PureBlockade G' Si k w → PureBlockade G U k w) →
      ¬ ∃ B : Fin (Nat.ceil y⁻¹) → Finset V,
          (∀ j, B j ⊆ Si) ∧
          (∀ j, y ^ (a + 1) * Si.card ≤ (B j).card) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
          (∀ j₁ j₂, j₁ ≠ j₂ → ∀ u ∈ B j₁, ∀ v ∈ B j₂, ¬ G'.Adj u v) := by
    intro G' hlift ⟨B, hBS, hBcard, hBdisj, hBanti⟩
    let k := Nat.ceil y⁻¹
    have hk2 : 2 ≤ k := by
      have h1 : (2 : ℝ) ≤ y⁻¹ := by
        have : (1 / 2 : ℝ) ≥ y := hyc.trans hc_lt_half.le
        rw [le_inv_comm₀ (by norm_num) hy0]; linarith
      exact_mod_cast le_trans h1 (Nat.le_ceil y⁻¹)
    have hky : (1 : ℝ) / k ≤ y := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      rw [div_le_iff₀ hkpos]
      have : y⁻¹ ≤ k := Nat.le_ceil y⁻¹
      have := mul_le_mul_of_nonneg_left this hy0.le
      rwa [mul_inv_cancel₀ hy0.ne'] at this
    have hwidth_le : (U.card : ℝ) / (k : ℝ) ^ b ≤ y ^ (a + 1) * Si.card := by
      calc (U.card : ℝ) / (k : ℝ) ^ b
          = ((1 : ℝ) / k) ^ b * U.card := by rw [div_pow, one_pow, one_div_mul_eq_div]
        _ ≤ y ^ b * U.card := by gcongr
        _ = y ^ (a + 1) * (y ^ (4 * d) * U.card) := by
            rw [hb_eq, ← mul_assoc, ← pow_add]; congr 2; ring
        _ ≤ y ^ (a + 1) * Si.card := by gcongr
    have h1_le_w : 1 ≤ (U.card : ℝ) / (k : ℝ) ^ b := by
      have hk_le : (k : ℝ) ≤ 2 * y⁻¹ := by
        have h1 : (k : ℝ) < y⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : (1 : ℝ) ≤ y⁻¹ := by
          rw [le_inv_comm₀ zero_lt_one hy0, inv_one]; exact hyc.trans hc_lt1.le
        linarith
      have hkb_le : (k : ℝ) ^ b ≤ (2 * y⁻¹) ^ b :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le b
      have h2b_le : (2 : ℝ) ^ b * y ^ (2 * b * d) ≤ y ^ b := by
        have h1 : (2 : ℝ) ^ b ≤ (c⁻¹) ^ (b * (2 * d - 1)) := by
          have hc_inv : (2 : ℝ) ≤ c⁻¹ := by rw [hc_eq]; norm_num
          calc (2 : ℝ) ^ b ≤ (c⁻¹) ^ b := pow_le_pow_left₀ (by norm_num) hc_inv b
            _ ≤ (c⁻¹) ^ (b * (2 * d - 1)) :=
                pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right b (by omega))
        have h2 : y ^ (b * (2 * d - 1)) ≤ c ^ (b * (2 * d - 1)) :=
          pow_le_pow_left₀ hy0.le hyc _
        have h3 : (2 : ℝ) ^ b * y ^ (b * (2 * d - 1)) ≤ 1 := by
          calc (2 : ℝ) ^ b * y ^ (b * (2 * d - 1))
              ≤ (c⁻¹) ^ (b * (2 * d - 1)) * c ^ (b * (2 * d - 1)) := by gcongr
            _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc0.ne', one_pow]
        have hexp : 2 * b * d = b + b * (2 * d - 1) := by
          have h2d : 2 * d = 1 + (2 * d - 1) := by omega
          calc 2 * b * d = b * (2 * d) := by ring
            _ = b * (1 + (2 * d - 1)) := by conv_lhs => rw [h2d]
            _ = b + b * (2 * d - 1) := by ring
        calc (2 : ℝ) ^ b * y ^ (2 * b * d)
            = ((2 : ℝ) ^ b * y ^ (b * (2 * d - 1))) * y ^ b := by rw [hexp, pow_add]; ring
          _ ≤ 1 * y ^ b := by gcongr
          _ = y ^ b := one_mul _
      have hkb_le_U : (k : ℝ) ^ b ≤ U.card := by
        have hyb_pos : (0 : ℝ) < y ^ b := pow_pos hy0 b
        have h1 : (2 * y⁻¹) ^ b = (2 : ℝ) ^ b / y ^ b := by rw [mul_pow, inv_pow, div_eq_mul_inv]
        have h2 : (2 : ℝ) ^ b / y ^ b ≤ (U.card : ℝ) := by
          rw [div_le_iff₀ hyb_pos]
          have h3 : (2 : ℝ) ^ b * y ^ (2 * b * d) * U.card ≤ y ^ b * U.card := by gcongr
          have h4 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ b * (y ^ (2 * b * d) * U.card) := by
            have h2bp : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
            have := mul_lt_mul_of_pos_left hy_big h2bp
            linarith
          linarith
        linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ b)]
      linarith
    have hpb : PureBlockade G' Si k ((U.card : ℝ) / (k : ℝ) ^ b) :=
      ⟨B, hBS, fun j => hwidth_le.trans (hBcard j), hBdisj, Or.inl hBanti⟩
    exact hno_blk k hk2 h1_le_w (hlift k _ hpb)
  have hadvance : ∀ (H_target : SimpleGraph (Fin 4)), IsViral H_target d →
      (∃ S ⊆ Si, y ^ 2 * Si.card ≤ S.card ∧
        (indCount H_target G S : ℝ) ≤ y ^ (a - 2) * (S.card : ℝ) ^ 4) →
      ∃ S' ⊆ U, c ^ (4 * d ^ (i + 1)) * U.card ≤ S'.card ∧
        IsRestricted G S' (c ^ (2 * d ^ i)) := by
    rintro H_target hvir ⟨S, hSSi, hScard, hSpaw⟩
    let ε' : ℝ := y ^ (2 * d)
    have hε'0 : 0 < ε' := pow_pos hy0 _
    have hε'half : ε' < 1 / 2 := by
      calc ε' = y ^ (2 * d) := rfl
        _ ≤ c ^ (2 * d) := pow_le_pow_left₀ hy0.le hyc _
        _ ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc_lt1.le (by omega)
        _ < 1 / 2 := by simpa using hc_lt_half
    have hε'_eq : ε' = c ^ (2 * d ^ i) := by
      simp only [ε', y, ← pow_mul]
      congr 1
      have : d ^ (i - 1) * d = d ^ i := by
        conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      calc d ^ (i - 1) * (2 * d) = 2 * (d ^ (i - 1) * d) := by ring
        _ = 2 * d ^ i := by rw [this]
    have hpow_a2 : y ^ (a - 2) ≤ (ε' ^ d) ^ 4 := by
      simp only [ε', ← pow_mul]
      refine pow_le_pow_of_le_one hy0.le (hyc.trans hc_lt1.le) ?_
      have : 8 * d ^ 2 ≤ a - 2 := by
        have : 2 ≤ 2 * d ^ 2 := by
          have : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d (by omega)
          omega
        omega
      calc 2 * d * d * 4 = 8 * d ^ 2 := by ring
        _ ≤ a - 2 := this
    have hSpaw' : (indCount H_target G S : ℝ) ≤ (ε' ^ d * S.card) ^ 4 := by
      rw [mul_pow]
      exact hSpaw.trans (mul_le_mul_of_nonneg_right hpow_a2 (by positivity))
    obtain ⟨S', hS'S, hS'card, hS'res⟩ := hvir ε' hε'0 hε'half G S hSpaw'
    refine ⟨S', hS'S.trans (hSSi.trans hSiU), ?_, hε'_eq ▸ hS'res⟩
    have hS'ge : c ^ (4 * d ^ (i + 1)) * U.card ≤ ε' ^ d * (y ^ 2 * Si.card) := by
      have h1 : ε' ^ d * y ^ 2 = c ^ ((2 * d ^ 2 + 2) * d ^ (i - 1)) := by
        simp only [ε', y, ← pow_mul, ← pow_add]
        congr 1; ring
      have h2 : c ^ (3 * d ^ (i + 1)) ≤ ε' ^ d * y ^ 2 := by
        rw [h1]
        refine pow_le_pow_of_le_one hc0.le hc_lt1.le ?_
        have hdi : d ^ (i + 1) = d ^ 2 * d ^ (i - 1) := by
          have : i + 1 = 2 + (i - 1) := by omega
          rw [this, pow_add]
        rw [hdi]
        have h2le : 2 ≤ d ^ 2 := by
          have := Nat.pow_le_pow_left hd17 2; omega
        have : 2 * d ^ 2 + 2 ≤ 3 * d ^ 2 := by omega
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ this
      have h3 : c ^ (4 * d ^ (i + 1)) ≤ c ^ (3 * d ^ (i + 1)) * c ^ (4 * d ^ i) := by
        rw [← pow_add]
        refine pow_le_pow_of_le_one hc0.le hc_lt1.le ?_
        have : 4 * d ^ i ≤ d * d ^ i := Nat.mul_le_mul_right _ (by omega)
        rw [pow_succ']
        omega
      calc c ^ (4 * d ^ (i + 1)) * U.card
          ≤ c ^ (3 * d ^ (i + 1)) * (c ^ (4 * d ^ i) * U.card) := by
            rw [← mul_assoc]; gcongr
        _ ≤ (ε' ^ d * y ^ 2) * Si.card := by gcongr
        _ = ε' ^ d * (y ^ 2 * Si.card) := by ring
    exact hS'ge.trans (le_trans (mul_le_mul_of_nonneg_left hScard (by positivity)) hS'card)
  have ha2 : 2 ≤ a := by
    have := Nat.pow_le_pow_left hd17 2; omega
  have hyc4 : y ≤ (4 : ℝ)⁻¹ ^ 5 := hc_eq ▸ hyc
  rcases hSires with hspG | hspGc
  · rcases bull_blockade_growth G Si hy0 hyc4 ha2 (bullFreeOn_mono hbf hSiU)
      (hy2_eq ▸ hspG) with hlow | hblk
    · exact hadvance pawGraph hpaw hlow
    · exfalso
      exact hreject_blk G (fun k w ⟨B, hBS, hw, hdisj, hpart⟩ =>
        ⟨B, fun j => (hBS j).trans hSiU, hw, hdisj, hpart⟩) hblk
  · rcases bull_blockade_growth Gᶜ Si hy0 hyc4 ha2
      (bullFreeOn_compl (bullFreeOn_mono hbf hSiU)) (hy2_eq ▸ hspGc) with hlow | hblk
    · obtain ⟨S, hSSi, hSc, hSpaw⟩ := hlow
      rw [← indCount_compl] at hSpaw
      exact hadvance pawGraphᶜ hpawc ⟨S, hSSi, hSc, hSpaw⟩
    · exfalso
      exact hreject_blk Gᶜ (fun k w hpb =>
        let ⟨B, hBS, hw, hdisj, hpart⟩ := pureBlockade_compl hpb
        ⟨B, fun j => (hBS j).trans hSiU, hw, hdisj, hpart⟩) hblk

/-- Core iterative sparsification step for fixed parameters `c, c', d, a, b`. -/
private lemma bull_dichotomy_core (c c' : ℝ) (d a b : ℕ)
    (hc_eq : c = (4 : ℝ)⁻¹ ^ 5) (hd17 : 17 ≤ d) (ha_eq : a = 10 * d ^ 2)
    (hb_eq : b = a + 4 * d + 1) (hcd_le : c ^ d ≤ c')
    (hrodl : ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
      BullFreeOn G U → ∃ S ⊆ U, c' * U.card ≤ S.card ∧ IsRestricted G S (c ^ 2))
    {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (hbf : BullFreeOn G U) (hUbig : 4 ^ (10 * b * d) < U.card) :
    (∃ I ⊆ U, (G.IsIndepSet (I : Set V) ∨ G.IsClique (I : Set V)) ∧
      U.card ≤ (2 * I.card) ^ (b * d)) ∨
    (∃ k : ℕ, 2 ≤ k ∧ 1 ≤ (U.card : ℝ) / (k : ℝ) ^ b ∧
      PureBlockade G U k ((U.card : ℝ) / (k : ℝ) ^ b)) := by
  have hc0 : 0 < c := by rw [hc_eq]; positivity
  have hc_lt1 : c < 1 := by rw [hc_eq]; norm_num
  have hb1 : 1 ≤ b := by omega
  have hU1 : 1 ≤ U.card := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hUbig)
  have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU1
  have hU_gt1 : 1 < c ^ (2 * b * d) * U.card := by
    have h4pow : c ^ (2 * b * d) = ((4 ^ (10 * b * d) : ℕ) : ℝ)⁻¹ := by
      rw [hc_eq]
      simp only [inv_pow, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      congr 2; ring
    rw [h4pow, inv_mul_eq_div, one_lt_div (by positivity)]
    exact_mod_cast hUbig
  have hex_m : ∃ m : ℕ, 1 ≤ m ∧ (c ^ (d ^ (m - 1))) ^ (2 * b * d) * U.card ≤ 1 := by
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hUpos) hc_lt1
    have hpow_ge : ∀ n : ℕ, n ≤ d ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hd2 : 2 ≤ d := by omega
        calc k + 1 ≤ d ^ k + 1 := Nat.add_le_add_right ih 1
          _ ≤ d ^ k + d ^ k := Nat.add_le_add_left (Nat.one_le_pow k d (by omega)) _
          _ = 2 * d ^ k := by ring
          _ ≤ d * d ^ k := Nat.mul_le_mul_right _ hd2
          _ = d ^ (k + 1) := by rw [pow_succ']
    refine ⟨r + 1, by omega, ?_⟩
    have hc_le : (c ^ (d ^ r)) ^ (2 * b * d) ≤ c ^ r := by
      rw [← pow_mul]
      refine pow_le_pow_of_le_one hc0.le hc_lt1.le ?_
      calc r ≤ d ^ r := hpow_ge r
        _ ≤ d ^ r * (2 * b * d) := Nat.le_mul_of_pos_right _ (by positivity)
    have h1 : c ^ r * U.card < 1 := by
      have := mul_lt_mul_of_pos_right hr hUpos
      rwa [inv_mul_cancel₀ hUpos.ne'] at this
    calc (c ^ (d ^ (r + 1 - 1))) ^ (2 * b * d) * U.card
        = (c ^ (d ^ r)) ^ (2 * b * d) * U.card := by simp
      _ ≤ c ^ r * U.card := by gcongr
      _ ≤ 1 := h1.le
  let m : ℕ := Nat.find hex_m
  have hm_spec : 1 ≤ m ∧ (c ^ (d ^ (m - 1))) ^ (2 * b * d) * U.card ≤ 1 := Nat.find_spec hex_m
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hspec := hm_spec.2
    rw [hm1] at hspec
    simp only [Nat.sub_self, pow_zero, pow_one] at hspec
    linarith
  have hm_min : ∀ i, 1 ≤ i → i < m → 1 < (c ^ (d ^ (i - 1))) ^ (2 * b * d) * U.card := by
    intro i hi1 him
    by_contra hle; push Not at hle
    exact Nat.find_min hex_m him ⟨hi1, hle⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hno_hom, hno_blk⟩
  have hchain : ∀ i, 1 ≤ i → i ≤ m →
      ∃ S ⊆ U, c ^ (4 * d ^ i) * U.card ≤ S.card ∧
        IsRestricted G S (c ^ (2 * d ^ (i - 1))) := by
    intro i hi1 him
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨S₁, hS₁U, hS₁c, hS₁r⟩ := hrodl G U hbf
        refine ⟨S₁, hS₁U, ?_, by simpa using hS₁r⟩
        have hpow : c ^ (4 * d ^ 1) ≤ c ^ d :=
          pow_le_pow_of_le_one hc0.le hc_lt1.le (by simp only [pow_one]; omega)
        calc c ^ (4 * d ^ 1) * U.card ≤ c ^ d * U.card := by gcongr
          _ ≤ c' * U.card := by gcongr
          _ ≤ S₁.card := hS₁c
      · have hi1' : 1 ≤ i := by omega
        have him' : i < m := by omega
        obtain ⟨Si, hSiU, hSicard, hSires⟩ := ih hi1' (le_of_lt him')
        exact bull_iter_step c d a b i hc_eq hd17 ha_eq hb_eq hi1' G U Si hbf hSiU
          hSicard hSires (hm_min i hi1' him') hno_blk
  -- Now inspect S_m!
  obtain ⟨Sm, hSmU, hSmcard, hSmres⟩ := hchain m (by omega) le_rfl
  let ym : ℝ := c ^ (d ^ (m - 1))
  have hym0 : 0 < ym := pow_pos hc0 _
  have hym1 : ym ≤ 1 := pow_le_one₀ hc0.le hc_lt1.le
  have hym_le : ym ^ (2 * b * d) * U.card ≤ 1 := hm_spec.2
  have hym_prev : 1 < (c ^ (d ^ (m - 2))) ^ (2 * b * d) * U.card :=
    hm_min (m - 1) (by omega) (by omega)
  have hym_2b_gt : 1 < ym ^ (2 * b) * U.card := by
    have hpow_d : d ^ (m - 1) = d ^ (m - 2) * d := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
    have heq : ym ^ (2 * b) = (c ^ (d ^ (m - 2))) ^ (2 * b * d) := by
      calc ym ^ (2 * b) = c ^ (d ^ (m - 1) * (2 * b)) := by rw [← pow_mul]
        _ = c ^ (d ^ (m - 2) * (2 * b * d)) := by
            rw [hpow_d, mul_assoc, mul_comm d (2 * b)]
        _ = (c ^ (d ^ (m - 2))) ^ (2 * b * d) := by rw [pow_mul]
    rwa [heq]
  have hSmcard_y : ym ^ (4 * d) * U.card ≤ Sm.card := by
    have : ym ^ (4 * d) = c ^ (4 * d ^ m) := by
      simp only [ym, ← pow_mul]
      congr 1
      have : d ^ (m - 1) * d = d ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      calc d ^ (m - 1) * (4 * d) = 4 * (d ^ (m - 1) * d) := by ring
        _ = 4 * d ^ m := by rw [this]
    rwa [this]
  have hSm_sq_gt : (U.card : ℝ) < (Sm.card : ℝ) ^ 2 := by
    have hpow : ym ^ (2 * b) ≤ ym ^ (8 * d) :=
      pow_le_pow_of_le_one hym0.le hym1 (by rw [hb_eq, ha_eq]; omega)
    calc (U.card : ℝ) = 1 * (U.card : ℝ) := (one_mul _).symm
      _ < (ym ^ (2 * b) * U.card) * U.card := mul_lt_mul_of_pos_right hym_2b_gt hUpos
      _ = ym ^ (2 * b) * (U.card : ℝ) ^ 2 := by ring
      _ ≤ ym ^ (8 * d) * (U.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (ym ^ (4 * d) * U.card) ^ 2 := by ring
      _ ≤ (Sm.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hSmcard_y 2
  have hym2_eq : ym ^ 2 = c ^ (2 * d ^ (m - 1)) := by
    rw [← pow_mul, mul_comm (d ^ (m - 1)) 2]
  -- Apply greedy independent set to G[Sm] or Gᶜ[Sm].
  have hfinish : ∀ (I : Finset V), I ⊆ Sm →
      (G.IsIndepSet (I : Set V) ∨ G.IsClique (I : Set V)) →
      (Sm.card : ℝ) ≤ (ym ^ 2 * Sm.card + 1) * I.card → False := by
    intro I hISm hIhom hIcard
    have hpow_ge : (U.card : ℝ) ≤ (2 * (I.card : ℝ)) ^ (b * d) := by
      by_cases hcase : ym ^ 2 * Sm.card ≤ 1
      · have h2I : (Sm.card : ℝ) ≤ 2 * I.card := by
          have h1 : (ym ^ 2 * Sm.card + 1) * I.card ≤ 2 * I.card :=
            mul_le_mul_of_nonneg_right (by linarith only [hcase]) (Nat.cast_nonneg _)
          linarith only [hIcard, h1]
        have hbd2 : 2 ≤ b * d := by
          have := Nat.mul_le_mul hb1 hd17
          omega
        have h2I_ge1 : (1 : ℝ) ≤ 2 * I.card := by
          have h1 : (1 : ℝ) < (Sm.card : ℝ) ^ 2 :=
            lt_of_le_of_lt (by exact_mod_cast hU1) hSm_sq_gt
          have hSm_gt1 : (1 : ℝ) < Sm.card := by
            by_contra hle; push Not at hle
            have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Sm.card) hle 2
            rw [one_pow] at hsq
            linarith only [h1, hsq]
          linarith only [h2I, hSm_gt1]
        calc (U.card : ℝ) ≤ (Sm.card : ℝ) ^ 2 := hSm_sq_gt.le
          _ ≤ (2 * (I.card : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2I 2
          _ ≤ (2 * (I.card : ℝ)) ^ (b * d) := pow_le_pow_right₀ h2I_ge1 hbd2
      · push Not at hcase
        have hSm_pos : (0 : ℝ) < Sm.card := lt_of_lt_of_le (by positivity) hSmcard_y
        have h2I_ym : 1 ≤ (2 * (I.card : ℝ)) * ym ^ 2 := by
          have h1 : (Sm.card : ℝ) ≤ (2 * (ym ^ 2 * Sm.card)) * I.card :=
            le_trans hIcard (mul_le_mul_of_nonneg_right (by linarith only [hcase]) (Nat.cast_nonneg _))
          have h2 : (Sm.card : ℝ) * 1 ≤ (Sm.card : ℝ) * ((2 * (I.card : ℝ)) * ym ^ 2) := by
            have heq : (2 * (ym ^ 2 * Sm.card)) * I.card =
                (Sm.card : ℝ) * ((2 * (I.card : ℝ)) * ym ^ 2) := by ring
            linarith only [h1, heq]
          exact le_of_mul_le_mul_left h2 hSm_pos
        have hpow_bd : 1 ≤ (2 * (I.card : ℝ)) ^ (b * d) * ym ^ (2 * b * d) := by
          have := pow_le_pow_left₀ zero_le_one h2I_ym (b * d)
          rw [one_pow, mul_pow, ← pow_mul] at this
          simpa only [show 2 * (b * d) = 2 * b * d by ring] using this
        have hmul_le : (U.card : ℝ) * ym ^ (2 * b * d) ≤
            (2 * (I.card : ℝ)) ^ (b * d) * ym ^ (2 * b * d) := by
          linarith only [hym_le, hpow_bd]
        exact le_of_mul_le_mul_right hmul_le (pow_pos hym0 _)
    have hnat : U.card ≤ (2 * I.card) ^ (b * d) := by exact_mod_cast hpow_ge
    exact (hno_hom I (hISm.trans hSmU) hIhom).not_ge hnat
  rcases hSmres with hspG | hspGc
  · obtain ⟨I, hISm, hIind, hIcard⟩ := greedy_indep G (ym ^ 2 * Sm.card) (by positivity) Sm
      (hym2_eq ▸ hspG)
    exact hfinish I hISm (Or.inl hIind) hIcard
  · obtain ⟨I, hISm, hIind, hIcard⟩ := greedy_indep Gᶜ (ym ^ 2 * Sm.card) (by positivity) Sm
      (hym2_eq ▸ hspGc)
    have hIcl : G.IsClique (I : Set V) := by
      intro u hu v hv hne
      by_contra hna
      exact hIind hu hv hne ⟨hne, hna⟩
    exact hfinish I hISm (Or.inr hIcl) hIcard

/-- Bull Dichotomy: there exist positive integers `d` and `b` such that for every bull-free `(G, U)`
with `4 ^ (10 * b * d) < U.card`, either `G[U]` has an independent set or clique `I` with
`U.card ≤ (2 * I.card) ^ (b * d)`, or `G[U]` has a completely complete/anticomplete blockade of
length `k ≥ 2` and width `w ≥ U.card / k ^ b` with `1 ≤ w`. -/
private lemma bull_dichotomy :
    ∃ d b : ℕ, 17 ≤ d ∧ 1 ≤ b ∧
      ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
        BullFreeOn G U →
        4 ^ (10 * b * d) < U.card →
        (∃ I ⊆ U, (G.IsIndepSet (I : Set V) ∨ G.IsClique (I : Set V)) ∧
          U.card ≤ (2 * I.card) ^ (b * d)) ∨
        (∃ k : ℕ, 2 ≤ k ∧ 1 ≤ (U.card : ℝ) / (k : ℝ) ^ b ∧
          PureBlockade G U k ((U.card : ℝ) / (k : ℝ) ^ b)) := by
  let c : ℝ := (4 : ℝ)⁻¹ ^ 5
  have hc0 : 0 < c := by positivity
  have hc_lt1 : c < 1 := by norm_num [c]
  obtain ⟨c', hc'0, hrodl⟩ := rodl_bull_free (c ^ 2) (by positivity) (by norm_num [c])
  obtain ⟨d0, hd0⟩ := exists_pow_lt_of_lt_one hc'0 hc_lt1
  let d : ℕ := max 17 d0
  have hd17 : 17 ≤ d := le_max_left _ _
  have hcd_le : c ^ d ≤ c' :=
    (pow_le_pow_of_le_one hc0.le hc_lt1.le (le_max_right 17 d0)).trans hd0.le
  let a : ℕ := 10 * d ^ 2
  let b : ℕ := a + 4 * d + 1
  exact ⟨d, b, hd17, by omega, fun G U hbf hUbig =>
    bull_dichotomy_core c c' d a b rfl hd17 rfl rfl hcd_le hrodl G U hbf hUbig⟩

/- ## Part 6: Pure Blockade Induction → Polynomial Erdős–Hajnal Bound -/

/-- Ceiling-square inequality: for all integers `2 ≤ k < s`, `k * ⌈s / k⌉² ≤ s²`. -/
private lemma mul_ceil_div_sq_le {k s : ℕ} (hk : 2 ≤ k) (hks : k < s) :
    k * ((s + k - 1) / k) ^ 2 ≤ s ^ 2 := by
  let s' := (s + k - 1) / k
  have hks' : k * s' ≤ s + k - 1 := Nat.mul_div_le (s + k - 1) k
  by_cases hk2 : k = 2
  · subst hk2
    change 2 * s' ^ 2 ≤ s ^ 2
    have h2s' : 2 * s' ≤ s + 1 := by omega
    nlinarith
  · by_cases hk3 : k = 3
    · subst hk3
      change 3 * s' ^ 2 ≤ s ^ 2
      have h3s' : 3 * s' ≤ s + 2 := by omega
      nlinarith
    · have hk4 : 4 ≤ k := by omega
      have h1 : k * s' ≤ 2 * s := by omega
      have h2 : k ^ 2 * s' ^ 2 ≤ 4 * s ^ 2 := by
        have := Nat.pow_le_pow_left h1 2
        rw [mul_pow, mul_pow] at this
        simpa using this
      have h3 : 4 * s ^ 2 ≤ k * s ^ 2 := Nat.mul_le_mul_right (s ^ 2) hk4
      have h4 : k * (k * s' ^ 2) ≤ k * s ^ 2 := by linarith
      exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- Strong induction converting the Bull Dichotomy into a polynomial Ramsey bound. -/
private lemma bull_ramsey_poly (d b : ℕ) (hd : 17 ≤ d) (hb : 1 ≤ b)
    (hdich : ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
      BullFreeOn G U → 4 ^ (10 * b * d) < U.card →
      (∃ I ⊆ U, (G.IsIndepSet (I : Set V) ∨ G.IsClique (I : Set V)) ∧
        U.card ≤ (2 * I.card) ^ (b * d)) ∨
      (∃ k : ℕ, 2 ≤ k ∧ 1 ≤ (U.card : ℝ) / (k : ℝ) ^ b ∧
        PureBlockade G U k ((U.card : ℝ) / (k : ℝ) ^ b))) :
    ∀ (m s t : ℕ), s + t = m → 1 ≤ s → 1 ≤ t →
      ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) (U : Finset V),
        BullFreeOn G U →
        (4 ^ (10 * b * d) + 1) * (2 * s * t) ^ (2 * b * d) ≤ U.card →
        HasIndep G U s ∨ HasClique G U t := by
  let M₀ : ℕ := 4 ^ (10 * b * d) + 1
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro s t hst hs1 ht1 V _ G U hbf hUcard
    by_cases hs : s = 1
    · left
      have hpos : 0 < U.card := lt_of_lt_of_le (by positivity) hUcard
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      exact ⟨{v}, singleton_subset_iff.mpr hv, by simp [hs], by simp [SimpleGraph.IsIndepSet]⟩
    · by_cases ht : t = 1
      · right
        have hpos : 0 < U.card := lt_of_lt_of_le (by positivity) hUcard
        obtain ⟨v, hv⟩ := card_pos.mp hpos
        exact ⟨{v}, singleton_subset_iff.mpr hv, by simp [ht], by simp [SimpleGraph.IsClique]⟩
      · have hs2 : 2 ≤ s := by omega
        have ht2 : 2 ≤ t := by omega
        have hUbig : 4 ^ (10 * b * d) < U.card := by
          have h1 : 1 ≤ (2 * s * t) ^ (2 * b * d) := Nat.one_le_pow _ _ (by positivity)
          have h2 : M₀ ≤ M₀ * (2 * s * t) ^ (2 * b * d) := Nat.le_mul_of_pos_right M₀ h1
          have h3 : 4 ^ (10 * b * d) + 1 ≤ U.card := le_trans h2 hUcard
          omega
        rcases hdich G U hbf hUbig with ⟨I, hIU, hIhom, hIpow⟩ | ⟨k, hk2, h1w, B, hBU, hBw, hBdisj, hBtype⟩
        · -- Case A: large homogeneous set I directly.
          have hst_sq : ((2 * s * t) ^ 2) ^ (b * d) ≤ (2 * I.card) ^ (b * d) := by
            have h1 : ((2 * s * t) ^ 2) ^ (b * d) = (2 * s * t) ^ (2 * b * d) := by
              rw [← pow_mul]; congr 1; ring
            have h2 : (2 * s * t) ^ (2 * b * d) ≤ M₀ * (2 * s * t) ^ (2 * b * d) :=
              Nat.le_mul_of_pos_left _ (by positivity)
            calc ((2 * s * t) ^ 2) ^ (b * d) = (2 * s * t) ^ (2 * b * d) := h1
              _ ≤ M₀ * (2 * s * t) ^ (2 * b * d) := h2
              _ ≤ U.card := hUcard
              _ ≤ (2 * I.card) ^ (b * d) := hIpow
          have hbase : (2 * s * t) ^ 2 ≤ 2 * I.card := by
            by_contra hgt; push Not at hgt
            exact hst_sq.not_gt (Nat.pow_lt_pow_left hgt (by positivity : b * d ≠ 0))
          have hsq_eq : (2 * s * t) ^ 2 = 4 * s ^ 2 * t ^ 2 := by ring
          have hsI : s ≤ I.card := by
            have h1 : s ≤ s ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right s (by omega)
            have h2 : 4 ≤ 4 * t ^ 2 := Nat.le_mul_of_pos_right 4 (by positivity)
            have h3 : 4 * s ≤ 4 * s ^ 2 * t ^ 2 := by
              calc 4 * s = s * 4 := by ring
                _ ≤ s ^ 2 * (4 * t ^ 2) := Nat.mul_le_mul h1 h2
                _ = 4 * s ^ 2 * t ^ 2 := by ring
            omega
          have htI : t ≤ I.card := by
            have h1 : t ≤ t ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right t (by omega)
            have h2 : 4 ≤ 4 * s ^ 2 := Nat.le_mul_of_pos_right 4 (by positivity)
            have h3 : 4 * t ≤ 4 * s ^ 2 * t ^ 2 := by
              calc 4 * t = (4 : ℕ) * t := rfl
                _ ≤ (4 * s ^ 2) * t ^ 2 := Nat.mul_le_mul h2 h1
                _ = 4 * s ^ 2 * t ^ 2 := by ring
            omega
          rcases hIhom with hind | hcl
          · exact Or.inl ⟨I, hIU, hsI, hind⟩
          · exact Or.inr ⟨I, hIU, htI, hcl⟩
        · -- Case B: pure blockade (anticomplete or complete).
          have hBnat : ∀ i, U.card ≤ k ^ b * (B i).card := fun i => by
            have h := hBw i
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ b)] at h
            have : (U.card : ℝ) ≤ ((k ^ b * (B i).card : ℕ) : ℝ) := by
              push_cast; linarith
            exact_mod_cast this
          have hBpos : ∀ i, 1 ≤ (B i).card := fun i => by
            have : (1 : ℝ) ≤ (B i).card := h1w.trans (hBw i)
            exact_mod_cast this
          rcases hBtype with hanti | hcomp
          · -- Completely anticomplete blockade.
            by_cases hsk : s ≤ k
            · left
              have hpick : ∀ i : Fin k, ∃ v, v ∈ B i := fun i => card_pos.mp (hBpos i)
              choose f hf using hpick
              have hfinj : Function.Injective f := fun i j hij => by
                by_contra hne
                exact Finset.disjoint_left.mp (hBdisj i j hne) (hf i) (hij ▸ hf j)
              refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
              · intro x hx
                obtain ⟨i, _, rfl⟩ := mem_image.mp hx
                exact hBU i (hf i)
              · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]; exact hsk
              · intro x hx y hy hxy
                obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
                obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
                exact hanti i j (fun heq => hxy (congrArg f heq)) (f i) (hf i) (f j) (hf j)
            · push Not at hsk
              let s' := (s + k - 1) / k
              have hs'1 : 1 ≤ s' := Nat.div_pos (by omega) (by omega)
              have hs'lt : s' < s := by
                rw [Nat.div_lt_iff_lt_mul (by omega)]
                have h1 : s * 2 ≤ s * k := Nat.mul_le_mul_left s hk2
                omega
              have hks'_ge : s ≤ k * s' := by
                have hmod := Nat.div_add_mod (s + k - 1) k
                have hlt := Nat.mod_lt (s + k - 1) (show 0 < k by omega)
                change k * s' + (s + k - 1) % k = s + k - 1 at hmod
                omega
              have hBi_big : ∀ i, M₀ * (2 * s' * t) ^ (2 * b * d) ≤ (B i).card := by
                intro i
                have hksq : k * s' ^ 2 ≤ s ^ 2 := mul_ceil_div_sq_le hk2 hsk
                have hpow_le : k ^ b * (2 * s' * t) ^ (2 * b * d) ≤ (2 * s * t) ^ (2 * b * d) := by
                  have h1 : k * (2 * s' * t) ^ 2 ≤ (2 * s * t) ^ 2 := by
                    calc k * (2 * s' * t) ^ 2 = (k * s' ^ 2) * (4 * t ^ 2) := by ring
                      _ ≤ s ^ 2 * (4 * t ^ 2) := Nat.mul_le_mul_right _ hksq
                      _ = (2 * s * t) ^ 2 := by ring
                  have h2 : k ^ b * (2 * s' * t) ^ (2 * b) ≤ (2 * s * t) ^ (2 * b) := by
                    calc k ^ b * (2 * s' * t) ^ (2 * b)
                        = k ^ b * ((2 * s' * t) ^ 2) ^ b := by rw [← pow_mul]
                      _ = (k * (2 * s' * t) ^ 2) ^ b := by rw [← mul_pow]
                      _ ≤ ((2 * s * t) ^ 2) ^ b := Nat.pow_le_pow_left h1 b
                      _ = (2 * s * t) ^ (2 * b) := by rw [← pow_mul]
                  have h3 : (2 * s' * t) ^ (2 * b * (d - 1)) ≤ (2 * s * t) ^ (2 * b * (d - 1)) :=
                    Nat.pow_le_pow_left (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 hs'lt.le)) _
                  have hexp : 2 * b * d = 2 * b + 2 * b * (d - 1) := by
                    have hd_eq : d = 1 + (d - 1) := by omega
                    calc 2 * b * d = 2 * b * (1 + (d - 1)) := by conv_lhs => rw [hd_eq]
                      _ = 2 * b + 2 * b * (d - 1) := by ring
                  calc k ^ b * (2 * s' * t) ^ (2 * b * d)
                      = (k ^ b * (2 * s' * t) ^ (2 * b)) * (2 * s' * t) ^ (2 * b * (d - 1)) := by
                        rw [hexp, pow_add]; ring
                    _ ≤ (2 * s * t) ^ (2 * b) * (2 * s * t) ^ (2 * b * (d - 1)) :=
                        Nat.mul_le_mul h2 h3
                    _ = (2 * s * t) ^ (2 * b * d) := by rw [hexp, pow_add]
                have hmul : k ^ b * (M₀ * (2 * s' * t) ^ (2 * b * d)) ≤ k ^ b * (B i).card := by
                  calc k ^ b * (M₀ * (2 * s' * t) ^ (2 * b * d))
                      = M₀ * (k ^ b * (2 * s' * t) ^ (2 * b * d)) := by ring
                    _ ≤ M₀ * (2 * s * t) ^ (2 * b * d) := Nat.mul_le_mul_left M₀ hpow_le
                    _ ≤ U.card := hUcard
                    _ ≤ k ^ b * (B i).card := hBnat i
                exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) b)
              by_cases hcl_ex : ∃ i, HasClique G (B i) t
              · obtain ⟨i, hcl⟩ := hcl_ex
                exact Or.inr (hasClique_mono hcl (hBU i))
              · left
                push Not at hcl_ex
                have hind_all : ∀ i, HasIndep G (B i) s' := fun i =>
                  (ih (s' + t) (by omega) s' t rfl hs'1 ht1 G (B i)
                    (bullFreeOn_mono hbf (hBU i)) (hBi_big i)).resolve_right (hcl_ex i)
                choose I hIB hIcard hIind using hind_all
                refine ⟨Finset.univ.biUnion I, biUnion_subset.mpr fun i _ => (hIB i).trans (hBU i),
                  ?_, ?_⟩
                · rw [card_biUnion fun i _ j _ hij =>
                    Finset.disjoint_of_subset_left (hIB i)
                      (Finset.disjoint_of_subset_right (hIB j) (hBdisj i j hij))]
                  calc s ≤ k * s' := hks'_ge
                    _ = ∑ _ : Fin k, s' := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
                    _ ≤ ∑ i : Fin k, (I i).card := sum_le_sum fun i _ => hIcard i
                · intro x hx y hy hxy
                  obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (mem_coe.mp hx)
                  obtain ⟨j, _, hyj⟩ := mem_biUnion.mp (mem_coe.mp hy)
                  by_cases hij : i = j
                  · subst hij; exact hIind i hxi hyj hxy
                  · exact hanti i j hij x (hIB i hxi) y (hIB j hyj)
          · -- Completely complete blockade: symmetric with cliques!
            by_cases htk : t ≤ k
            · right
              have hpick : ∀ i : Fin k, ∃ v, v ∈ B i := fun i => card_pos.mp (hBpos i)
              choose f hf using hpick
              have hfinj : Function.Injective f := fun i j hij => by
                by_contra hne
                exact Finset.disjoint_left.mp (hBdisj i j hne) (hf i) (hij ▸ hf j)
              refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
              · intro x hx
                obtain ⟨i, _, rfl⟩ := mem_image.mp hx
                exact hBU i (hf i)
              · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]; exact htk
              · intro x hx y hy hxy
                obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hx)
                obtain ⟨j, _, rfl⟩ := mem_image.mp (mem_coe.mp hy)
                exact hcomp i j (fun heq => hxy (congrArg f heq)) (f i) (hf i) (f j) (hf j)
            · push Not at htk
              let t' := (t + k - 1) / k
              have ht'1 : 1 ≤ t' := Nat.div_pos (by omega) (by omega)
              have ht'lt : t' < t := by
                rw [Nat.div_lt_iff_lt_mul (by omega)]
                have h1 : t * 2 ≤ t * k := Nat.mul_le_mul_left t hk2
                omega
              have hkt'_ge : t ≤ k * t' := by
                have hmod := Nat.div_add_mod (t + k - 1) k
                have hlt := Nat.mod_lt (t + k - 1) (show 0 < k by omega)
                change k * t' + (t + k - 1) % k = t + k - 1 at hmod
                omega
              have hBi_big : ∀ i, M₀ * (2 * s * t') ^ (2 * b * d) ≤ (B i).card := by
                intro i
                have hksq : k * t' ^ 2 ≤ t ^ 2 := mul_ceil_div_sq_le hk2 htk
                have hpow_le : k ^ b * (2 * s * t') ^ (2 * b * d) ≤ (2 * s * t) ^ (2 * b * d) := by
                  have h1 : k * (2 * s * t') ^ 2 ≤ (2 * s * t) ^ 2 := by
                    calc k * (2 * s * t') ^ 2 = (k * t' ^ 2) * (4 * s ^ 2) := by ring
                      _ ≤ t ^ 2 * (4 * s ^ 2) := Nat.mul_le_mul_right _ hksq
                      _ = (2 * s * t) ^ 2 := by ring
                  have h2 : k ^ b * (2 * s * t') ^ (2 * b) ≤ (2 * s * t) ^ (2 * b) := by
                    calc k ^ b * (2 * s * t') ^ (2 * b)
                        = k ^ b * ((2 * s * t') ^ 2) ^ b := by rw [← pow_mul]
                      _ = (k * (2 * s * t') ^ 2) ^ b := by rw [← mul_pow]
                      _ ≤ ((2 * s * t) ^ 2) ^ b := Nat.pow_le_pow_left h1 b
                      _ = (2 * s * t) ^ (2 * b) := by rw [← pow_mul]
                  have h3 : (2 * s * t') ^ (2 * b * (d - 1)) ≤ (2 * s * t) ^ (2 * b * (d - 1)) :=
                    Nat.pow_le_pow_left (Nat.mul_le_mul_left (2 * s) ht'lt.le) _
                  have hexp : 2 * b * d = 2 * b + 2 * b * (d - 1) := by
                    have hd_eq : d = 1 + (d - 1) := by omega
                    calc 2 * b * d = 2 * b * (1 + (d - 1)) := by conv_lhs => rw [hd_eq]
                      _ = 2 * b + 2 * b * (d - 1) := by ring
                  calc k ^ b * (2 * s * t') ^ (2 * b * d)
                      = (k ^ b * (2 * s * t') ^ (2 * b)) * (2 * s * t') ^ (2 * b * (d - 1)) := by
                        rw [hexp, pow_add]; ring
                    _ ≤ (2 * s * t) ^ (2 * b) * (2 * s * t) ^ (2 * b * (d - 1)) :=
                        Nat.mul_le_mul h2 h3
                    _ = (2 * s * t) ^ (2 * b * d) := by rw [hexp, pow_add]
                have hmul : k ^ b * (M₀ * (2 * s * t') ^ (2 * b * d)) ≤ k ^ b * (B i).card := by
                  calc k ^ b * (M₀ * (2 * s * t') ^ (2 * b * d))
                      = M₀ * (k ^ b * (2 * s * t') ^ (2 * b * d)) := by ring
                    _ ≤ M₀ * (2 * s * t) ^ (2 * b * d) := Nat.mul_le_mul_left M₀ hpow_le
                    _ ≤ U.card := hUcard
                    _ ≤ k ^ b * (B i).card := hBnat i
                exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) b)
              by_cases hind_ex : ∃ i, HasIndep G (B i) s
              · obtain ⟨i, hind⟩ := hind_ex
                exact Or.inl (hasIndep_mono hind (hBU i))
              · right
                push Not at hind_ex
                have hcl_all : ∀ i, HasClique G (B i) t' := fun i =>
                  (ih (s + t') (by omega) s t' rfl hs1 ht'1 G (B i)
                    (bullFreeOn_mono hbf (hBU i)) (hBi_big i)).resolve_left (hind_ex i)
                choose K hKB hKcard hKcl using hcl_all
                refine ⟨Finset.univ.biUnion K, biUnion_subset.mpr fun i _ => (hKB i).trans (hBU i),
                  ?_, ?_⟩
                · rw [card_biUnion fun i _ j _ hij =>
                    Finset.disjoint_of_subset_left (hKB i)
                      (Finset.disjoint_of_subset_right (hKB j) (hBdisj i j hij))]
                  calc t ≤ k * t' := hkt'_ge
                    _ = ∑ _ : Fin k, t' := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
                    _ ≤ ∑ i : Fin k, (K i).card := sum_le_sum fun i _ => hKcard i
                · intro x hx y hy hxy
                  obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (mem_coe.mp hx)
                  obtain ⟨j, _, hyj⟩ := mem_biUnion.mp (mem_coe.mp hy)
                  by_cases hij : i = j
                  · subst hij; exact hKcl i hxi hyj hxy
                  · exact hcomp i j hij x (hKB i hxi) y (hKB j hyj)

end OMA.BullEH

theorem OMA.solution : OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H1_R1.H3 := by
  obtain ⟨d, b, hd, hb, hdich⟩ := OMA.BullEH.bull_dichotomy
  let E : ℕ := 2 * b * d
  let M₀ : ℕ := 4 ^ (10 * b * d) + 1
  unfold OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H1_R1.H3 Erdos61.IsErdosHajnalLowerBound
  refine ⟨3 * E - 1, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨M₀ ^ 3 * 8 ^ (3 * E) + 1, fun n hn G hfree => ?_⟩
  have hEpos : 0 < E := by positivity
  have h3E : ((3 * E - 1 : ℕ) : ℝ) + 1 = (3 * E : ℝ) := by
    have : 1 ≤ 3 * E := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  rw [h3E]
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let r : ℝ := (n : ℝ) ^ (1 / (3 * E : ℝ))
  have hr_ge1 : 1 ≤ r := Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  let s : ℕ := Nat.ceil r
  have hs1 : 1 ≤ s := Nat.one_le_ceil_iff.mpr (by linarith)
  have hr_le_s : r ≤ s := Nat.le_ceil r
  have hs_le_2r : (s : ℝ) ≤ 2 * r := by
    have := Nat.ceil_lt_add_one (a := r) (by linarith)
    linarith
  -- Verify M₀ * (2 * s * s) ^ E ≤ n by comparing 3rd powers.
  have hUcard : M₀ * (2 * s * s) ^ E ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hr3E : r ^ (3 * E) = (n : ℝ) := by
      simp only [r, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Nat.cast_mul, Nat.cast_ofNat]
      have hne : (3 * (E : ℝ)) ≠ 0 := by positivity
      rw [one_div_mul_cancel hne, Real.rpow_one]
    have h2ss_le : (2 * (s : ℝ) * s) ≤ 8 * r ^ 2 := by
      calc 2 * (s : ℝ) * s = 2 * ((s : ℝ) * s) := by ring
        _ ≤ 2 * ((2 * r) * (2 * r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hs_le_2r hs_le_2r (Nat.cast_nonneg _) (by positivity))
              (by norm_num)
        _ = 8 * r ^ 2 := by ring
    have hcube : ((M₀ * (2 * s * s) ^ E : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by
      have h1 : ((M₀ * (2 * s * s) ^ E : ℕ) : ℝ) ^ 3 =
          (M₀ : ℝ) ^ 3 * (2 * (s : ℝ) * s) ^ (3 * E) := by
        push_cast; rw [mul_pow, ← pow_mul, show E * 3 = 3 * E by ring]
      rw [h1]
      have h2 : (2 * (s : ℝ) * s) ^ (3 * E) ≤ (8 * r ^ 2) ^ (3 * E) :=
        pow_le_pow_left₀ (by positivity) h2ss_le (3 * E)
      have h3 : (8 * r ^ 2) ^ (3 * E) = 8 ^ (3 * E) * (n : ℝ) ^ 2 := by
        calc (8 * r ^ 2) ^ (3 * E) = 8 ^ (3 * E) * (r ^ 2) ^ (3 * E) := mul_pow _ _ _
          _ = 8 ^ (3 * E) * (r ^ (3 * E)) ^ 2 := by
              rw [← pow_mul, ← pow_mul, mul_comm 2 (3 * E)]
          _ = 8 ^ (3 * E) * (n : ℝ) ^ 2 := by rw [hr3E]
      have hMle : (M₀ : ℝ) ^ 3 * 8 ^ (3 * E) ≤ n := by
        have : M₀ ^ 3 * 8 ^ (3 * E) ≤ n := by omega
        exact_mod_cast this
      calc (M₀ : ℝ) ^ 3 * (2 * (s : ℝ) * s) ^ (3 * E)
          ≤ (M₀ : ℝ) ^ 3 * (8 ^ (3 * E) * (n : ℝ) ^ 2) := by
            rw [← h3]; gcongr
        _ = ((M₀ : ℝ) ^ 3 * 8 ^ (3 * E)) * (n : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := by gcongr
        _ = (n : ℝ) ^ 3 := by ring
    have hleR : ((M₀ * (2 * s * s) ^ E : ℕ) : ℝ) ≤ n := by
      by_contra hgt; push Not at hgt
      have : (n : ℝ) ^ 3 < ((M₀ * (2 * s * s) ^ E : ℕ) : ℝ) ^ 3 := by gcongr
      linarith
    exact_mod_cast hleR
  have hbf : OMA.BullEH.BullFreeOn G (Finset.univ : Finset (Fin n)) := fun ⟨g, _, hcomap⟩ =>
    hfree ⟨g, hcomap⟩
  rcases OMA.BullEH.bull_ramsey_poly d b hd hb hdich (s + s) s s rfl hs1 hs1 G
      Finset.univ hbf hUcard with ⟨I, _, hIc, hIind⟩ | ⟨K, _, hKc, hKcl⟩
  · left
    have hind : s ≤ G.indepNum := hIc.trans hIind.card_le_indepNum
    exact hr_le_s.trans (Nat.cast_le.mpr hind)
  · right
    have hcl : s ≤ G.cliqueNum := hKc.trans hKcl.card_le_cliqueNum
    exact hr_le_s.trans (Nat.cast_le.mpr hcl)
