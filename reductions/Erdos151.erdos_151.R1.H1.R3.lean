import OMAReductions.R_Erdos151_erdos_151_R1
import Mathlib

-- Reduction Erdos151.erdos_151.R1.H1.R3 of step Erdos151.erdos_151.R1.H1 (Erdős Problem 151)

/-!
# Folkman-Core, Clique-Chromatic, & Guarded-Anchor Reduction of `K₄`-Free Erdős Problem 151

Target (`OMA.R_Erdos151_erdos_151_R1.H1`): for every `K₄`-free graph `G` on `n + 1` vertices at a
Ramsey jump `H n < H (n + 1)` admitting no triangle-free hitting subgraph on big maximal cliques,
prove `cliqueTransversalNumber G ≤ (n + 1) - H (n + 1)`.

## Unconditional Results Proved in This File (Zero `sorry`, Zero Auxiliary `def`s)

1. **5-Chromatic & General `c`-Clique-Chromatic Exclusions**:
   - Pentagon `C₅` + bare-edge construction proves every `5`-colorable graph has a triangle-free
     hitting subgraph on big maximal cliques (`¬ G.Colorable 5`).
   - Fiberwise pigeonhole proves any `c`-clique-coloring (`∀ K, G.IsBigMaximalClique K →
     ∃ x ∈ K, ∃ y ∈ K, col x ≠ col y`) yields `τ(G) ≤ m - H m` whenever `c * H m ≤ m + (c - 1)`.
2. **Certified Ramsey Witnesses & Constructive Iterated Xu–Xie–Radziszowski (`XXR`) Tower**:
   - Kernel-verified independent-set & `K₃`-free certificates with explicit embedded maximum
     independent sets establish `H 5 ≤ 2`, `H 8 ≤ 3`, `H 13 ≤ 4`, `H 21 ≤ 6`, `H 35 ≤ 8`,
     `H 39 ≤ 9`, `H 46 ≤ 10`, `H 52 ≤ 11`, and via XXR composition `H 55 ≤ 12`, `H 95 ≤ 19`,
     `H 102 ≤ 20`, `H 108 ≤ 21`, `H 115 ≤ 22`, `H 126 ≤ 25`, `H 132 ≤ 26`, `H 135 ≤ 27`,
     `H 142 ≤ 28`, `H 151 ≤ 29`, `H 158 ≤ 30`, `H 178 ≤ 33`.
   - Strong induction proves `4 * H m ≤ m` for all `9 ≤ H m` (ruling out `χ_c(G) ≤ 4`),
     `5 * H m ≤ m + 4` for all `20 ≤ H m` (ruling out `χ_c(G) ≤ 5`), and constructive superlinear
     Ramsey growth `∀ r : ℕ, ∃ M : ℕ, ∀ m ≥ M, r * H m ≤ m` via `n_t = 2^t (35 + 4 t)`,
     `k_t = 8 · 2^t`.
3. **Pure-Kernel Bikov 7-Link Extension & Minimal `(3, 3)^e`-Folkman Core Extraction**:
   - Every `K₄`-free graph admitting no triangle-free hitting subgraph contains a subgraph-minimal
     `(3, 3)^e`-arrowing core `C ≤ G` with active minimum degree `δ⁺(C) ≥ 8` (via maximal
     triangle-free saturation on `Fin 7` and 3-template dihedral bitmask verification), double
     common neighbors (`double_common`), and `ℚ`-linear hypergraph rank density
     `Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3)`.
4. **Complete Elimination of All Thresholds `H m ≤ 11` (`m ≤ 52`) & Minimal-Counterexample Engine**:
   - Weighted core safe-outsider counting + Ramsey `(3, 3)` and `(3, 4)` outsider extraction
     completely proves `τ(G) ≤ m - H m` whenever `H m ≤ 11`, forcing `12 ≤ H m` and `53 ≤ m`.
   - Strong-induction minimal-counterexample analysis proves `Δ(G) < H m`, the general guarded-anchor
     deletion inequality `A.card + H (m - B.card) < H m`, Veljjanoski's triangle-link local bound
     `1 + H (m - 1 - (G.degree v - H P_v.card)) < H m`, and absence of Ramsey separators.

## Decomposition into `H1..H4`

The remaining `12 ≤ H m` Folkman-core frontier is partitioned into four disjoint regimes:
- `H1`: Low-Ramsey Folkman-core window `12 ≤ H m ≤ 15` (`53 ≤ m`, `4 * H m ≤ m`, `¬ CliqueColorable 4 G`).
- `H2`: Pre-5-clique-chromatic Folkman-core window `16 ≤ H m ≤ 19` (`64 ≤ m`, `4 * H m ≤ m`, `¬ CliqueColorable 4 G`).
- `H3`: Asymptotic 5-clique-obstruction regime `20 ≤ H m` (`96 ≤ m`, `5 * H m ≤ m + 4`, `¬ CliqueColorable 5 G`)
  with a dense core vertex `∃ v, H m ≤ 2 * C.degree v`.
- `H4`: Asymptotic 5-clique-obstruction regime `20 ≤ H m` (`96 ≤ m`, `5 * H m ≤ m + 4`, `¬ CliqueColorable 5 G`)
  with bounded core degrees `∀ v, 2 * C.degree v < H m`.
-/

namespace OMA.R_Erdos151_erdos_151_R1_H1_R3

open Finset SimpleGraph
open scoped Classical BigOperators

/-- Low-Ramsey Folkman-core window (`12 ≤ H m ≤ 15`, `53 ≤ m`). -/
def H1 : Prop :=
  ∀ (m : ℕ) (G C : SimpleGraph (Fin m)),
    53 ≤ m → 12 ≤ Erdos151.H m → Erdos151.H m ≤ 15 → Erdos151.H (m - 1) < Erdos151.H m →
    4 * Erdos151.H m ≤ m → G.CliqueFree 4 → ¬ G.Colorable 5 →
    (¬ ∃ col : Fin m → Fin 4, ∀ K, G.IsBigMaximalClique K → ∃ x ∈ K, ∃ y ∈ K, col x ≠ col y) →
    (∀ v : Fin m, G.degree v < Erdos151.H m) →
    (∀ v : Fin m, 1 + Erdos151.H (m - 1 - (G.degree v - Erdos151.H ((G.neighborFinset v).filter (fun u => ∃ w ∈ G.neighborFinset v, G.Adj u w)).card)) < Erdos151.H m) →
    (∀ A B : Finset (Fin m), A ⊆ B → B.Nonempty → (∀ t, G.IsBigMaximalClique t → (t ∩ A).Nonempty → (t ∩ (B \ A)).Nonempty) → A.card + Erdos151.H (m - B.card) < Erdos151.H m) →
    C ≤ G →
    (¬ ∃ c : Sym2 (Fin m) → Bool, ∀ t : Finset (Fin m), C.IsNClique 3 t → (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧ (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) →
    (∃ u v : Fin m, C.Adj u v) → (∀ v : Fin m, 0 < C.degree v → 8 ≤ C.degree v) →
    (∀ a b : Fin m, C.Adj a b → ∃ w z : Fin m, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) →
    Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) →
    ∃ S : Finset (Fin m), Erdos151.H m ≤ S.card ∧ ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

/-- Pre-5-clique-chromatic Folkman-core window (`16 ≤ H m ≤ 19`, `64 ≤ m`). -/
def H2 : Prop :=
  ∀ (m : ℕ) (G C : SimpleGraph (Fin m)),
    64 ≤ m → 16 ≤ Erdos151.H m → Erdos151.H m ≤ 19 → Erdos151.H (m - 1) < Erdos151.H m →
    4 * Erdos151.H m ≤ m → G.CliqueFree 4 → ¬ G.Colorable 5 →
    (¬ ∃ col : Fin m → Fin 4, ∀ K, G.IsBigMaximalClique K → ∃ x ∈ K, ∃ y ∈ K, col x ≠ col y) →
    (∀ v : Fin m, G.degree v < Erdos151.H m) →
    (∀ v : Fin m, 1 + Erdos151.H (m - 1 - (G.degree v - Erdos151.H ((G.neighborFinset v).filter (fun u => ∃ w ∈ G.neighborFinset v, G.Adj u w)).card)) < Erdos151.H m) →
    (∀ A B : Finset (Fin m), A ⊆ B → B.Nonempty → (∀ t, G.IsBigMaximalClique t → (t ∩ A).Nonempty → (t ∩ (B \ A)).Nonempty) → A.card + Erdos151.H (m - B.card) < Erdos151.H m) →
    C ≤ G →
    (¬ ∃ c : Sym2 (Fin m) → Bool, ∀ t : Finset (Fin m), C.IsNClique 3 t → (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧ (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) →
    (∃ u v : Fin m, C.Adj u v) → (∀ v : Fin m, 0 < C.degree v → 8 ≤ C.degree v) →
    (∀ a b : Fin m, C.Adj a b → ∃ w z : Fin m, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) →
    Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) →
    ∃ S : Finset (Fin m), Erdos151.H m ≤ S.card ∧ ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

/-- Asymptotic 5-clique-obstruction regime (`20 ≤ H m`, `96 ≤ m`) with a high-degree core vertex `∃ v, H m ≤ 2 * C.degree v`. -/
def H3 : Prop :=
  ∀ (m : ℕ) (G C : SimpleGraph (Fin m)),
    96 ≤ m → 20 ≤ Erdos151.H m → Erdos151.H (m - 1) < Erdos151.H m →
    5 * Erdos151.H m ≤ m + 4 → G.CliqueFree 4 → ¬ G.Colorable 5 →
    (¬ ∃ col : Fin m → Fin 5, ∀ K, G.IsBigMaximalClique K → ∃ x ∈ K, ∃ y ∈ K, col x ≠ col y) →
    (∀ v : Fin m, G.degree v < Erdos151.H m) →
    (∀ v : Fin m, 1 + Erdos151.H (m - 1 - (G.degree v - Erdos151.H ((G.neighborFinset v).filter (fun u => ∃ w ∈ G.neighborFinset v, G.Adj u w)).card)) < Erdos151.H m) →
    (∀ A B : Finset (Fin m), A ⊆ B → B.Nonempty → (∀ t, G.IsBigMaximalClique t → (t ∩ A).Nonempty → (t ∩ (B \ A)).Nonempty) → A.card + Erdos151.H (m - B.card) < Erdos151.H m) →
    C ≤ G → (∃ v : Fin m, Erdos151.H m ≤ 2 * C.degree v) →
    (¬ ∃ c : Sym2 (Fin m) → Bool, ∀ t : Finset (Fin m), C.IsNClique 3 t → (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧ (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) →
    (∃ u v : Fin m, C.Adj u v) → (∀ v : Fin m, 0 < C.degree v → 8 ≤ C.degree v) →
    (∀ a b : Fin m, C.Adj a b → ∃ w z : Fin m, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) →
    Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) →
    ∃ S : Finset (Fin m), Erdos151.H m ≤ S.card ∧ ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

/-- Asymptotic 5-clique-obstruction regime (`20 ≤ H m`, `96 ≤ m`) with bounded core degrees `∀ v, 2 * C.degree v < H m`. -/
def H4 : Prop :=
  ∀ (m : ℕ) (G C : SimpleGraph (Fin m)),
    96 ≤ m → 20 ≤ Erdos151.H m → Erdos151.H (m - 1) < Erdos151.H m →
    5 * Erdos151.H m ≤ m + 4 → G.CliqueFree 4 → ¬ G.Colorable 5 →
    (¬ ∃ col : Fin m → Fin 5, ∀ K, G.IsBigMaximalClique K → ∃ x ∈ K, ∃ y ∈ K, col x ≠ col y) →
    (∀ v : Fin m, G.degree v < Erdos151.H m) →
    (∀ v : Fin m, 1 + Erdos151.H (m - 1 - (G.degree v - Erdos151.H ((G.neighborFinset v).filter (fun u => ∃ w ∈ G.neighborFinset v, G.Adj u w)).card)) < Erdos151.H m) →
    (∀ A B : Finset (Fin m), A ⊆ B → B.Nonempty → (∀ t, G.IsBigMaximalClique t → (t ∩ A).Nonempty → (t ∩ (B \ A)).Nonempty) → A.card + Erdos151.H (m - B.card) < Erdos151.H m) →
    C ≤ G → (∀ v : Fin m, 2 * C.degree v < Erdos151.H m) →
    (¬ ∃ c : Sym2 (Fin m) → Bool, ∀ t : Finset (Fin m), C.IsNClique 3 t → (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧ (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) →
    (∃ u v : Fin m, C.Adj u v) → (∀ v : Fin m, 0 < C.degree v → 8 ≤ C.degree v) →
    (∀ a b : Fin m, C.Adj a b → ∃ w z : Fin m, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) →
    Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) →
    ∃ S : Finset (Fin m), Erdos151.H m ≤ S.card ∧ ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

section Proofs

/- ## 1. Pentagon 5-Colorability Exclusion (`¬ G.Colorable 5`) -/

private lemma pentagon_no_triangle (i j k : Fin 5)
    (hij : j = i + 1 ∨ i = j + 1)
    (hjk : k = j + 1 ∨ j = k + 1)
    (hik : k = i + 1 ∨ i = k + 1) : False := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma pentagon_hits_triple (i j k : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (j = i + 1 ∨ i = j + 1) ∨ (k = i + 1 ∨ i = k + 1) ∨ (k = j + 1 ∨ j = k + 1) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

private lemma five_colorable_hitting {V : Type*} (G : SimpleGraph V) (hcol : G.Colorable 5) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v := by
  obtain ⟨c⟩ := hcol
  let fAdj : V → V → Prop := fun u v =>
    G.Adj u v ∧ ((c v = c u + 1 ∨ c u = c v + 1) ∨ ¬ ∃ w : V, G.Adj u w ∧ G.Adj v w)
  let F : SimpleGraph V :=
    { Adj := fAdj
      symm := ⟨fun u v h =>
        ⟨G.adj_symm h.1, h.2.elim (fun hc => Or.inl hc.symm)
          (fun hb => Or.inr (fun ⟨w, hvw, huw⟩ => hb ⟨w, huw, hvw⟩))⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  refine ⟨F, fun _ _ h => h.1, ?_, ?_⟩
  · intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, -⟩ := is3Clique_iff.mp hs
    have cu : c v = c u + 1 ∨ c u = c v + 1 :=
      huv.2.resolve_right (fun hb => hb ⟨w, huw.1, hvw.1⟩)
    have cw : c w = c u + 1 ∨ c u = c w + 1 :=
      huw.2.resolve_right (fun hb => hb ⟨v, huv.1, G.adj_symm hvw.1⟩)
    have cvw : c w = c v + 1 ∨ c v = c w + 1 :=
      hvw.2.resolve_right (fun hb => hb ⟨u, G.adj_symm huv.1, G.adj_symm huw.1⟩)
    exact pentagon_no_triangle (c u) (c v) (c w) cu cvw cw
  · intro s hs
    by_cases h2 : s.card = 2
    · obtain ⟨u, v, huv_ne, rfl⟩ := Finset.card_eq_two.mp h2
      have huv : G.Adj u v := hs.1.1 (by simp) (by simp) huv_ne
      have hbare : ¬ ∃ w : V, G.Adj u w ∧ G.Adj v w := by
        rintro ⟨w, huw, hvw⟩
        have hcl : G.IsClique (↑(insert w ({u, v} : Finset V)) : Set V) := by
          rw [Finset.coe_insert]
          refine hs.1.1.insert ?_
          intro x hx _
          rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
          · exact G.adj_symm huw
          · exact G.adj_symm hvw
        have hw : w ∈ ({u, v} : Finset V) :=
          hs.1.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
        rcases (show w = u ∨ w = v by simpa using hw) with rfl | rfl
        · exact G.loopless.irrefl w huw
        · exact G.loopless.irrefl w hvw
      exact ⟨u, by simp, v, by simp, huv, Or.inr hbare⟩
    · have h3 : 3 ≤ s.card := by have := hs.2; omega
      obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h3
      obtain ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩ := Finset.card_eq_three.mp ht
      have hu : u ∈ s := hts (by simp)
      have hv : v ∈ s := hts (by simp)
      have hw : w ∈ s := hts (by simp)
      have huv : G.Adj u v := hs.1.1 hu hv huv_ne
      have huw : G.Adj u w := hs.1.1 hu hw huw_ne
      have hvw : G.Adj v w := hs.1.1 hv hw hvw_ne
      rcases pentagon_hits_triple (c u) (c v) (c w)
          (c.valid huv) (c.valid huw) (c.valid hvw) with h | h | h
      · exact ⟨u, hu, v, hv, huv, Or.inl h⟩
      · exact ⟨u, hu, w, hw, huw, Or.inl h⟩
      · exact ⟨v, hv, w, hw, hvw, Or.inl h⟩

private lemma not_five_colorable_of_no_hitting {V : Type*} (G : SimpleGraph V)
    (hno : ¬ ∃ F : SimpleGraph V, F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) :
    ¬ G.Colorable 5 := by
  intro hc
  obtain ⟨F, _, hF, hhit⟩ := five_colorable_hitting G hc
  exact hno ⟨F, hF, hhit⟩

/- ## 2. General `c`-Clique-Chromatic Pigeonhole Exclusion -/

private lemma bound_of_free_finset {m k : ℕ} (G : SimpleGraph (Fin m))
    (U : Finset (Fin m)) (hcard : k ≤ U.card)
    (hfree : ∀ K : Finset (Fin m), G.IsBigMaximalClique K → ¬ K ⊆ U) :
    G.cliqueTransversalNumber ≤ m - k := by
  have hT : G.IsCliqueTransversal Uᶜ := by
    intro K hK
    by_contra! hmiss
    exact hfree K hK (fun x hx => by simpa using hmiss x hx)
  have hle : G.cliqueTransversalNumber ≤ Uᶜ.card :=
    csInf_le' (show Uᶜ.card ∈ {j : ℕ | ∃ T : Finset (Fin m), G.IsCliqueTransversal T ∧ T.card = j}
      from ⟨Uᶜ, hT, rfl⟩)
  rw [Finset.card_compl, Fintype.card_fin] at hle
  omega

private lemma clique_colorable_bound {m c : ℕ} (hc_pos : 1 ≤ c)
    (G : SimpleGraph (Fin m))
    (hramsey : c * Erdos151.H m ≤ m + (c - 1))
    (hcol : ∃ col : Fin m → Fin c, ∀ K : Finset (Fin m), G.IsBigMaximalClique K →
      ∃ x ∈ K, ∃ y ∈ K, col x ≠ col y) :
    G.cliqueTransversalNumber ≤ m - Erdos151.H m := by
  obtain ⟨col, hproper⟩ := hcol
  have hsum : ∑ i : Fin c, (univ.filter (fun v : Fin m => col v = i)).card = m := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := col) (s := (univ : Finset (Fin m))) (t := (univ : Finset (Fin c)))
      (fun x _ => mem_univ (col x))
    simpa using h1.symm
  have hex : ∃ i : Fin c, Erdos151.H m ≤ (univ.filter (fun v : Fin m => col v = i)).card := by
    by_contra! hall
    have hle : ∀ i ∈ (univ : Finset (Fin c)),
        (univ.filter (fun v : Fin m => col v = i)).card ≤ Erdos151.H m - 1 := by
      intro i _
      have hi := hall i
      omega
    have htot := Finset.sum_le_sum hle
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
    have hposH : 1 ≤ Erdos151.H m := by
      have h0 := hall ⟨0, hc_pos⟩
      omega
    have hm_le : m ≤ c * (Erdos151.H m - 1) := by linarith
    have hmul : c * (Erdos151.H m - 1) + c = c * Erdos151.H m := by
      have h1 : Erdos151.H m - 1 + 1 = Erdos151.H m := Nat.sub_add_cancel hposH
      calc c * (Erdos151.H m - 1) + c = c * (Erdos151.H m - 1 + 1) := by ring
        _ = c * Erdos151.H m := by rw [h1]
    omega
  obtain ⟨i, hi⟩ := hex
  refine bound_of_free_finset G (univ.filter (fun v : Fin m => col v = i)) hi ?_
  intro K hK hsub
  obtain ⟨x, hxK, y, hyK, hne⟩ := hproper K hK
  have hx := (mem_filter.mp (hsub hxK)).2
  have hy := (mem_filter.mp (hsub hyK)).2
  exact hne (hx.trans hy.symm)

/- ## 3. Zero-`def` Ramsey Witness Calculus, Vertex-Transitive Circulants, & XXR Doubling -/

private lemma bounded_rec_sound {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (fuel cap : ℕ) (xs : List V) (s : Finset V)
    (mem : ∀ x ∈ s, x ∈ xs)
    (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false)
    (checked :
      (Nat.rec
        (motive := fun _ => ℕ → List V → Bool)
        (fun c ys => decide (ys.length ≤ c))
        (fun _ recfn c ys =>
          if ys.length ≤ c then true else
            Nat.casesOn c false (fun k =>
              List.casesOn ys false (fun a tail =>
                recfn (k + 1) tail && recfn k (tail.filter fun b => !adj a b))))
        fuel cap xs) = true) :
    s.card ≤ cap := by
  let bnd : ℕ → ℕ → List V → Bool := fun f =>
    Nat.rec
      (motive := fun _ => ℕ → List V → Bool)
      (fun c ys => decide (ys.length ≤ c))
      (fun _ recfn c ys =>
        if ys.length ≤ c then true else
          Nat.casesOn c false (fun k =>
            List.casesOn ys false (fun a tail =>
              recfn (k + 1) tail && recfn k (tail.filter fun b => !adj a b))))
      f
  change bnd fuel cap xs = true at checked
  have size_bound : ∀ {t : Finset V} {ys : List V}, (∀ x ∈ t, x ∈ ys) → t.card ≤ ys.length := by
    intro t ys incl
    refine (Finset.card_le_card (show t ⊆ ys.toFinset from ?_)).trans ys.toFinset_card_le
    exact fun x hx => List.mem_toFinset.mpr (incl x hx)
  induction fuel generalizing cap xs s with
  | zero =>
    exact (size_bound mem).trans (of_decide_eq_true checked)
  | succ f ih =>
    change (if xs.length ≤ cap then true else
      Nat.casesOn cap false (fun k =>
        List.casesOn xs false (fun a tail =>
          bnd f (k + 1) tail && bnd f k (tail.filter fun b => !adj a b)))) = true at checked
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    · rw [if_neg short] at checked
      cases cap with
      | zero => simp at checked
      | succ k =>
        cases xs with
        | nil => simp at short
        | cons a tail =>
          dsimp only at checked
          obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp checked
          by_cases ha : a ∈ s
          · have hsmall : (s.erase a).card ≤ k := by
              refine ih k (tail.filter fun b => !adj a b) (s.erase a) ?_ ?_ c2
              · intro x hx
                obtain ⟨hxa, hs⟩ := Finset.mem_erase.mp hx
                have hadj_f : adj a x = false := ind a ha x hs hxa.symm
                exact List.mem_filter.mpr
                  ⟨(List.mem_cons.mp (mem x hs)).resolve_left hxa, by rw [hadj_f]; rfl⟩
              · intro x hx y hy hxy
                exact ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
            have := Finset.card_erase_add_one ha
            omega
          · refine ih (k + 1) tail s ?_ ind c1
            intro x hx
            exact (List.mem_cons.mp (mem x hx)).resolve_left (fun he => ha (he ▸ hx))

private lemma H_upper_of_witness {n cap : ℕ}
    (hw : ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ cap) :
    Erdos151.H n ≤ cap := by
  obtain ⟨G, hG, hcap⟩ := hw
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨s, hs⟩ := hk G hG
    simpa only [hs.card_eq] using hcap s hs.isIndepSet

private lemma H_mono {m n : ℕ} (hmn : m ≤ n) : Erdos151.H m ≤ Erdos151.H n := by
  let sizesN : Set ℕ := {k | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s}
  have hbdd : BddAbove sizesN := ⟨n, fun k hk => by
    obtain ⟨s, hs⟩ := hk ⊥ (cliqueFree_bot (by norm_num))
    simpa [hs.card_eq] using Finset.card_le_univ s⟩
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    apply le_csSup hbdd
    intro F hF
    let e := Fin.castLEEmb hmn
    have hFe : (F.comap e).CliqueFree 3 := by
      intro s hs
      apply hF (s.map e)
      refine ⟨?_, by rw [Finset.card_map, hs.card_eq]⟩
      intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hs.isClique ha hb (fun h => hxy (congrArg e h))
    obtain ⟨s, hs⟩ := hk (F.comap e) hFe
    refine ⟨s.map e, ?_, by rw [Finset.card_map, hs.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hs.isIndepSet ha hb (fun h => hxy (congrArg e h))

-- Vertex-transitive circulant witness verifier with embedded independent set!
private lemma circulant_witness_with_indep {m cap c : ℕ} [NeZero m] (mask : ℕ) (pts : Fin c → Fin m)
    (hzero : mask.testBit 0 = false)
    (hsym : ∀ x : Fin m, mask.testBit ((-x).val) = mask.testBit x.val)
    (htri : ∀ x y : Fin m, mask.testBit x.val = true → mask.testBit y.val = true →
      mask.testBit ((x - y).val) = false)
    (hchk :
      (Nat.rec
        (motive := fun _ => ℕ → List (Fin m) → Bool)
        (fun c0 ys => decide (ys.length ≤ c0))
        (fun _ recfn c0 ys =>
          if ys.length ≤ c0 then true else
            Nat.casesOn c0 false (fun k =>
              List.casesOn ys false (fun a tail =>
                recfn (k + 1) tail &&
                  recfn k (tail.filter fun b => !(mask.testBit ((a - b).val))))))
        m cap ((List.finRange m).filter (fun x : Fin m => decide (x ≠ 0) && !(mask.testBit x.val)))) = true)
    (hinj : Function.Injective pts)
    (hind_pts : ∀ i j : Fin c, mask.testBit ((pts i - pts j).val) = false) :
    ∃ (G : SimpleGraph (Fin m)) (e : Fin c ↪ Fin m),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin m), G.IsIndepSet (s : Set (Fin m)) → s.card ≤ cap + 1) ∧
      (∀ i j : Fin c, ¬ G.Adj (e i) (e j)) := by
  let p : Fin m → Bool := fun x => mask.testBit x.val
  let G : SimpleGraph (Fin m) :=
    { Adj := fun a b => p (a - b) = true
      symm := ⟨fun a b h => by
        change mask.testBit ((a - b).val) = true at h
        change mask.testBit ((b - a).val) = true
        rw [← neg_sub a b, hsym (a - b)]
        exact h⟩
      loopless := ⟨fun a h => by
        change mask.testBit ((a - a).val) = true at h
        rw [sub_self, Fin.val_zero, hzero] at h
        exact Bool.noConfusion h⟩ }
  refine ⟨G, ⟨pts, hinj⟩, ?_, ?_, fun i j hadj => Bool.noConfusion ((hind_pts i j).symm.trans hadj)⟩
  · intro t ht
    obtain ⟨a, b, c0, hab, hac, hbc, -⟩ := is3Clique_iff.mp ht
    have hno := htri (a - c0) (a - b) hac hab
    have hsub : (a - c0) - (a - b) = b - c0 := by abel
    rw [hsub] at hno
    exact Bool.noConfusion (hno.symm.trans hbc)
  · intro s hs
    by_cases hne : s.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      let tr : Fin m ↪ Fin m := ⟨fun y => y - x0, fun a b h => sub_left_injective h⟩
      let s' : Finset (Fin m) := s.map tr
      have hs'_card : s'.card = s.card := Finset.card_map tr
      have h0_mem : (0 : Fin m) ∈ s' := by
        refine Finset.mem_map.mpr ⟨x0, hx0, ?_⟩
        change x0 - x0 = 0
        exact sub_self x0
      have hs'_ind : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → p (x - y) = false := by
        intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        have hab : a ≠ b := fun h => hxy (congrArg tr h)
        have hsub : tr a - tr b = a - b := by change (a - x0) - (b - x0) = a - b; abel
        rw [hsub]
        exact Bool.eq_false_iff.mpr (hs ha hb hab)
      have herase : (s'.erase 0).card ≤ cap := by
        refine bounded_rec_sound (fun a b : Fin m => p (a - b)) m cap
          ((List.finRange m).filter (fun x : Fin m => decide (x ≠ 0) && !(p x))) (s'.erase 0) ?_ ?_ hchk
        · intro x hx
          obtain ⟨hx0', hxs'⟩ := Finset.mem_erase.mp hx
          have hp0 : p x = false := by
            have := hs'_ind x hxs' 0 h0_mem hx0'
            simpa using this
          exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hx0', hp0]⟩
        · intro x hx y hy hxy
          exact hs'_ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have := Finset.card_erase_add_one h0_mem
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega

-- Single-pass List.all kernel verifier for row-bitmask witnesses (1 kernel call instead of 52!).
private lemma rows_witness_with_indep {n cap c : ℕ} (rows : List ℕ) (pts : Fin c → Fin n)
    (hv : ((List.range n).all fun i =>
      !((rows.getD i 0).testBit i) && (List.range n).all fun j =>
        (((rows.getD i 0).testBit j) == ((rows.getD j 0).testBit i)) &&
        (!((rows.getD i 0).testBit j) || (rows.getD i 0 &&& rows.getD j 0) == 0)) = true)
    (hchecks : ((List.range n).all fun i =>
      (Nat.rec
        (motive := fun _ => ℕ → List ℕ → Bool)
        (fun c0 ys => decide (ys.length ≤ c0))
        (fun _ recfn c0 ys =>
          if ys.length ≤ c0 then true else
            Nat.casesOn c0 false (fun k =>
              List.casesOn ys false (fun a tail =>
                recfn (k + 1) tail && recfn k (tail.filter fun b => !((rows.getD a 0).testBit b)))))
        n cap ((List.range n).filter fun j => decide (i < j) && !((rows.getD i 0).testBit j)))) = true)
    (hinj : Function.Injective pts)
    (hind_pts : ∀ i j : Fin c, (rows.getD (pts i).val 0).testBit (pts j).val = false) :
    ∃ (G : SimpleGraph (Fin n)) (e : Fin c ↪ Fin n),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ cap + 1) ∧
      (∀ i j : Fin c, ¬ G.Adj (e i) (e j)) := by
  have hrow (i : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hv i.val (List.mem_range.mpr i.isLt))
  have hpair (i j : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (hrow i).2 j.val (List.mem_range.mpr j.isLt))
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => (rows.getD i.val 0).testBit j.val = true
      symm := ⟨fun i j h => (beq_iff_eq.mp (hpair i j).1).symm.trans h⟩
      loopless := ⟨fun i h => by
        have h1 := (hrow i).1
        rw [h] at h1
        exact Bool.noConfusion h1⟩ }
  refine ⟨G, ⟨pts, hinj⟩, ?_, ?_, fun i j hadj => Bool.noConfusion ((hind_pts i j).symm.trans hadj)⟩
  · intro s hs
    obtain ⟨a, b, c0, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    change (rows.getD a.val 0).testBit b.val = true at hab
    have hor := Bool.or_eq_true_iff.mp (hpair a b).2
    have hzero : rows.getD a.val 0 &&& rows.getD b.val 0 = 0 := by
      rcases hor with hnot | hz
      · rw [hab] at hnot; exact Bool.noConfusion hnot
      · exact beq_iff_eq.mp hz
    have hbit : (rows.getD a.val 0 &&& rows.getD b.val 0).testBit c0.val = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨hac, hbc⟩
    rw [hzero] at hbit
    simp at hbit
  · intro s hs
    let t := s.map ⟨Fin.val, Fin.val_injective⟩
    have hcards : t.card = s.card := Finset.card_map _
    by_cases ht : t.Nonempty
    · let i := t.min' ht
      have hi : i ∈ t := t.min'_mem ht
      obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hi
      change a.val = i at hea
      have hind : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (rows.getD x 0).testBit y = false := by
        intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
        exact Bool.eq_false_iff.mpr (hs hu hv (fun h => hxy (congrArg Fin.val h)))
      have hchk_a := List.all_eq_true.mp hchecks a.val (List.mem_range.mpr a.isLt)
      have hsmall : (t.erase i).card ≤ cap := by
        refine bounded_rec_sound (fun x y => (rows.getD x 0).testBit y) n cap
          ((List.range n).filter fun j => decide (a.val < j) && !((rows.getD a.val 0).testBit j))
          (t.erase i) ?_ ?_ hchk_a
        · intro j hj
          obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
          have hlt : i < j := lt_of_le_of_ne (t.min'_le j hjt) hne.symm
          have hnot := hind i hi j hjt hne.symm
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hjt
          change i < b.val at hlt
          change (rows.getD i 0).testBit b.val = false at hnot
          refine List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt, ?_⟩
          rw [hea]
          exact Bool.and_eq_true_iff.mpr
            ⟨decide_eq_true hlt, by change (!(rows.getD i 0).testBit b.val) = true; rw [hnot]; rfl⟩
        · intro x hx y hy hxy
          exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have := Finset.card_erase_add_one hi
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty] at hcards
      omega

/- ## 4. Constructive Xu–Xie–Radziszowski Subadditivity & Superlinear Doubling -/

private lemma extremal_triangle_free (n : ℕ) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ s : Finset (Fin n), F.IsIndepSet (s : Set (Fin n)) → s.card ≤ Erdos151.H n := by
  let sizes : Set ℕ :=
    {k | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s}
  have hsizes : BddAbove sizes := by
    refine ⟨n, ?_⟩
    intro k hk
    obtain ⟨s, hs⟩ := hk ⊥ (cliqueFree_bot (by norm_num))
    simpa [hs.card_eq] using card_le_univ s
  have hnot : Erdos151.H n + 1 ∉ sizes := by
    intro h
    have hle : Erdos151.H n + 1 ≤ Erdos151.H n := le_csSup hsizes h
    omega
  change ¬ (∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
    ∃ s, F.IsNIndepSet (Erdos151.H n + 1) s) at hnot
  push Not at hnot
  obtain ⟨F, hF, hsmall⟩ := hnot
  refine ⟨F, hF, ?_⟩
  intro s hs
  by_contra! h
  obtain ⟨t, hts, hcard⟩ := exists_subset_card_eq (show Erdos151.H n + 1 ≤ s.card by omega)
  refine hsmall t ⟨?_, hcard⟩
  intro x hx y hy hne
  exact hs (hts hx) (hts hy) hne

private lemma independent_embedding {n c : ℕ} (F : SimpleGraph (Fin n))
    (hF : F.CliqueFree 3) (hc : c ≤ Erdos151.H n) :
    ∃ e : Fin c ↪ Fin n, ∀ i j : Fin c, ¬ F.Adj (e i) (e j) := by
  obtain ⟨s, hs⟩ := OMA.R_Erdos151_erdos_151_R1.exists_indep_H n F hF
  obtain ⟨u, hus, hu⟩ := exists_subset_card_eq (hc.trans_eq hs.card_eq.symm)
  let eq : Fin c ≃ u := (equivFinOfCardEq hu).symm
  let e : Fin c ↪ Fin n := eq.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e, fun i j h => ?_⟩
  exact hs.isIndepSet (hus (eq i).property) (hus (eq j).property) h.ne h

-- General Xu-Xie-Radziszowski step on explicit graphs with embedded independent sets!
set_option maxHeartbeats 1000000 in
private lemma xxr_graph_step {a b c ka kb : ℕ}
    (A : SimpleGraph (Fin a)) (hA : A.CliqueFree 3)
    (hAsmall : ∀ s : Finset (Fin a), A.IsIndepSet (s : Set (Fin a)) → s.card ≤ ka)
    (ea : Fin c ↪ Fin a) (ha : ∀ i j : Fin c, ¬ A.Adj (ea i) (ea j))
    (B : SimpleGraph (Fin b)) (hB : B.CliqueFree 3)
    (hBsmall : ∀ s : Finset (Fin b), B.IsIndepSet (s : Set (Fin b)) → s.card ≤ kb)
    (eb : Fin c ↪ Fin b) (hb : ∀ i j : Fin c, ¬ B.Adj (eb i) (eb j)) :
    ∃ (G : SimpleGraph (Fin (a + b + c))) (eg : Fin (c + c) ↪ Fin (a + b + c)),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin (a + b + c)), G.IsIndepSet (s : Set (Fin (a + b + c))) → s.card ≤ ka + kb) ∧
      (∀ i j : Fin (c + c), ¬ G.Adj (eg i) (eg j)) := by
  let X := (Fin a ⊕ Fin b) ⊕ Fin c
  let matched : Fin a → Fin b → Prop := fun x y => ∃ i : Fin c, ea i = x ∧ eb i = y
  let adj : X → X → Prop := fun p q =>
    match p, q with
    | .inl (.inl x), .inl (.inl y) => A.Adj x y
    | .inl (.inr x), .inl (.inr y) => B.Adj x y
    | .inl (.inl x), .inl (.inr y) | .inl (.inr y), .inl (.inl x) => matched x y
    | .inl (.inl x), .inr i | .inr i, .inl (.inl x) => A.Adj x (ea i)
    | .inl (.inr y), .inr i | .inr i, .inl (.inr y) => B.Adj y (eb i)
    | .inr _, .inr _ => False
  let F : SimpleGraph X :=
    { Adj := adj
      symm := ⟨fun p q h => by
        rcases p with ((x | x) | x) <;> rcases q with ((y | y) | y)
        all_goals first | exact h | exact A.adj_symm h | exact B.adj_symm h⟩
      loopless := ⟨fun p h => by
        rcases p with ((x | x) | x)
        · exact A.irrefl h
        · exact B.irrefl h
        · exact h⟩ }
  have noA (x y z : Fin a) (xy : A.Adj x y) (xz : A.Adj x z) (yz : A.Adj y z) : False :=
    hA _ (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
  have noB (x y z : Fin b) (xy : B.Adj x y) (xz : B.Adj x z) (yz : B.Adj y z) : False :=
    hB _ (is3Clique_triple_iff.mpr ⟨xy, xz, yz⟩)
  have noPairA (x y : Fin a) (z : Fin b) (xy : A.Adj x y)
      (xz : matched x z) (yz : matched y z) : False := by
    obtain ⟨i, rfl, hi⟩ := xz
    obtain ⟨j, rfl, hj⟩ := yz
    exact A.irrefl (eb.injective (hi.trans hj.symm) ▸ xy)
  have noPairB (x y : Fin b) (z : Fin a) (xy : B.Adj x y)
      (xz : matched z x) (yz : matched z y) : False := by
    obtain ⟨i, hi, rfl⟩ := xz
    obtain ⟨j, hj, rfl⟩ := yz
    exact B.irrefl (ea.injective (hi.trans hj.symm) ▸ xy)
  have noCross (x : Fin a) (y : Fin b) (i : Fin c) (hxy : matched x y)
      (hxi : A.Adj x (ea i)) : False := by
    obtain ⟨j, rfl, rfl⟩ := hxy
    exact ha j i hxi
  have hF : F.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
    rcases x with ((x | x) | x) <;> rcases y with ((y | y) | y) <;>
      rcases z with ((z | z) | z) <;> dsimp [F, adj] at hxy hxz hyz
    all_goals first
      | contradiction
      | exact noA _ _ _ hxy hxz hyz
      | exact noA _ _ _ hxz hxy hyz
      | exact noA _ _ _ hyz hxy hxz
      | exact noB _ _ _ hxy hxz hyz
      | exact noB _ _ _ hxz hxy hyz
      | exact noB _ _ _ hyz hxy hxz
      | exact noPairA _ _ _ hxy hxz hyz
      | exact noPairA _ _ _ hxz hxy hyz
      | exact noPairA _ _ _ hyz hxy hxz
      | exact noPairB _ _ _ hxy hxz hyz
      | exact noPairB _ _ _ hxz hxy hyz
      | exact noPairB _ _ _ hyz hxy hxz
      | exact noCross _ _ _ hxy hxz
      | exact noCross _ _ _ hxz hxy
      | exact noCross _ _ _ hxy hyz
      | exact noCross _ _ _ hxz hyz
      | exact noCross _ _ _ hyz hxy
      | exact noCross _ _ _ hyz hxz
  let e₁ : (Fin a ⊕ Fin b) ≃ Fin (a + b) := finSumFinEquiv
  let e₂ : Fin (a + b) ⊕ Fin c ≃ Fin (a + b + c) := finSumFinEquiv
  let e : Fin (a + b + c) ≃ X := ((e₁.sumCongr (Equiv.refl (Fin c))).trans e₂).symm
  let G : SimpleGraph (Fin (a + b + c)) := F.comap e
  have hG_tf : G.CliqueFree 3 := by
    intro s hs
    apply hF (s.map e.toEmbedding)
    refine ⟨?_, by rw [card_map, hs.card_eq]⟩
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hs.isClique hu hv (fun h => hxy (congrArg e h))
  -- Explicit (c + c)-independent embedding into X: left ea(i) and right extras(j)!
  let exX : Fin c ⊕ Fin c ↪ X :=
    { toFun := fun p => match p with
        | .inl i => .inl (.inl (ea i))
        | .inr j => .inr j
      inj' := by
        rintro (i | i) (j | j) h
        · exact congrArg Sum.inl (ea.injective (Sum.inl.inj (Sum.inl.inj h)))
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj h) }
  let eg : Fin (c + c) ↪ Fin (a + b + c) :=
    finSumFinEquiv.symm.toEmbedding.trans (exX.trans e.symm.toEmbedding)
  refine ⟨G, eg, hG_tf, ?_, ?_⟩
  · intro s hs
    let t := s.map e.toEmbedding
    have ht : F.IsIndepSet (t : Set X) := by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hs hu hv (fun h => hxy (congrArg e h))
    let l := t.toLeft.toLeft
    let r := t.toLeft.toRight
    let extras := t.toRight
    let el := extras.filter (fun i => ea i ∉ l)
    let er := extras \ el
    let left := l ∪ el.map ea
    let right := r ∪ er.map eb
    have hl (x : Fin a) (hx : x ∈ l) : Sum.inl (Sum.inl x) ∈ t := by
      simpa only [l, mem_toLeft] using hx
    have hr (x : Fin b) (hx : x ∈ r) : Sum.inl (Sum.inr x) ∈ t := by
      simpa only [r, mem_toRight, mem_toLeft] using hx
    have he (i : Fin c) (hi : i ∈ extras) : Sum.inr i ∈ t := mem_toRight.mp hi
    have hdL : Disjoint l (el.map ea) := by
      refine disjoint_left.mpr fun x hx hxmap => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hxmap
      exact (mem_filter.mp hi).2 hx
    have hdR : Disjoint r (er.map eb) := by
      refine disjoint_left.mpr fun y hy hymap => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hymap
      have hil : ea i ∈ l := by
        by_contra hn
        exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1, hn⟩)
      exact ht (hl _ hil) (hr _ hy) (by
        intro heq
        cases Sum.inl.inj heq)
        (show matched (ea i) (eb i) from ⟨i, rfl, rfl⟩)
    have hindL : A.IsIndepSet (left : Set (Fin a)) := by
      intro x hx y hy hne hadj
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact ht (hl _ hx) (hl _ hy) (fun eq => hne (Sum.inl.inj (Sum.inl.inj eq))) hadj
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
        exact ht (hl _ hx) (he i (mem_filter.mp hi).1) (by simp) hadj
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        exact ht (hl _ hy) (he i (mem_filter.mp hi).1) (by simp) (A.adj_symm hadj)
      · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := mem_map.mp hy
        exact ha i j hadj
    have hindR : B.IsIndepSet (right : Set (Fin b)) := by
      intro x hx y hy hne hadj
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact ht (hr _ hx) (hr _ hy) (fun eq => hne (Sum.inr.inj (Sum.inl.inj eq))) hadj
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
        exact ht (hr _ hx) (he i (mem_sdiff.mp hi).1) (by simp) hadj
      · obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        exact ht (hr _ hy) (he i (mem_sdiff.mp hi).1) (by simp) (B.adj_symm hadj)
      · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        obtain ⟨j, _, rfl⟩ := mem_map.mp hy
        exact hb i j hadj
    have hcl : left.card = l.card + el.card := by
      change (l ∪ el.map ea).card = _
      rw [card_union_of_disjoint hdL, card_map]
    have hcr : right.card = r.card + er.card := by
      change (r ∪ er.map eb).card = _
      rw [card_union_of_disjoint hdR, card_map]
    have hec : er.card + el.card = extras.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have hparts : l.card + r.card = t.toLeft.card := card_toLeft_add_card_toRight
    have htotal : t.toLeft.card + extras.card = t.card := card_toLeft_add_card_toRight
    have hcard : t.card = s.card := card_map _
    have hleft := hAsmall _ hindL
    have hright := hBsmall _ hindR
    omega
  · intro i j hadj
    change F.Adj (e (eg i)) (e (eg j)) at hadj
    have hegi : e (eg i) = exX (finSumFinEquiv.symm i) := by simp [eg]
    have hegj : e (eg j) = exX (finSumFinEquiv.symm j) := by simp [eg]
    rw [hegi, hegj] at hadj
    rcases hpi : finSumFinEquiv.symm i with p | p <;>
      rcases hpj : finSumFinEquiv.symm j with q | q <;>
      rw [hpi, hpj] at hadj
    · change A.Adj (ea p) (ea q) at hadj; exact ha p q hadj
    · change A.Adj (ea p) (ea q) at hadj; exact ha p q hadj
    · change A.Adj (ea q) (ea p) at hadj; exact ha q p hadj
    · change False at hadj; exact hadj

private lemma H_expand_add_le (a b c : ℕ) (hca : c ≤ Erdos151.H a) (hcb : c ≤ Erdos151.H b) :
    Erdos151.H (a + b + c) ≤ Erdos151.H a + Erdos151.H b := by
  obtain ⟨A, hA, hAsmall⟩ := extremal_triangle_free a
  obtain ⟨B, hB, hBsmall⟩ := extremal_triangle_free b
  obtain ⟨ea, ha⟩ := independent_embedding A hA hca
  obtain ⟨eb, hb⟩ := independent_embedding B hB hcb
  obtain ⟨G, _, hG, hGsmall, _⟩ := xxr_graph_step A hA hAsmall ea ha B hB hBsmall eb hb
  exact H_upper_of_witness ⟨G, hG, hGsmall⟩

private lemma H_disj_add_le (a b : ℕ) :
    Erdos151.H (a + b) ≤ Erdos151.H a + Erdos151.H b := by
  simpa using H_expand_add_le a b 0 (Nat.zero_le _) (Nat.zero_le _)

/- ## 5. Concrete Certified Ramsey Bounds -/

private lemma H_two_le : Erdos151.H 2 ≤ 1 := by
  refine H_upper_of_witness ⟨⊤, ?_, ?_⟩
  · intro s hs; have : s.card ≤ 2 := by simpa using Finset.card_le_univ s
    have := hs.card_eq; omega
  · intro s hs; by_contra! hgt
    obtain ⟨t, hts, ht2⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht2
    exact hs (hts (by simp)) (hts (by simp)) hab hab

private lemma H_five_le : Erdos151.H 5 ≤ 2 := by
  obtain ⟨G, _, hG, hcap, _⟩ := circulant_witness_with_indep (m := 5) (cap := 1) (c := 2) 18 ![0, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma witness_eight_with_indep :
    ∃ (G : SimpleGraph (Fin 8)) (e : Fin 3 ↪ Fin 8),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin 8), G.IsIndepSet (s : Set (Fin 8)) → s.card ≤ 3) ∧
      (∀ i j : Fin 3, ¬ G.Adj (e i) (e j)) :=
  circulant_witness_with_indep (m := 8) (cap := 2) (c := 3) 146 ![0, 2, 5]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma H_eight_le : Erdos151.H 8 ≤ 3 := by
  obtain ⟨G, _, hG, hcap, _⟩ := witness_eight_with_indep
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma witness_thirteen_with_indep :
    ∃ (G : SimpleGraph (Fin 13)) (e : Fin 4 ↪ Fin 13),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin 13), G.IsIndepSet (s : Set (Fin 13)) → s.card ≤ 4) ∧
      (∀ i j : Fin 4, ¬ G.Adj (e i) (e j)) :=
  circulant_witness_with_indep (m := 13) (cap := 3) (c := 4) 720 ![0, 1, 2, 3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma H_thirteen_le : Erdos151.H 13 ≤ 4 := by
  obtain ⟨G, _, hG, hcap, _⟩ := witness_thirteen_with_indep
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma witness_twentyOne_with_indep :
    ∃ (G : SimpleGraph (Fin 21)) (e : Fin 6 ↪ Fin 21),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin 21), G.IsIndepSet (s : Set (Fin 21)) → s.card ≤ 6) ∧
      (∀ i j : Fin 6, ¬ G.Adj (e i) (e j)) :=
  circulant_witness_with_indep (m := 21) (cap := 5) (c := 6) 44352 ![0, 1, 2, 3, 4, 5]
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)

private lemma H_twentyOne_le : Erdos151.H 21 ≤ 6 := by
  obtain ⟨G, _, hG, hcap, _⟩ := witness_twentyOne_with_indep
  exact H_upper_of_witness ⟨G, hG, hcap⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private lemma witness_thirtyFive_with_indep :
    ∃ (G : SimpleGraph (Fin 35)) (e : Fin 8 ↪ Fin 35),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin 35), G.IsIndepSet (s : Set (Fin 35)) → s.card ≤ 8) ∧
      (∀ i j : Fin 8, ¬ G.Adj (e i) (e j)) :=
  circulant_witness_with_indep (m := 35) (cap := 7) (c := 8) 3019899600 ![0, 1, 2, 3, 14, 15, 16, 17]
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private lemma H_thirtyFive_le : Erdos151.H 35 ≤ 8 := by
  obtain ⟨G, _, hG, hcap, _⟩ := witness_thirtyFive_with_indep
  exact H_upper_of_witness ⟨G, hG, hcap⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private lemma H_thirtyNine_le : Erdos151.H 39 ≤ 9 := by
  obtain ⟨G, _, hG, hcap, _⟩ := rows_witness_with_indep (n := 39) (cap := 8) (c := 1) [
    8665465938, 17330931845, 138782314762, 2686722580, 347926446121, 17718973008,
    69831237793, 2223522114, 279323903620, 146298439976, 71408568577, 4336948738,
    283551803428, 154754240584, 1344545936, 17450993921, 70334452226, 2189762596,
    279257432136, 8725496976, 279259390468, 77448921128, 429775717440, 70351194241,
    139629695234, 9210824784, 154787909761, 35771654402, 71542292996, 38965150760,
    294347948100, 5654054024, 148714555664, 55870755329, 78454497314, 490297360384,
    51818595408, 38742794756, 35438989584] ![0]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  exact H_upper_of_witness ⟨G, hG, hcap⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private lemma witness_fortySix_with_indep :
    ∃ (G : SimpleGraph (Fin 46)) (e : Fin 10 ↪ Fin 46),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin 46), G.IsIndepSet (s : Set (Fin 46)) → s.card ≤ 10) ∧
      (∀ i j : Fin 10, ¬ G.Adj (e i) (e j)) :=
  rows_witness_with_indep (n := 46) (cap := 9) (c := 10) [
    11683385853442, 275457048785, 6608915021848, 601295461540, 10449924002822,
    2336533725960, 24192494355458, 45093264424970, 4975753728032, 17592465502241,
    35193129861209, 3588722130952, 2406256493336, 13489569792512, 1409026101349,
    8796519137544, 9931307615266, 121333909680, 53957741289474, 1546259530564,
    21990304059393, 1475388408320, 101470208032, 48395825728002, 35880727257152,
    18764796003590, 9346691629088, 2886226453632, 85966572176, 23125265743874,
    4832047173, 35356177082692, 4433520101520, 34383072644, 2336745464072,
    2214593249288, 13744204025856, 22009711431713, 52776560781314, 17661123625241,
    573393040, 35236045920357, 210999714116, 17660981125265, 9758737433152, 2476074075264]
    ![0, 2, 5, 6, 7, 11, 12, 13, 15, 29]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private lemma H_fortySix_le : Erdos151.H 46 ≤ 10 := by
  obtain ⟨G, _, hG, hcap, _⟩ := witness_fortySix_with_indep
  exact H_upper_of_witness ⟨G, hG, hcap⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private lemma witness_fiftyTwo_with_indep :
    ∃ (G : SimpleGraph (Fin 52)) (e : Fin 11 ↪ Fin 52),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin 52), G.IsIndepSet (s : Set (Fin 52)) → s.card ≤ 11) ∧
      (∀ i j : Fin 11, ¬ G.Adj (e i) (e j)) :=
  rows_witness_with_indep (n := 52) (cap := 10) (c := 11) [
    44017215603840, 90164472848640, 4400659583488, 290293904098304, 582788038264832,
    1161177761715200, 2322356060299264, 145510543392769, 612571054082, 400508388356,
    148030347018793, 2328164340858896, 152729039667236, 6409199550530, 1128889273417740,
    658951196639496, 51267212673536, 384004989665312, 767460223486272, 1254544981889544,
    2509227402731776, 2854343191581186, 3141304720557190, 1990667412703237, 2990783296831502,
    3729685175607317, 2815033772425251, 1407941820317783, 1214995247464588, 175990923985232,
    2322306005476024, 141012368949621, 1649302045418, 291370667345360, 582741296950184,
    285873308455761, 290271623441056, 580543247899712, 1161086493702784, 2322172995532032,
    140750646585344, 17189688338, 34362600580, 1125977221959689, 2251954710282258,
    275439747105, 551133284418, 1408477097628800, 140849337991176, 154717683728,
    149808904421408, 18143140382784]
    ![0, 1, 2, 3, 4, 5, 6, 16, 20, 38, 40]
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private lemma H_fiftyTwo_le : Erdos151.H 52 ≤ 11 := by
  obtain ⟨G, _, hG, hcap, _⟩ := witness_fiftyTwo_with_indep
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_fiftyFive_le : Erdos151.H 55 ≤ 12 := by
  obtain ⟨G52, e52, hG52, hcap52, _⟩ := witness_fiftyTwo_with_indep
  let G2 : SimpleGraph (Fin 2) := ⊤
  have hG2 : G2.CliqueFree 3 := by
    intro s hs; have : s.card ≤ 2 := by simpa using Finset.card_le_univ s
    have := hs.card_eq; omega
  have hcap2 : ∀ s : Finset (Fin 2), G2.IsIndepSet (s : Set (Fin 2)) → s.card ≤ 1 := by
    intro s hs; by_contra! hgt
    obtain ⟨t, hts, ht2⟩ := Finset.exists_subset_card_eq hgt
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht2
    exact hs (hts (by simp)) (hts (by simp)) hab hab
  let ea : Fin 1 ↪ Fin 52 := ⟨fun _ => e52 0, fun i j _ => Subsingleton.elim i j⟩
  let eb : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun i j _ => Subsingleton.elim i j⟩
  obtain ⟨G55, _, hG55, hcap55, _⟩ := xxr_graph_step G52 hG52 hcap52 ea
    (fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact G52.irrefl)
    G2 hG2 hcap2 eb (fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact G2.irrefl)
  exact H_upper_of_witness ⟨G55, hG55, hcap55⟩

private lemma H_quarter_base (m : ℕ) (hlo : 32 ≤ m) (hhi : m ≤ 63) : Erdos151.H m ≤ m / 4 := by
  by_cases h35 : m ≤ 35
  · exact (H_mono h35).trans (H_thirtyFive_le.trans (by omega))
  by_cases h39 : m ≤ 39
  · exact (H_mono h39).trans (H_thirtyNine_le.trans (by omega))
  by_cases h46 : m ≤ 46
  · exact (H_mono h46).trans (H_fortySix_le.trans (by omega))
  by_cases h52 : m ≤ 52
  · exact (H_mono h52).trans (H_fiftyTwo_le.trans (by omega))
  by_cases h55 : m ≤ 55
  · exact (H_mono h55).trans (H_fiftyFive_le.trans (by omega))
  by_cases h60 : m ≤ 60
  · have h60_le : Erdos151.H 60 ≤ 14 := (H_disj_add_le 52 8).trans (Nat.add_le_add H_fiftyTwo_le H_eight_le)
    exact (H_mono h60).trans (h60_le.trans (by omega))
  · have h65_le : Erdos151.H 65 ≤ 15 := (H_disj_add_le 52 13).trans (Nat.add_le_add H_fiftyTwo_le H_thirteen_le)
    exact (H_mono (by omega : m ≤ 65)).trans (h65_le.trans (by omega))

private lemma H_quarter_all (m : ℕ) (hm : 32 ≤ m) : Erdos151.H m ≤ m / 4 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m ≤ 63
    · exact H_quarter_base m hm hsmall
    · have h32 : Erdos151.H 32 ≤ 8 := (H_mono (by omega : 32 ≤ 35)).trans H_thirtyFive_le
      have hrest : Erdos151.H (m - 32) ≤ (m - 32) / 4 := ih (m - 32) (by omega) (by omega)
      have hsum : Erdos151.H ((m - 32) + 32) ≤ Erdos151.H (m - 32) + Erdos151.H 32 :=
        H_disj_add_le (m - 32) 32
      rw [Nat.sub_add_cancel (by omega : 32 ≤ m)] at hsum
      omega

private lemma four_mul_H_le (m : ℕ) (hm : 9 ≤ Erdos151.H m) : 4 * Erdos151.H m ≤ m := by
  have hm36 : 36 ≤ m := by
    by_contra! hlt
    have := (H_mono (by omega : m ≤ 35)).trans H_thirtyFive_le
    omega
  have hq := H_quarter_all m (by omega)
  omega

/-- Constructive `115`-vertex XXR witness with `22`-element independent set: `H 115 ≤ 22`! -/
private lemma witness_115_with_indep :
    ∃ (G : SimpleGraph (Fin 115)) (e : Fin 22 ↪ Fin 115),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin 115), G.IsIndepSet (s : Set (Fin 115)) → s.card ≤ 22) ∧
      (∀ i j : Fin 22, ¬ G.Adj (e i) (e j)) := by
  obtain ⟨G52, e52, hG52, hcap52, hind52⟩ := witness_fiftyTwo_with_indep
  exact xxr_graph_step G52 hG52 hcap52 e52 hind52 G52 hG52 hcap52 e52 hind52

private lemma H_115_le : Erdos151.H 115 ≤ 22 := by
  obtain ⟨G, _, hG, hcap, _⟩ := witness_115_with_indep
  exact H_upper_of_witness ⟨G, hG, hcap⟩

/-- Constructive `108`-vertex XXR witness with `20`-element independent set: `H 108 ≤ 21`! -/
private lemma witness_108_with_indep :
    ∃ (G : SimpleGraph (Fin 108)) (e : Fin 20 ↪ Fin 108),
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin 108), G.IsIndepSet (s : Set (Fin 108)) → s.card ≤ 21) ∧
      (∀ i j : Fin 20, ¬ G.Adj (e i) (e j)) := by
  obtain ⟨G52, e52, hG52, hcap52, hind52⟩ := witness_fiftyTwo_with_indep
  obtain ⟨G46, e46, hG46, hcap46, hind46⟩ := witness_fortySix_with_indep
  let ea : Fin 10 ↪ Fin 52 := (Fin.castLEEmb (by decide : 10 ≤ 11)).trans e52
  exact xxr_graph_step G52 hG52 hcap52 ea (fun i j => hind52 _ _) G46 hG46 hcap46 e46 hind46

private lemma H_108_le : Erdos151.H 108 ≤ 21 := by
  obtain ⟨G, _, hG, hcap, _⟩ := witness_108_with_indep
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_102_le : Erdos151.H 102 ≤ 20 := by
  obtain ⟨G46, e46, hG46, hcap46, hind46⟩ := witness_fortySix_with_indep
  obtain ⟨G, _, hG, hcap, _⟩ := xxr_graph_step G46 hG46 hcap46 e46 hind46 G46 hG46 hcap46 e46 hind46
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_95_le : Erdos151.H 95 ≤ 19 := by
  obtain ⟨G52, e52, hG52, hcap52, hind52⟩ := witness_fiftyTwo_with_indep
  obtain ⟨G35, e35, hG35, hcap35, hind35⟩ := witness_thirtyFive_with_indep
  let ea : Fin 8 ↪ Fin 52 := (Fin.castLEEmb (by decide : 8 ≤ 11)).trans e52
  obtain ⟨G95, _, hG95, hcap95, _⟩ :=
    xxr_graph_step G52 hG52 hcap52 ea (fun i j => hind52 _ _) G35 hG35 hcap35 e35 hind35
  exact H_upper_of_witness ⟨G95, hG95, hcap95⟩

private lemma H_126_le : Erdos151.H 126 ≤ 25 := by
  obtain ⟨G115, e115, hG115, hcap115, hind115⟩ := witness_115_with_indep
  obtain ⟨G8, e8, hG8, hcap8, hind8⟩ := witness_eight_with_indep
  let ea : Fin 3 ↪ Fin 115 := (Fin.castLEEmb (by decide : 3 ≤ 22)).trans e115
  obtain ⟨G, _, hG, hcap, _⟩ := xxr_graph_step G115 hG115 hcap115 ea (fun i j => hind115 _ _) G8 hG8 hcap8 e8 hind8
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_132_le : Erdos151.H 132 ≤ 26 := by
  obtain ⟨G115, e115, hG115, hcap115, hind115⟩ := witness_115_with_indep
  obtain ⟨G13, e13, hG13, hcap13, hind13⟩ := witness_thirteen_with_indep
  let ea : Fin 4 ↪ Fin 115 := (Fin.castLEEmb (by decide : 4 ≤ 22)).trans e115
  obtain ⟨G, _, hG, hcap, _⟩ := xxr_graph_step G115 hG115 hcap115 ea (fun i j => hind115 _ _) G13 hG13 hcap13 e13 hind13
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_135_le : Erdos151.H 135 ≤ 27 := by
  obtain ⟨G108, e108, hG108, hcap108, hind108⟩ := witness_108_with_indep
  obtain ⟨G21, e21, hG21, hcap21, hind21⟩ := witness_twentyOne_with_indep
  let ea : Fin 6 ↪ Fin 108 := (Fin.castLEEmb (by decide : 6 ≤ 20)).trans e108
  obtain ⟨G, _, hG, hcap, _⟩ := xxr_graph_step G108 hG108 hcap108 ea (fun i j => hind108 _ _) G21 hG21 hcap21 e21 hind21
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_142_le : Erdos151.H 142 ≤ 28 := by
  obtain ⟨G115, e115, hG115, hcap115, hind115⟩ := witness_115_with_indep
  obtain ⟨G21, e21, hG21, hcap21, hind21⟩ := witness_twentyOne_with_indep
  let ea : Fin 6 ↪ Fin 115 := (Fin.castLEEmb (by decide : 6 ≤ 22)).trans e115
  obtain ⟨G, _, hG, hcap, _⟩ := xxr_graph_step G115 hG115 hcap115 ea (fun i j => hind115 _ _) G21 hG21 hcap21 e21 hind21
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_151_le : Erdos151.H 151 ≤ 29 := by
  obtain ⟨G108, e108, hG108, hcap108, hind108⟩ := witness_108_with_indep
  obtain ⟨G35, e35, hG35, hcap35, hind35⟩ := witness_thirtyFive_with_indep
  let ea : Fin 8 ↪ Fin 108 := (Fin.castLEEmb (by decide : 8 ≤ 20)).trans e108
  obtain ⟨G, _, hG, hcap, _⟩ := xxr_graph_step G108 hG108 hcap108 ea (fun i j => hind108 _ _) G35 hG35 hcap35 e35 hind35
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_158_le : Erdos151.H 158 ≤ 30 := by
  obtain ⟨G115, e115, hG115, hcap115, hind115⟩ := witness_115_with_indep
  obtain ⟨G35, e35, hG35, hcap35, hind35⟩ := witness_thirtyFive_with_indep
  let ea : Fin 8 ↪ Fin 115 := (Fin.castLEEmb (by decide : 8 ≤ 22)).trans e115
  obtain ⟨G, _, hG, hcap, _⟩ := xxr_graph_step G115 hG115 hcap115 ea (fun i j => hind115 _ _) G35 hG35 hcap35 e35 hind35
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_178_le : Erdos151.H 178 ≤ 33 := by
  obtain ⟨G115, e115, hG115, hcap115, hind115⟩ := witness_115_with_indep
  obtain ⟨G52, e52, hG52, hcap52, hind52⟩ := witness_fiftyTwo_with_indep
  let ea : Fin 11 ↪ Fin 115 := (Fin.castLEEmb (by decide : 11 ≤ 22)).trans e115
  obtain ⟨G, _, hG, hcap, _⟩ := xxr_graph_step G115 hG115 hcap115 ea (fun i j => hind115 _ _) G52 hG52 hcap52 e52 hind52
  exact H_upper_of_witness ⟨G, hG, hcap⟩

private lemma H_fifth_base (x : ℕ) (hxlo : 96 ≤ x) (hxhi : x ≤ 210) :
    Erdos151.H x ≤ (x + 4) / 5 := by
  by_cases h102 : x ≤ 102
  · exact (H_mono h102).trans (H_102_le.trans (by omega))
  by_cases h108 : x ≤ 108
  · exact (H_mono h108).trans (H_108_le.trans (by omega))
  by_cases h115 : x ≤ 115
  · exact (H_mono h115).trans (H_115_le.trans (by omega))
  by_cases h117 : x ≤ 117
  · have h : Erdos151.H 117 ≤ 23 := (H_disj_add_le 115 2).trans (Nat.add_le_add H_115_le H_two_le)
    exact (H_mono h117).trans (h.trans (by omega))
  by_cases h120 : x ≤ 120
  · have h : Erdos151.H 120 ≤ 24 := (H_disj_add_le 115 5).trans (Nat.add_le_add H_115_le H_five_le)
    exact (H_mono h120).trans (h.trans (by omega))
  by_cases h126 : x ≤ 126
  · exact (H_mono h126).trans (H_126_le.trans (by omega))
  by_cases h132 : x ≤ 132
  · exact (H_mono h132).trans (H_132_le.trans (by omega))
  by_cases h135 : x ≤ 135
  · exact (H_mono h135).trans (H_135_le.trans (by omega))
  by_cases h142 : x ≤ 142
  · exact (H_mono h142).trans (H_142_le.trans (by omega))
  by_cases h151 : x ≤ 151
  · exact (H_mono h151).trans (H_151_le.trans (by omega))
  by_cases h158 : x ≤ 158
  · exact (H_mono h158).trans (H_158_le.trans (by omega))
  by_cases h161 : x ≤ 161
  · have h : Erdos151.H 161 ≤ 32 := (H_disj_add_le 115 46).trans (Nat.add_le_add H_115_le H_fortySix_le)
    exact (H_mono h161).trans (h.trans (by omega))
  by_cases h178 : x ≤ 178
  · exact (H_mono h178).trans (H_178_le.trans (by omega))
  by_cases h180 : x ≤ 180
  · have h : Erdos151.H 180 ≤ 34 := (H_disj_add_le 178 2).trans (Nat.add_le_add H_178_le H_two_le)
    exact (H_mono h180).trans (h.trans (by omega))
  by_cases h183 : x ≤ 183
  · have h : Erdos151.H 183 ≤ 35 := (H_disj_add_le 178 5).trans (Nat.add_le_add H_178_le H_five_le)
    exact (H_mono h183).trans (h.trans (by omega))
  by_cases h186 : x ≤ 186
  · have h : Erdos151.H 186 ≤ 36 := (H_disj_add_le 178 8).trans (Nat.add_le_add H_178_le H_eight_le)
    exact (H_mono h186).trans (h.trans (by omega))
  by_cases h191 : x ≤ 191
  · have h : Erdos151.H 191 ≤ 37 := (H_disj_add_le 178 13).trans (Nat.add_le_add H_178_le H_thirteen_le)
    exact (H_mono h191).trans (h.trans (by omega))
  by_cases h199 : x ≤ 199
  · have h : Erdos151.H 199 ≤ 39 := (H_disj_add_le 178 21).trans (Nat.add_le_add H_178_le H_twentyOne_le)
    exact (H_mono h199).trans (h.trans (by omega))
  by_cases h204 : x ≤ 204
  · have h : Erdos151.H 204 ≤ 40 := (H_disj_add_le 102 102).trans (Nat.add_le_add H_102_le H_102_le)
    exact (H_mono h204).trans (h.trans (by omega))
  · have h : Erdos151.H 213 ≤ 41 := (H_disj_add_le 178 35).trans (Nat.add_le_add H_178_le H_thirtyFive_le)
    exact (H_mono (by omega : x ≤ 213)).trans (h.trans (by omega))

private lemma H_fifth_all (x : ℕ) (hx : 96 ≤ x) : Erdos151.H x ≤ (x + 4) / 5 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hsmall : x ≤ 210
    · exact H_fifth_base x hx hsmall
    · have hrest : Erdos151.H (x - 115) ≤ ((x - 115) + 4) / 5 := ih (x - 115) (by omega) (by omega)
      have hsum : Erdos151.H ((x - 115) + 115) ≤ Erdos151.H (x - 115) + Erdos151.H 115 :=
        H_disj_add_le (x - 115) 115
      rw [Nat.sub_add_cancel (by omega : 115 ≤ x)] at hsum
      have h115 := H_115_le
      omega

/-- Every `m` with `20 ≤ H m` satisfies `5 * H m ≤ m + 4` (ruling out `χ_c(G) ≤ 5` by pigeonhole!). -/
private lemma five_clique_ramsey_bound (m : ℕ) (hm : 20 ≤ Erdos151.H m) :
    5 * Erdos151.H m ≤ m + 4 := by
  have hm96 : 96 ≤ m := by
    by_contra! hlt
    have := (H_mono (by omega : m ≤ 95)).trans H_95_le
    omega
  have hf := H_fifth_all m hm96
  omega

/-- Constructive superlinear Ramsey growth (`H(m) = o(m)`): iterated XXR doubling from `(35, 8)`
yields `H(2^t (35 + 4 t)) ≤ 8 * 2^t`, hence for EVERY `r : ℕ`, `r * H m ≤ m` eventually! -/
private lemma xxr_tower (t : ℕ) :
    ∃ (n k : ℕ) (G : SimpleGraph (Fin n)) (e : Fin k ↪ Fin n),
      n = (2 ^ t) * (35 + 4 * t) ∧ k = 8 * (2 ^ t) ∧
      G.CliqueFree 3 ∧
      (∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ k) ∧
      (∀ i j : Fin k, ¬ G.Adj (e i) (e j)) := by
  induction t with
  | zero =>
    obtain ⟨G35, e35, hG35, hcap35, hind35⟩ := witness_thirtyFive_with_indep
    exact ⟨35, 8, G35, e35, by norm_num, by norm_num, hG35, hcap35, hind35⟩
  | succ t ih =>
    obtain ⟨n, k, G, e, hn, hk, hG, hcap, hind⟩ := ih
    obtain ⟨G', e', hG', hcap', hind'⟩ := xxr_graph_step G hG hcap e hind G hG hcap e hind
    refine ⟨n + n + k, k + k, G', e', ?_, ?_, hG', hcap', hind'⟩
    · rw [hn, hk]; ring
    · rw [hk]; ring

private lemma H_mul_le (n q : ℕ) : Erdos151.H (q * n) ≤ q * Erdos151.H n := by
  induction q with
  | zero =>
    have h0 := OMA.R_Erdos151_erdos_151_R1.H_le 0
    simpa using h0
  | succ q ih =>
    have h1 : (q + 1) * n = q * n + n := Nat.succ_mul q n
    rw [h1, Nat.succ_mul]
    exact (H_disj_add_le (q * n) n).trans (Nat.add_le_add ih (le_refl _))

private lemma unbounded_ramsey_ratio (r : ℕ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → r * Erdos151.H m ≤ m := by
  let t : ℕ := 2 * r + 2
  obtain ⟨N, K, G, _, hN, hK, hG, hcap, _⟩ := xxr_tower t
  have hHN : Erdos151.H N ≤ K := H_upper_of_witness ⟨G, hG, hcap⟩
  have hKpos : 8 ≤ K := by
    have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
    rw [hK]; omega
  have hNK : (r + 1) * K ≤ N := by
    rw [hN, hK]
    have hlin : 8 * (r + 1) ≤ 35 + 4 * t := by dsimp [t]; omega
    calc (r + 1) * (8 * 2 ^ t) = (8 * (r + 1)) * 2 ^ t := by ring
      _ ≤ (35 + 4 * t) * 2 ^ t := Nat.mul_le_mul_right (2 ^ t) hlin
      _ = 2 ^ t * (35 + 4 * t) := by ring
  refine ⟨r * N, fun m hm => ?_⟩
  have hNpos : 0 < N := by
    have : K ≤ (r + 1) * K := Nat.le_mul_of_pos_left K (Nat.succ_pos r)
    omega
  let q := m / N
  let rem := m % N
  have hdiv : q * N + rem = m := by dsimp [q, rem]; have := Nat.div_add_mod m N; linarith
  have hqr : r ≤ q := (Nat.le_div_iff_mul_le hNpos).mpr hm
  have hrem_lt : rem ≤ N := le_of_lt (Nat.mod_lt m hNpos)
  have hHm : Erdos151.H m ≤ (q + 1) * K := by
    rw [← hdiv]
    calc Erdos151.H (q * N + rem)
        ≤ Erdos151.H (q * N) + Erdos151.H rem := H_disj_add_le (q * N) rem
      _ ≤ q * Erdos151.H N + Erdos151.H N := Nat.add_le_add (H_mul_le N q) (H_mono hrem_lt)
      _ ≤ q * K + K := Nat.add_le_add (Nat.mul_le_mul_left q hHN) hHN
      _ = (q + 1) * K := by ring
  calc r * Erdos151.H m
      ≤ r * ((q + 1) * K) := Nat.mul_le_mul_left r hHm
    _ = r * q * K + r * K := by ring
    _ ≤ r * q * K + q * K := Nat.add_le_add_left (Nat.mul_le_mul_right K hqr) _
    _ = ((r + 1) * K) * q := by ring
    _ ≤ N * q := Nat.mul_le_mul_right q hNK
    _ = q * N := by ring
    _ ≤ m := Nat.le.intro hdiv

/- ## 1. Pure-Kernel Zero-`def` Proof of Bikov's 7-Vertex Link-Extension Lemma -/

private lemma exists_maximal_tf (k : ℕ) (L : SimpleGraph (Fin k))
    (hk : k ≤ 7) (ht : L.CliqueFree 3) :
    ∃ (f : Fin k ↪ Fin 7) (M : SimpleGraph (Fin 7)),
      (∀ x y z : Fin 7, M.Adj x y → M.Adj y z → M.Adj z x → False) ∧
      (∀ x y : Fin 7, x ≠ y → ¬ M.Adj x y → ∃ z : Fin 7, M.Adj x z ∧ M.Adj y z) ∧
      (∀ x y : Fin k, L.Adj x y → M.Adj (f x) (f y)) := by
  let f : Fin k ↪ Fin 7 := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  let B : Fin 7 → Fin 7 → Prop := fun x y => ∃ i j : Fin k, f i = x ∧ f j = y ∧ L.Adj i j
  have hBsym : ∀ x y, B x y → B y x := fun x y ⟨i, j, hix, hjy, hij⟩ =>
    ⟨j, i, hjy, hix, L.adj_symm hij⟩
  have hBloopy : ∀ x, ¬ B x x := fun x ⟨i, j, hix, hjx, hij⟩ =>
    L.loopless.irrefl i (f.injective (hix.trans hjx.symm) ▸ hij)
  have hBtf : ∀ x y z, B x y → B y z → B z x → False := by
    intro x y z ⟨i, j, hix, hjy, hij⟩ ⟨j', l, hj'y, hlz, hjl⟩ ⟨l', i', hl'z, hix', hli⟩
    have hj : j = j' := f.injective (hjy.trans hj'y.symm)
    have hl : l = l' := f.injective (hlz.trans hl'z.symm)
    have hi : i' = i := f.injective (hix'.trans hix.symm)
    subst j'; subst l'; subst i'
    have hneij : i ≠ j := fun h => L.loopless.irrefl i (h ▸ hij)
    have hnejl : j ≠ l := fun h => L.loopless.irrefl j (h ▸ hjl)
    have hneil : i ≠ l := fun h => L.loopless.irrefl l (h ▸ hli)
    exact ht {i, j, l} (is3Clique_triple_iff.mpr ⟨hij, L.adj_symm hli, hjl⟩)
  let S₀ : Finset (Fin 7 × Fin 7) := Finset.univ.filter fun p => B p.1 p.2
  let Good : Finset (Fin 7 × Fin 7) → Prop := fun s =>
    (∀ x y, (x, y) ∈ s → (y, x) ∈ s) ∧
    (∀ x, (x, x) ∉ s) ∧
    (∀ x y z, (x, y) ∈ s → (y, z) ∈ s → (z, x) ∈ s → False) ∧
    (∀ i j, L.Adj i j → (f i, f j) ∈ s)
  let C : Finset (Finset (Fin 7 × Fin 7)) := Finset.univ.powerset.filter Good
  have hS₀_good : Good S₀ :=
    ⟨fun x y h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBsym x y (Finset.mem_filter.mp h).2⟩,
     fun x h => hBloopy x (Finset.mem_filter.mp h).2,
     fun x y z hxy hyz hzx => hBtf x y z (Finset.mem_filter.mp hxy).2 (Finset.mem_filter.mp hyz).2 (Finset.mem_filter.mp hzx).2,
     fun i j hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, j, rfl, rfl, hij⟩⟩⟩
  have hC : C.Nonempty := ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS₀_good⟩⟩
  have hnset : (C.image Finset.card).Nonempty := hC.image _
  let mcard : ℕ := (C.image Finset.card).max' hnset
  obtain ⟨S, hSC, hSn⟩ := Finset.mem_image.mp (Finset.max'_mem (C.image Finset.card) hnset)
  have hSgood : Good S := (Finset.mem_filter.mp hSC).2
  have hSmax : ∀ T : Finset (Fin 7 × Fin 7), Good T → T.card ≤ S.card := by
    intro T hT
    have hTm : T ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hT⟩
    exact (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hTm)).trans_eq hSn.symm
  let M : SimpleGraph (Fin 7) :=
    { Adj := fun x y => (x, y) ∈ S
      symm := ⟨fun x y h => hSgood.1 x y h⟩
      loopless := ⟨fun x h => hSgood.2.1 x h⟩ }
  refine ⟨f, M, hSgood.2.2.1, ?_, hSgood.2.2.2⟩
  intro x y hxy hnot
  by_contra hsat
  have hNoCommon : ∀ z : Fin 7, ¬ ((x, z) ∈ S ∧ (y, z) ∈ S) := fun z hz =>
    hsat ⟨z, hz.1, hz.2⟩
  let T : Finset (Fin 7 × Fin 7) := S ∪ {(x, y), (y, x)}
  let Extra : Fin 7 → Fin 7 → Prop := fun a b => (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  have memT : ∀ a b : Fin 7, (a, b) ∈ T ↔ (a, b) ∈ S ∨ Extra a b := by
    intro a b; simp [T, Extra, Prod.mk.injEq]; tauto
  have hextra : ∀ a b : Fin 7, Extra a b → Extra b a := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  have hTloop : ∀ a : Fin 7, (a, a) ∉ T := by
    intro a ha
    rcases (memT a a).mp ha with hs | (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
    · exact hSgood.2.1 a hs
    · exact hxy h2
    · exact hxy h2.symm
  have htwoNew : ∀ a b c : Fin 7, Extra a b → Extra b c → c = a := by
    rintro a b c (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
    · exact (hxy.symm h1).elim
    · rfl
    · rfl
    · exact (hxy h1).elim
  have hsingleNew : ∀ a b c : Fin 7, Extra a b → (b, c) ∈ S → (c, a) ∈ S → False := by
    rintro a b c (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hbc hca
    · exact hNoCommon c ⟨hSgood.1 c a hca, hbc⟩
    · exact hNoCommon c ⟨hbc, hSgood.1 c a hca⟩
  have hTgood : Good T := by
    refine ⟨?_, hTloop, ?_, fun i j hij => (memT _ _).mpr (Or.inl (hSgood.2.2.2 i j hij))⟩
    · intro a b hab
      exact (memT b a).mpr (((memT a b).mp hab).imp (hSgood.1 a b) (hextra a b))
    · intro a b c hab hbc hca
      rcases (memT a b).mp hab with habS | habE
      · rcases (memT b c).mp hbc with hbcS | hbcE
        · rcases (memT c a).mp hca with hcaS | hcaE
          · exact hSgood.2.2.1 a b c habS hbcS hcaS
          · exact hsingleNew c a b hcaE habS hbcS
        · rcases (memT c a).mp hca with hcaS | hcaE
          · exact hsingleNew b c a hbcE hcaS habS
          · rw [htwoNew b c a hbcE hcaE] at habS; exact hSgood.2.1 b habS
      · rcases (memT b c).mp hbc with hbcS | hbcE
        · rcases (memT c a).mp hca with hcaS | hcaE
          · exact hsingleNew a b c habE hbcS hcaS
          · rw [htwoNew c a b hcaE habE] at hbcS; exact hSgood.2.1 c hbcS
        · rw [htwoNew a b c habE hbcE] at hca
          exact hTloop a hca
  have hstrict : S ⊂ T := ⟨Finset.subset_union_left, fun hTS =>
    hnot (hTS ((memT x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  exact (not_le_of_gt (Finset.card_lt_card hstrict)) (hSmax T hTgood)

private lemma exists_c5_of_not_bipartite (M : SimpleGraph (Fin 7))
    (ht : ∀ x y z : Fin 7, M.Adj x y → M.Adj y z → M.Adj z x → False)
    (hs : ∀ x y : Fin 7, x ≠ y → ¬ M.Adj x y → ∃ z : Fin 7, M.Adj x z ∧ M.Adj y z)
    (hb : ¬ ∃ d : Fin 7 → Bool, ∀ x y : Fin 7, M.Adj x y → d x ≠ d y) :
    ∃ a : Equiv.Perm (Fin 7),
      M.Adj (a 0) (a 1) ∧ M.Adj (a 1) (a 2) ∧ M.Adj (a 2) (a 3) ∧
      M.Adj (a 3) (a 4) ∧ M.Adj (a 4) (a 0) := by
  by_contra hno
  have swapAt (p : Equiv.Perm (Fin 7)) (i b : Fin 7) : (Equiv.swap (p i) b * p) i = b := by simp
  have swapKeep (p : Equiv.Perm (Fin 7)) (i j b : Fin 7) (hij : i ≠ j) (hbp : b ≠ p j) :
      (Equiv.swap (p i) b * p) j = p j := by
    have hp : p j ≠ p i := fun h => hij (p.injective h).symm
    change Equiv.swap (p i) b (p j) = p j
    simp [Equiv.swap_apply_def, hp, hbp.symm]
  apply hb
  refine ⟨fun x => if M.Adj 0 x then true else false, ?_⟩
  intro x y hxy
  by_cases hx : M.Adj 0 x
  · by_cases hy : M.Adj 0 y
    · exact (ht 0 x y hx hxy (M.adj_symm hy)).elim
    · simp [hx, hy]
  · by_cases hy : M.Adj 0 y
    · simp [hx, hy]
    · have hx0 : x ≠ 0 := fun h => hy (h ▸ hxy)
      have hy0 : y ≠ 0 := fun h => hx (h ▸ M.adj_symm hxy)
      have hxy' : x ≠ y := M.ne_of_adj hxy
      obtain ⟨z, h0z, hxz⟩ := hs 0 x hx0.symm hx
      obtain ⟨w, h0w, hyw⟩ := hs 0 y hy0.symm hy
      have hz0 : z ≠ 0 := (M.ne_of_adj h0z).symm
      have hzx : z ≠ x := (M.ne_of_adj hxz).symm
      have hzy : z ≠ y := fun h => hy (h ▸ h0z)
      have hw0 : w ≠ 0 := (M.ne_of_adj h0w).symm
      have hwx : w ≠ x := fun h => hx (h ▸ h0w)
      have hwy : w ≠ y := (M.ne_of_adj hyw).symm
      have hzw : z ≠ w := fun h => ht x y z hxy (h ▸ hyw) (M.adj_symm hxz)
      let p0 : Equiv.Perm (Fin 7) := 1
      have hp00 : p0 0 = 0 := rfl
      let p1 : Equiv.Perm (Fin 7) := Equiv.swap (p0 1) z * p0
      have hp10 : p1 0 = 0 := (swapKeep p0 1 0 z (by decide) (by simpa [hp00] using hz0)).trans hp00
      have hp11 : p1 1 = z := swapAt p0 1 z
      let p2 : Equiv.Perm (Fin 7) := Equiv.swap (p1 2) x * p1
      have hp20 : p2 0 = 0 := (swapKeep p1 2 0 x (by decide) (by simpa [hp10] using hx0)).trans hp10
      have hp21 : p2 1 = z := (swapKeep p1 2 1 x (by decide) (by simpa [hp11] using hzx.symm)).trans hp11
      have hp22 : p2 2 = x := swapAt p1 2 x
      let p3 : Equiv.Perm (Fin 7) := Equiv.swap (p2 3) y * p2
      have hp30 : p3 0 = 0 := (swapKeep p2 3 0 y (by decide) (by simpa [hp20] using hy0)).trans hp20
      have hp31 : p3 1 = z := (swapKeep p2 3 1 y (by decide) (by simpa [hp21] using hzy.symm)).trans hp21
      have hp32 : p3 2 = x := (swapKeep p2 3 2 y (by decide) (by simpa [hp22] using hxy'.symm)).trans hp22
      have hp33 : p3 3 = y := swapAt p2 3 y
      let p4 : Equiv.Perm (Fin 7) := Equiv.swap (p3 4) w * p3
      have hp40 : p4 0 = 0 := (swapKeep p3 4 0 w (by decide) (by simpa [hp30] using hw0)).trans hp30
      have hp41 : p4 1 = z := (swapKeep p3 4 1 w (by decide) (by simpa [hp31] using hzw.symm)).trans hp31
      have hp42 : p4 2 = x := (swapKeep p3 4 2 w (by decide) (by simpa [hp32] using hwx)).trans hp32
      have hp43 : p4 3 = y := (swapKeep p3 4 3 w (by decide) (by simpa [hp33] using hwy)).trans hp33
      have hp44 : p4 4 = w := swapAt p3 4 w
      exact False.elim (hno ⟨p4, by rw [hp40, hp41, hp42, hp43, hp44]; exact ⟨h0z, M.adj_symm hxz, hxy, hyw, M.adj_symm h0w⟩⟩)

private lemma outside_deg_two_in_c5 (M : SimpleGraph (Fin 7))
    (ht : ∀ x y z : Fin 7, M.Adj x y → M.Adj y z → M.Adj z x → False)
    (hs : ∀ x y : Fin 7, x ≠ y → ¬ M.Adj x y → ∃ z : Fin 7, M.Adj x z ∧ M.Adj y z)
    (a : Equiv.Perm (Fin 7))
    (ha : M.Adj (a 0) (a 1) ∧ M.Adj (a 1) (a 2) ∧ M.Adj (a 2) (a 3) ∧ M.Adj (a 3) (a 4) ∧ M.Adj (a 4) (a 0)) :
    ∀ u : Fin 7, (u = a 5 ∨ u = a 6) →
      ∃ i j : Fin 5, i ≠ j ∧ ∀ l : Fin 5, M.Adj u (a (Fin.castLE (by decide : 5 ≤ 7) l)) ↔ l = i ∨ l = j := by
  let onC : Fin 5 → Fin 7 := Fin.castLE (by decide : 5 ≤ 7)
  intro u hu
  let x : Fin 5 → Fin 7 := fun i => a (onC i)
  let P : Fin 5 → Prop := fun i => M.Adj u (x i)
  have five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> simp
  have idx (r : Fin 5) :
      (r + 1) + 1 = r + 2 ∧ (r + 2) + 1 = r + 3 ∧ (r + 3) + 2 = r ∧ (r + 4) + 1 = r ∧
      r + 2 ≠ r ∧ r + 3 ≠ r := by fin_cases r <;> decide
  have offsets (r l : Fin 5) :
      l = r ∨ l = r + 1 ∨ l = r + 2 ∨ l = r + 3 ∨ l = r + 4 := by
    fin_cases r <;> fin_cases l <;> decide
  obtain ⟨h01, h12, h23, h34, h40⟩ := ha
  have edge (r : Fin 5) : M.Adj (x r) (x (r + 1)) := by
    rcases five r with rfl | rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h40
  have edge23 (r : Fin 5) : M.Adj (x (r + 2)) (x (r + 3)) := by rw [← (idx r).2.1]; exact edge (r + 2)
  have edge40 (r : Fin 5) : M.Adj (x (r + 4)) (x r) := by
    have h := edge (r + 4); rw [(idx r).2.2.2.1] at h; exact h
  have chord (r : Fin 5) : ¬ M.Adj (x r) (x (r + 2)) := by
    intro h; have hnext := edge (r + 1); rw [(idx r).1] at hnext
    exact ht (x r) (x (r + 1)) (x (r + 2)) (edge r) hnext (M.adj_symm h)
  have ind (i j : Fin 5) (e : M.Adj (x i) (x j)) (hi : P i) (hj : P j) : False :=
    ht u (x i) (x j) hi e (M.adj_symm hj)
  have cover (z : Fin 7) : (∃ i : Fin 5, z = x i) ∨ z = a 5 ∨ z = a 6 := by
    let w : Fin 7 := a.symm z
    have hw : a w = z := a.apply_symm_apply z
    by_cases h : w.val < 5
    · exact Or.inl ⟨⟨w.val, h⟩, hw.symm.trans (congrArg a (Fin.ext rfl))⟩
    · have hv : w.val = 5 ∨ w.val = 6 := by have := w.isLt; omega
      rcases hv with h5 | h6
      · exact Or.inr (Or.inl (hw.symm.trans (congrArg a (Fin.ext h5))))
      · exact Or.inr (Or.inr (hw.symm.trans (congrArg a (Fin.ext h6))))
  have une (i : Fin 5) : u ≠ x i := by
    intro he; have hi := i.isLt
    rcases hu with h | h
    · have hv := congrArg Fin.val (a.injective (h.symm.trans he)); change 5 = i.val at hv; omega
    · have hv := congrArg Fin.val (a.injective (h.symm.trans he)); change 6 = i.val at hv; omega
  obtain ⟨v, hv⟩ : ∃ v : Fin 7, ∀ z : Fin 7, (z = a 5 ∨ z = a 6) → z ≠ u → z = v := by
    rcases hu with h | h
    · exact ⟨a 6, fun z hz hn => hz.elim (fun hz5 => (hn (hz5.trans h.symm)).elim) id⟩
    · exact ⟨a 5, fun z hz hn => hz.elim id (fun hz6 => (hn (hz6.trans h.symm)).elim)⟩
  have force (i : Fin 5) (hi : ¬ P i) (hn : ∀ j : Fin 5, P j → ¬ M.Adj (x i) (x j)) : M.Adj v (x i) := by
    obtain ⟨z, huz, hiz⟩ := hs u (x i) (une i) hi
    rcases cover z with ⟨j, hj⟩ | hz
    · rw [hj] at huz hiz; exact (hn j huz hiz).elim
    · have hzu : z ≠ u := fun he => M.loopless.irrefl u (he ▸ huz)
      rw [hv z hz hzu] at hiz; exact M.adj_symm hiz
  have pair : ∃ i j : Fin 5, i ≠ j ∧ P i ∧ P j := by
    by_contra hn
    by_cases hex : ∃ r : Fin 5, P r
    · obtain ⟨r, hr⟩ := hex
      have unique (j : Fin 5) (hj : P j) : j = r := by by_contra hne; exact hn ⟨j, r, hne, hj, hr⟩
      have e2 := force (r + 2) (fun h => (idx r).2.2.2.2.1 (unique _ h))
        (fun j hj he => chord r (M.adj_symm (unique j hj ▸ he)))
      have e3 := force (r + 3) (fun h => (idx r).2.2.2.2.2 (unique _ h)) (by
        intro j hj he; rw [unique j hj] at he; apply chord (r + 3); rw [(idx r).2.2.1]; exact he)
      exact ht v (x (r + 2)) (x (r + 3)) e2 (edge23 r) (M.adj_symm e3)
    · have empty (i : Fin 5) : ¬ P i := fun hi => hex ⟨i, hi⟩
      exact ht v (x 0) (x 1) (force 0 (empty 0) fun j hj => (empty j hj).elim) h01
        (M.adj_symm (force 1 (empty 1) fun j hj => (empty j hj).elim))
  have pack (r : Fin 5) (hr : P r) (hr2 : P (r + 2)) :
      ∃ i j : Fin 5, i ≠ j ∧ ∀ l : Fin 5, P l ↔ l = i ∨ l = j := by
    refine ⟨r, r + 2, (idx r).2.2.2.2.1.symm, fun l => ⟨fun hl => ?_, fun hl =>
      hl.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ hr2)⟩⟩
    rcases offsets r l with h | h | h | h | h
    · exact Or.inl h
    · rw [h] at hl; exact (ind r (r + 1) (edge r) hr hl).elim
    · exact Or.inr h
    · rw [h] at hl; exact (ind (r + 2) (r + 3) (edge23 r) hr2 hl).elim
    · rw [h] at hl; exact (ind (r + 4) r (edge40 r) hl hr).elim
  obtain ⟨i, j, hij, hi, hj⟩ := pair
  rcases offsets i j with h | h | h | h | h
  · exact (hij h.symm).elim
  · rw [h] at hj; exact (ind i (i + 1) (edge i) hi hj).elim
  · rw [h] at hj; exact pack i hi hj
  · apply pack j hj; rw [h, (idx i).2.2.1]; exact hi
  · rw [h] at hj; exact (ind (i + 4) i (edge40 i) hj hi).elim

/- Finite dihedral + 3-template cover certificate on `Fin 7` (zero `def`s!). -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
private lemma cover_pattern_cert :
    ∀ i j k l : Fin 5, i ≠ j → k ≠ l →
      ¬ (j = i + 1 ∨ i = j + 1) → ¬ (l = k + 1 ∨ k = l + 1) →
      ∃ (r : Fin 5) (b : Bool) (t : Fin 3),
        let cyc : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
        let onC : Fin 5 → Fin 7 := Fin.castLE (by decide : 5 ≤ 7)
        let pat : List (Fin 7 × Fin 7) := cyc ++
          ([(5, onC i), (5, onC j), (6, onC k), (6, onC l)] ++
            (if (i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l) then [(5, 6)] else []))
        let rel : Fin 7 → Fin 7 := fun x =>
          if h : x.val < 5 then onC (if b then r - ⟨x.val, h⟩ else r + ⟨x.val, h⟩) else x
        let tmpl : List (Fin 7 × Fin 7) := cyc ++
          (if t.val = 0 then [(5, 0), (5, 2), (6, 0), (6, 2)]
           else if t.val = 1 then [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
           else [(5, 0), (5, 2), (6, 2), (6, 4)])
        pat.all (fun e => decide ((rel e.1, rel e.2) ∈ tmpl ∨ (rel e.2, rel e.1) ∈ tmpl)) = true := by
  decide

/- Bitmask verification of all `2^10 = 1024` edge colorings against `2^7 = 128` vertex colorings
on each of the 3 templates (zero `def`s!). -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private lemma template_bitmask_cert (t : Fin 3) :
    let tmpl : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] ++
      (if t.val = 0 then [(5, 0), (5, 2), (6, 0), (6, 2)]
       else if t.val = 1 then [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
       else [(5, 0), (5, 2), (6, 2), (6, 4)])
    (List.range 1024).all (fun emask =>
      (List.range 128).any (fun vmask =>
        (List.range tmpl.length).all (fun idx =>
          let e := tmpl.getD idx (0, 0)
          let ce := emask.testBit idx
          !((vmask.testBit e.1.val == ce) && (vmask.testBit e.2.val == ce))))) = true := by
  fin_cases t <;> decide

private lemma biconical_template_extend (t : Fin 3) (c : Fin 7 → Fin 7 → Bool)
    (hc : ∀ x y : Fin 7, c x y = c y x) :
    let tmpl : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] ++
      (if t.val = 0 then [(5, 0), (5, 2), (6, 0), (6, 2)]
       else if t.val = 1 then [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
       else [(5, 0), (5, 2), (6, 2), (6, 4)])
    ∃ d : Fin 7 → Bool, ∀ x y : Fin 7,
      ((x, y) ∈ tmpl ∨ (y, x) ∈ tmpl) → ¬ (d x = c x y ∧ d y = c x y) := by
  intro tmpl
  have hlen : tmpl.length ≤ 10 := by fin_cases t <;> decide
  let emask : ℕ := ∑ idx ∈ Finset.range tmpl.length,
    if c (tmpl.getD idx (0, 0)).1 (tmpl.getD idx (0, 0)).2 then 2 ^ idx else 0
  have hemask_lt : emask < 1024 := by
    have h1 : emask ≤ ∑ idx ∈ Finset.range tmpl.length, 2 ^ idx := by
      refine Finset.sum_le_sum fun idx _ => ?_
      split_ifs
      · exact le_refl _
      · exact Nat.zero_le _
    have h2 : ∑ idx ∈ Finset.range tmpl.length, 2 ^ idx ≤ ∑ idx ∈ Finset.range 10, 2 ^ idx :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hlen)
    have h3 : (∑ idx ∈ Finset.range 10, 2 ^ idx : ℕ) = 1023 := by decide
    omega
  have hpow_sum : ∀ r : ℕ, ∑ j ∈ Finset.range r, 2 ^ j < 2 ^ r := by
    intro r; induction r with
    | zero => simp
    | succ r ihr => rw [Finset.sum_range_succ, pow_succ]; omega
  -- Extract individual bits of emask via binary uniqueness!
  have hbit : ∀ idx < tmpl.length,
      emask.testBit idx = c (tmpl.getD idx (0, 0)).1 (tmpl.getD idx (0, 0)).2 := by
    intro idx0 hidx0
    have haux : ∀ (m : ℕ) (f : ℕ → Bool) (idx : ℕ), idx < m →
        (∑ j ∈ Finset.range m, if f j then 2 ^ j else 0).testBit idx = f idx := by
      intro m f
      induction m with
      | zero => intro idx h; omega
      | succ m ih =>
        intro idx hidx
        rw [Finset.sum_range_succ]
        have hlt_pow : ∑ j ∈ Finset.range m, (if f j then 2 ^ j else 0) < 2 ^ m := by
          calc ∑ j ∈ Finset.range m, (if f j then 2 ^ j else 0)
              ≤ ∑ j ∈ Finset.range m, 2 ^ j := Finset.sum_le_sum fun j _ => by
                split_ifs
                · exact le_refl _
                · exact Nat.zero_le _
            _ < 2 ^ m := hpow_sum m
        by_cases heq : idx = m
        · subst heq
          cases hfm : f idx
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact Nat.testBit_lt_two_pow hlt_pow
          · simp only [↓reduceIte]
            have hdiv : ((∑ j ∈ Finset.range idx, if f j then 2 ^ j else 0) + 2 ^ idx) / 2 ^ idx = 1 := by
              rw [Nat.add_div_right _ (Nat.two_pow_pos idx), Nat.div_eq_of_lt hlt_pow]
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
            rfl
        · have hlt_m : idx < m := by omega
          cases hfm : f m
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            exact ih idx hlt_m
          · simp only [↓reduceIte]
            have hmod : (((∑ j ∈ Finset.range m, if f j then 2 ^ j else 0) + 2 ^ m) / 2 ^ idx) % 2 =
                ((∑ j ∈ Finset.range m, if f j then 2 ^ j else 0) / 2 ^ idx) % 2 := by
              have hdvd : 2 ^ (idx + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hlt_m
              obtain ⟨q, hq⟩ := hdvd
              have hstep : ((∑ j ∈ Finset.range m, if f j then 2 ^ j else 0) + 2 ^ m) / 2 ^ idx =
                  (∑ j ∈ Finset.range m, if f j then 2 ^ j else 0) / 2 ^ idx + 2 * q := by
                have h2m : 2 ^ m = 2 ^ idx * (2 * q) := by rw [hq, pow_succ]; ring
                rw [h2m, Nat.add_mul_div_left _ _ (Nat.two_pow_pos idx)]
              rw [hstep, Nat.add_mul_mod_self_left]
            have htb : ∀ a : ℕ, a.testBit idx = decide ((a / 2 ^ idx) % 2 = 1) := by
              intro a
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
              by_cases hm2 : (a / 2 ^ idx) % 2 = 0
              · simp [hm2]
              · have hm1 : (a / 2 ^ idx) % 2 = 1 := by omega
                simp [hm1]
            rw [htb, hmod, ← htb, ih idx hlt_m]
    exact haux tmpl.length (fun j => c (tmpl.getD j (0, 0)).1 (tmpl.getD j (0, 0)).2) idx0 hidx0
  have hall := template_bitmask_cert t
  dsimp only at hall
  have hany := List.all_eq_true.mp hall emask (List.mem_range.mpr hemask_lt)
  obtain ⟨vmask, _, hvmask⟩ := List.any_eq_true.mp hany
  refine ⟨fun x => vmask.testBit x.val, ?_⟩
  have horiented : ∀ x y : Fin 7, (x, y) ∈ tmpl →
      ¬ (vmask.testBit x.val = c x y ∧ vmask.testBit y.val = c x y) := by
    intro x y hmem
    obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hmem
    have hok := List.all_eq_true.mp hvmask idx (List.mem_range.mpr hidx_lt)
    have hgd : tmpl.getD idx (0, 0) = (x, y) := by simp [List.getD, hidx_lt, hget]
    have hb := hbit idx hidx_lt
    rw [hgd] at hok hb
    dsimp only at hok hb
    rw [hb] at hok
    rintro ⟨h1, h2⟩
    simp [h1, h2] at hok
  intro x y hxy
  rcases hxy with hxy | hyx
  · exact horiented x y hxy
  · rintro ⟨h1, h2⟩
    exact horiented y x hyx ⟨h2.trans (hc x y), h1.trans (hc x y)⟩

/-- **Bikov's 7-Vertex Link-Extension Lemma** (zero `def`s, pure kernel!). -/
private lemma bikov_seven_link_extension (k : ℕ) (L : SimpleGraph (Fin k))
    (hk : k ≤ 7) (ht : L.CliqueFree 3)
    (c : Fin k → Fin k → Bool) (hc : ∀ x y : Fin k, c x y = c y x) :
    ∃ d : Fin k → Bool, ∀ x y : Fin k, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  obtain ⟨f, M, htM, hsM, hmap⟩ := exists_maximal_tf k L hk ht
  by_cases hb : ∃ d : Fin 7 → Bool, ∀ x y : Fin 7, M.Adj x y → d x ≠ d y
  · obtain ⟨d, hd⟩ := hb
    exact ⟨fun i => d (f i), fun i j hij hbad =>
      hd (f i) (f j) (hmap i j hij) (hbad.1.trans hbad.2.symm)⟩
  · obtain ⟨a, ha⟩ := exists_c5_of_not_bipartite M htM hsM hb
    have ho := outside_deg_two_in_c5 M htM hsM a ha
    obtain ⟨i, j, hij, h5⟩ := ho (a 5) (Or.inl rfl)
    obtain ⟨k0, l0, hkl, h6⟩ := ho (a 6) (Or.inr rfl)
    let onC : Fin 5 → Fin 7 := Fin.castLE (by decide : 5 ≤ 7)
    have cyc_facts :
        (∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧
        (∀ m : Fin 5, (onC m, onC (m + 1)) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] : List (Fin 7 × Fin 7))) ∧
        (∀ m n : Fin 5, m ≠ n → ¬ (n = m + 1 ∨ m = n + 1) →
          ∃ z : Fin 5, (z = m + 1 ∨ m = z + 1) ∧ (z = n + 1 ∨ n = z + 1)) := by
      refine ⟨fun m => by fin_cases m <;> simp, ?_, ?_⟩
      · intro m; fin_cases m <;> decide
      · intro m n; fin_cases m <;> fin_cases n <;> decide
    have edge (m : Fin 5) : M.Adj (a (onC m)) (a (onC (m + 1))) := by
      rcases cyc_facts.1 m with rfl | rfl | rfl | rfl | rfl
      · exact ha.1
      · exact ha.2.1
      · exact ha.2.2.1
      · exact ha.2.2.2.1
      · exact ha.2.2.2.2
    have stepEdge {m n : Fin 5} (h : n = m + 1 ∨ m = n + 1) : M.Adj (a (onC m)) (a (onC n)) :=
      h.elim (fun h1 => h1 ▸ edge m) (fun h2 => h2 ▸ M.adj_symm (edge n))
    have notStep (u : Fin 7) {m n : Fin 5}
        (hm : M.Adj u (a (onC m))) (hn : M.Adj u (a (onC n))) : ¬ (n = m + 1 ∨ m = n + 1) :=
      fun h => htM u (a (onC m)) (a (onC n)) hm (stepEdge h) (M.adj_symm hn)
    have n5 : ¬ (j = i + 1 ∨ i = j + 1) :=
      notStep (a 5) ((h5 i).2 (Or.inl rfl)) ((h5 j).2 (Or.inr rfl))
    have n6 : ¬ (l0 = k0 + 1 ∨ k0 = l0 + 1) :=
      notStep (a 6) ((h6 k0).2 (Or.inl rfl)) ((h6 l0).2 (Or.inr rfl))
    obtain ⟨r, b, t, hcert⟩ := cover_pattern_cert i j k0 l0 hij hkl n5 n6
    let rel : Fin 7 → Fin 7 := fun x =>
      if h : x.val < 5 then onC (if b then r - ⟨x.val, h⟩ else r + ⟨x.val, h⟩) else x
    let relInv : Fin 7 → Fin 7 := fun x =>
      let r' : Fin 5 := if b then r else 0 - r
      if h : x.val < 5 then onC (if b then r' - ⟨x.val, h⟩ else r' + ⟨x.val, h⟩) else x
    have hdih : ∀ (r0 : Fin 5) (b0 : Bool),
        let rel0 : Fin 7 → Fin 7 := fun x =>
          if h : x.val < 5 then onC (if b0 then r0 - ⟨x.val, h⟩ else r0 + ⟨x.val, h⟩) else x
        let relInv0 : Fin 7 → Fin 7 := fun x =>
          let r' : Fin 5 := if b0 then r0 else 0 - r0
          if h : x.val < 5 then onC (if b0 then r' - ⟨x.val, h⟩ else r' + ⟨x.val, h⟩) else x
        (∀ x : Fin 7, relInv0 (rel0 x) = x) ∧ (∀ x : Fin 7, rel0 (relInv0 x) = x) := by decide
    have hrel_inv : (∀ x : Fin 7, relInv (rel x) = x) ∧ (∀ x : Fin 7, rel (relInv x) = x) :=
      hdih r b
    let permRel : Equiv.Perm (Fin 7) := ⟨rel, relInv, hrel_inv.1, hrel_inv.2⟩
    let ePerm : Equiv.Perm (Fin 7) := a.symm.trans permRel
    let tmpl : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] ++
      (if t.val = 0 then [(5, 0), (5, 2), (6, 0), (6, 2)]
       else if t.val = 1 then [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
       else [(5, 0), (5, 2), (6, 2), (6, 4)])
    let pat : List (Fin 7 × Fin 7) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] ++
      ([(5, onC i), (5, onC j), (6, onC k0), (6, onC l0)] ++
        (if (i ≠ k0 ∧ i ≠ l0 ∧ j ≠ k0 ∧ j ≠ l0) then [(5, 6)] else []))
    have hM_to_tmpl : ∀ x y : Fin 7, M.Adj x y →
        (ePerm x, ePerm y) ∈ tmpl ∨ (ePerm y, ePerm x) ∈ tmpl := by
      have classify (p : Fin 7) : (∃ m : Fin 5, p = onC m) ∨ p = 5 ∨ p = 6 := by
        by_cases hp : p.val < 5
        · exact Or.inl ⟨⟨p.val, hp⟩, Fin.ext rfl⟩
        · have hv : p.val = 5 ∨ p.val = 6 := by have := p.isLt; omega
          exact Or.inr (hv.imp Fin.ext Fin.ext)
      have support (p q : Fin 7) (h : M.Adj (a p) (a q)) : (p, q) ∈ pat ∨ (q, p) ∈ pat := by
        have cross (hc56 : M.Adj (a 5) (a 6)) : ((5, 6) : Fin 7 × Fin 7) ∈ pat := by
          have noCommon (m : Fin 5) (hm : m = i ∨ m = j) (hn : m = k0 ∨ m = l0) : False :=
            htM (a 5) (a 6) (a (onC m)) hc56 ((h6 m).2 hn) (M.adj_symm ((h5 m).2 hm))
          have hd : i ≠ k0 ∧ i ≠ l0 ∧ j ≠ k0 ∧ j ≠ l0 :=
            ⟨fun e => noCommon i (Or.inl rfl) (Or.inl e),
             fun e => noCommon i (Or.inl rfl) (Or.inr e),
             fun e => noCommon j (Or.inr rfl) (Or.inl e),
             fun e => noCommon j (Or.inr rfl) (Or.inr e)⟩
          dsimp [pat]; rw [if_pos hd]
          simp
        rcases classify p with ⟨m, rfl⟩ | rfl | rfl <;>
          rcases classify q with ⟨n, rfl⟩ | rfl | rfl
        · by_cases hs' : n = m + 1 ∨ m = n + 1
          · rcases hs' with hmn | hnm
            · exact Or.inl (List.mem_append.mpr (Or.inl (hmn.symm ▸ cyc_facts.2.1 m)))
            · exact Or.inr (List.mem_append.mpr (Or.inl (hnm.symm ▸ cyc_facts.2.1 n)))
          · have hne : m ≠ n := fun he => M.loopless.irrefl _ (he ▸ h)
            obtain ⟨z, hmz, hnz⟩ := cyc_facts.2.2 m n hne hs'
            exact (htM _ _ _ h (stepEdge hnz) (M.adj_symm (stepEdge hmz))).elim
        · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
            (by rcases (h5 m).1 (M.adj_symm h) with rfl | rfl <;> simp)))))
        · exact Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
            (by rcases (h6 m).1 (M.adj_symm h) with rfl | rfl <;> simp)))))
        · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
            (by rcases (h5 n).1 h with rfl | rfl <;> simp)))))
        · exact (M.loopless.irrefl _ h).elim
        · exact Or.inl (cross h)
        · exact Or.inl (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
            (by rcases (h6 n).1 h with rfl | rfl <;> simp)))))
        · exact Or.inr (cross (M.adj_symm h))
        · exact (M.loopless.irrefl _ h).elim
      intro x y hxy
      have h' : M.Adj (a (a.symm x)) (a (a.symm y)) := by simpa using hxy
      rcases support (a.symm x) (a.symm y) h' with hp | hp
      · exact of_decide_eq_true (List.all_eq_true.mp hcert _ hp)
      · exact (of_decide_eq_true (List.all_eq_true.mp hcert _ hp)).symm
    -- Pull coloring c onto Fin 7 via g = ePerm ∘ f!
    let g : Fin k ↪ Fin 7 := f.trans ePerm.toEmbedding
    let c7 : Fin 7 → Fin 7 → Bool := fun x y =>
      if hx : ∃ i : Fin k, g i = x then
        if hy : ∃ j : Fin k, g j = y then c (Classical.choose hx) (Classical.choose hy)
        else false
      else false
    have hc7_symm : ∀ x y : Fin 7, c7 x y = c7 y x := by
      intro x y; dsimp only [c7]
      by_cases hx : ∃ i : Fin k, g i = x <;> by_cases hy : ∃ j : Fin k, g j = y
      · rw [dif_pos hx, dif_pos hy, dif_pos hy, dif_pos hx]; exact hc _ _
      · rw [dif_pos hx, dif_neg hy, dif_neg hy]
      · rw [dif_neg hx, dif_pos hy, dif_neg hx]
      · rw [dif_neg hx, dif_neg hy]
    obtain ⟨d7, hd7⟩ := biconical_template_extend t c7 hc7_symm
    refine ⟨fun i => d7 (g i), fun i j hij hbad => ?_⟩
    have hc7_eq : c7 (g i) (g j) = c i j := by
      have hi : ∃ i' : Fin k, g i' = g i := ⟨i, rfl⟩
      have hj : ∃ j' : Fin k, g j' = g j := ⟨j, rfl⟩
      have hi_eq : Classical.choose hi = i := g.injective (Classical.choose_spec hi)
      have hj_eq : Classical.choose hj = j := g.injective (Classical.choose_spec hj)
      dsimp only [c7]
      rw [dif_pos hi, dif_pos hj, hi_eq, hj_eq]
    exact hd7 (g i) (g j) (hM_to_tmpl (f i) (f j) (hmap i j hij))
      ⟨hbad.1.trans hc7_eq.symm, hbad.2.trans hc7_eq.symm⟩

/- ## 2. Subgraph-Minimal `(3, 3)^e`-Folkman Core Extraction (`δ^+(C) ≥ 8`, `double_common`, `|E(C)| ≤ |T(C)|`) -/

private lemma has_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (total : ∑ i ∈ s, z i = 0) (nonzero : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := nonzero
  refine ⟨?_, ?_⟩
  · by_contra! neg
    have sum_neg : ∑ j ∈ s, -z j = 0 := by simp [total]
    have zero := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (neg j hj))).mp sum_neg i hi
    exact hne (neg_eq_zero.mp zero)
  · by_contra! pos
    exact hne ((sum_eq_zero_iff_of_nonneg pos).mp total i hi)

private lemma hypergraph_rank_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (ramsey : ¬ ∃ c : E → Bool, ∀ t : T, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (minimal : ∀ e : E, ∃ c : E → Bool, ∀ t : T, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false) :
    Fintype.card E ≤ Fintype.card T := by
  let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, f i
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have trivial : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall; exact hne (funext hall)
    obtain ⟨c, hc⟩ := minimal e
    let newColor : E → Bool := fun i => if z i = 0 then c i else decide (0 < z i)
    apply ramsey
    refine ⟨newColor, fun t => ?_⟩
    by_cases zero : ∀ i ∈ row t, z i = 0
    · obtain ⟨⟨i, hi, hci⟩, j, hj, hcj⟩ := hc t (fun h => he (zero e h))
      exact ⟨⟨i, hi, by simp [newColor, zero i hi, hci]⟩,
             ⟨j, hj, by simp [newColor, zero j hj, hcj]⟩⟩
    · push Not at zero
      obtain ⟨⟨i, hi, hpos⟩, j, hj, hneg⟩ := has_both_signs (row t) z (congrFun hz t) zero
      exact ⟨⟨i, hi, by simp [newColor, hpos.ne', hpos]⟩,
             ⟨j, hj, by simp [newColor, hneg.ne, hneg.not_gt]⟩⟩
  have inj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (trivial (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

/-- Complete Folkman-Core Extraction Theorem for `K_4`-free graphs with no triangle-free hitting subgraph! -/
private lemma exists_folkman_core {m : ℕ} (G : SimpleGraph (Fin m)) (hK4 : G.CliqueFree 4)
    (hno : ¬ ∃ F : SimpleGraph (Fin m), F.CliqueFree 3 ∧
      ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v) :
    ∃ C : SimpleGraph (Fin m), C ≤ G ∧
      (¬ ∃ c : Sym2 (Fin m) → Bool, ∀ t : Finset (Fin m), C.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) ∧
      (∃ u v : Fin m, C.Adj u v) ∧
      (∀ v : Fin m, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (∀ a b : Fin m, C.Adj a b → ∃ w z : Fin m, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) := by
  let GoodCol : SimpleGraph (Fin m) → (Sym2 (Fin m) → Bool) → Prop := fun H c =>
    ∀ t : Finset (Fin m), H.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  let Arrow : SimpleGraph (Fin m) → Prop := fun H => ¬ ∃ c, GoodCol H c
  -- Step 1: G itself satisfies Arrow G, else GoodCol G builds a triangle-free hitting F!
  have hArrowG : Arrow G := by
    rintro ⟨c, hc⟩
    let F : SimpleGraph (Fin m) :=
      { Adj := fun x y => G.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ w : Fin m, G.Adj x w ∧ G.Adj y w)
        symm := ⟨fun x y h => ⟨G.adj_symm h.1, h.2.imp
          (fun htrue => by rwa [Sym2.eq_swap])
          (fun hbare ⟨w, hyw, hxw⟩ => hbare ⟨w, hxw, hyw⟩)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hF_tf : F.CliqueFree 3 := by
      intro t ht
      obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp ht
      have cxy : c s(x, y) = true := hxy.2.resolve_right (fun hb => hb ⟨z, hxz.1, hyz.1⟩)
      have cxz : c s(x, z) = true := hxz.2.resolve_right (fun hb => hb ⟨y, hxy.1, G.adj_symm hyz.1⟩)
      have cyz : c s(y, z) = true := hyz.2.resolve_right (fun hb => hb ⟨x, G.adj_symm hxy.1, G.adj_symm hxz.1⟩)
      have h3G : G.IsNClique 3 {x, y, z} := is3Clique_triple_iff.mpr ⟨hxy.1, hxz.1, hyz.1⟩
      obtain ⟨_, a, ha, b, hb, hab, hfalse⟩ := hc {x, y, z} h3G
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact hab rfl
      · exact Bool.noConfusion (cxy.symm.trans hfalse)
      · exact Bool.noConfusion (cxz.symm.trans hfalse)
      · rw [Sym2.eq_swap] at hfalse; exact Bool.noConfusion (cxy.symm.trans hfalse)
      · exact hab rfl
      · exact Bool.noConfusion (cyz.symm.trans hfalse)
      · rw [Sym2.eq_swap] at hfalse; exact Bool.noConfusion (cxz.symm.trans hfalse)
      · rw [Sym2.eq_swap] at hfalse; exact Bool.noConfusion (cyz.symm.trans hfalse)
      · exact hab rfl
    apply hno ⟨F, hF_tf, ?_⟩
    intro s hs
    by_cases h3 : 3 ≤ s.card
    · obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq h3
      have htG : G.IsNClique 3 t := ⟨hs.1.1.subset hts, htcard⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, _⟩ := hc t htG
      exact ⟨a, hts ha, b, hts hb, htG.isClique ha hb hab, Or.inl htrue⟩
    · have h2 : s.card = 2 := by have := hs.2; omega
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have gab : G.Adj a b := hs.1.1 (by simp) (by simp) hab
      have hbare : ¬ ∃ w : Fin m, G.Adj a w ∧ G.Adj b w := by
        rintro ⟨w, haw, hbw⟩
        have hcl : G.IsClique (↑(insert w ({a, b} : Finset (Fin m))) : Set (Fin m)) := by
          rw [Finset.coe_insert]
          refine hs.1.1.insert fun x hx _ => ?_
          rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
          · exact G.adj_symm haw
          · exact G.adj_symm hbw
        have hw := hs.1.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
        rcases (show w = a ∨ w = b by simpa using hw) with rfl | rfl
        · exact G.loopless.irrefl w haw
        · exact G.loopless.irrefl w hbw
      exact ⟨a, by simp, b, by simp, gab, Or.inr hbare⟩
  -- Step 2: Subgraph-minimal Arrow core C ≤ G!
  obtain ⟨C, hCG, hmin⟩ := exists_minimal_le_of_wellFoundedLT Arrow G hArrowG
  have hC4 : C.CliqueFree 4 := hK4.anti hCG
  have hdel_edge : ∀ {e : Sym2 (Fin m)}, e ∈ C.edgeSet → ∃ c, GoodCol (C.deleteEdges {e}) c := by
    intro e he
    by_contra hnot
    have hlt : C.deleteEdges {e} < C := lt_of_le_of_ne (C.deleteEdges_le _) fun eqn => by
      have habs : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
      rw [eqn] at habs; exact habs he
    exact hlt.not_ge (hmin.2 hnot hlt.le)
  -- Nonempty edge set
  have hedge : ∃ u v : Fin m, C.Adj u v := by
    by_contra! hnoE
    apply hmin.1
    refine ⟨fun _ => false, fun t ht => ?_⟩
    obtain ⟨a, b, _, hab, -⟩ := is3Clique_iff.mp ht
    exact (hnoE a b hab).elim
  -- Double common neighbor (`double_common`)
  have hdouble : ∀ a b : Fin m, C.Adj a b →
      ∃ w z : Fin m, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
    intro a b hab
    obtain ⟨c, hc⟩ := hdel_edge (show s(a, b) ∈ C.edgeSet from hab)
    by_contra hno2
    let d : Sym2 (Fin m) → Bool := fun e =>
      if e = s(a, b) then
        if hw : ∃ w : Fin m, C.Adj w a ∧ C.Adj w b then !(c s(a, Classical.choose hw)) else false
      else c e
    apply hmin.1 ⟨d, fun t ht => ?_⟩
    by_cases hmem : a ∈ t ∧ b ∈ t
    · have hne_sub : ¬ t ⊆ {a, b} := fun hsub => by
        have hle := Finset.card_le_card hsub
        rw [ht.2, Finset.card_pair (C.ne_of_adj hab)] at hle; omega
      obtain ⟨w, hw, hw'⟩ := Finset.not_subset.mp hne_sub
      have hwa : w ≠ a := fun h => hw' (by simp [h])
      have hwb : w ≠ b := fun h => hw' (by simp [h])
      have hcw : C.Adj w a ∧ C.Adj w b := ⟨ht.1 hw hmem.1 hwa, ht.1 hw hmem.2 hwb⟩
      have hex : ∃ w : Fin m, C.Adj w a ∧ C.Adj w b := ⟨w, hcw⟩
      have heq : Classical.choose hex = w := by
        by_contra hn
        exact hno2 ⟨Classical.choose hex, w, hn,
          (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, hcw.1, hcw.2⟩
      have haw : s(a, w) ≠ s(a, b) := by
        intro hh
        rcases Sym2.eq_iff.mp hh with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwb h2
        · exact (C.ne_of_adj hab) h1
      have h1 : d s(a, w) = c s(a, w) := by simp [d, haw]
      have h2 : d s(a, b) = !(c s(a, w)) := by simp [d, hex, heq]
      cases hcol : c s(a, w)
      · exact ⟨⟨a, hmem.1, b, hmem.2, C.ne_of_adj hab, by simp [h2, hcol]⟩,
               ⟨a, hmem.1, w, hw, hwa.symm, by simp [h1, hcol]⟩⟩
      · exact ⟨⟨a, hmem.1, w, hw, hwa.symm, by simp [h1, hcol]⟩,
               ⟨a, hmem.1, b, hmem.2, C.ne_of_adj hab, by simp [h2, hcol]⟩⟩
    · have hdif : ∀ {x y : Fin m}, x ∈ t → y ∈ t → s(x, y) ≠ s(a, b) := by
        intro x y hx hy hh
        rcases Sym2.eq_iff.mp hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmem ⟨hx, hy⟩
        · exact hmem ⟨hy, hx⟩
      have hs : (C.deleteEdges {s(a, b)}).IsNClique 3 t :=
        ⟨fun x hx y hy hxy => SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, hdif hx hy⟩, ht.2⟩
      obtain ⟨⟨i, hi, j, hj, hij, hij'⟩, ⟨k, hk, l, hl, hkl, hkl'⟩⟩ := hc t hs
      exact ⟨⟨i, hi, j, hj, hij, by simpa [d, hdif hi hj] using hij'⟩,
             ⟨k, hk, l, hl, hkl, by simpa [d, hdif hk hl] using hkl'⟩⟩
  -- Minimum active degree >= 8 via Bikov 7-link extension!
  have hdeg8 : ∀ v : Fin m, 0 < C.degree v → 8 ≤ C.degree v := by
    intro v hvpos
    by_contra! hlt8
    obtain ⟨u0, hvu0⟩ := (C.degree_pos_iff_exists_adj v).mp hvpos
    have hltC : C.deleteIncidenceSet v < C := lt_of_le_of_ne (C.deleteIncidenceSet_le v) fun eqn => by
      have himp : (C.deleteIncidenceSet v).Adj v u0 := by rwa [eqn]
      exact (SimpleGraph.deleteIncidenceSet_adj.mp himp).2.1 rfl
    have hcol_del : ∃ c, GoodCol (C.deleteIncidenceSet v) c := by
      by_contra hnot; exact hltC.not_ge (hmin.2 hnot hltC.le)
    obtain ⟨c, hc⟩ := hcol_del
    let Nv := C.neighborFinset v
    let k := Nv.card
    have hk7 : k ≤ 7 := by change Nv.card ≤ 7; rw [C.card_neighborFinset_eq_degree]; omega
    let eqv : Fin k ≃ Nv := (Finset.equivFin Nv).symm
    let emb : Fin k ↪ Fin m := eqv.toEmbedding.trans (Function.Embedding.subtype _)
    let L : SimpleGraph (Fin k) := C.comap emb
    have hL_tf : L.CliqueFree 3 := by
      intro s hs
      obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
      have h3 : C.IsNClique 3 {emb x, emb y, emb z} := is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩
      apply hC4 (insert v {emb x, emb y, emb z}) (h3.insert ?_)
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact (C.mem_neighborFinset v _).mp (eqv x).property
      · exact (C.mem_neighborFinset v _).mp (eqv y).property
      · exact (C.mem_neighborFinset v _).mp (eqv z).property
    obtain ⟨d, hd⟩ := bikov_seven_link_extension k L hk7 hL_tf
      (fun i j => c s(emb i, emb j)) (fun i j => by rw [Sym2.eq_swap])
    let atV : Fin m → Bool := fun x =>
      if hx : x ∈ Nv then d (eqv.symm ⟨x, hx⟩) else false
    let next : Sym2 (Fin m) → Bool :=
      Sym2.lift ⟨fun x y => if x = v then atV y else if y = v then atV x else c s(x, y), by
        intro x y; by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, Sym2.eq_swap]⟩
    apply hmin.1 ⟨next, fun t ht => ?_⟩
    by_cases hvt : v ∈ t
    · have hcard2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvt, ht.2]
      obtain ⟨x, y, hxy_ne, heq_pair⟩ := Finset.card_eq_two.mp hcard2
      have hx_er : x ∈ t.erase v := by rw [heq_pair]; simp
      have hy_er : y ∈ t.erase v := by rw [heq_pair]; simp
      obtain ⟨hxv, hxt⟩ := Finset.mem_erase.mp hx_er
      obtain ⟨hyv, hyt⟩ := Finset.mem_erase.mp hy_er
      have hvx : C.Adj v x := ht.1 hvt hxt hxv.symm
      have hvy : C.Adj v y := ht.1 hvt hyt hyv.symm
      have hcxy : C.Adj x y := ht.1 hxt hyt hxy_ne
      have hxNv : x ∈ Nv := (C.mem_neighborFinset v x).mpr hvx
      have hyNv : y ∈ Nv := (C.mem_neighborFinset v y).mpr hvy
      let ix : Fin k := eqv.symm ⟨x, hxNv⟩
      let iy : Fin k := eqv.symm ⟨y, hyNv⟩
      have hemb_x : emb ix = x := by simp [emb, ix]
      have hemb_y : emb iy = y := by simp [emb, iy]
      have hLxy : L.Adj ix iy := by change C.Adj (emb ix) (emb iy); rwa [hemb_x, hemb_y]
      have hnotmono := hd ix iy hLxy
      rw [hemb_x, hemb_y] at hnotmono
      have hnx : next s(v, x) = d ix := by simp [next, atV, hxNv, ix]
      have hny : next s(v, y) = d iy := by simp [next, atV, hyNv, iy]
      have hnxy : next s(x, y) = c s(x, y) := by simp [next, hxv, hyv]
      rcases not_and_or.mp hnotmono with h1 | h2
      · cases hcol : c s(x, y)
        · have hdix : d ix = true := by revert h1; rw [hcol]; cases d ix <;> simp
          exact ⟨⟨v, hvt, x, hxt, hxv.symm, hnx.trans hdix⟩,
                 ⟨x, hxt, y, hyt, hxy_ne, hnxy.trans hcol⟩⟩
        · have hdix : d ix = false := by revert h1; rw [hcol]; cases d ix <;> simp
          exact ⟨⟨x, hxt, y, hyt, hxy_ne, hnxy.trans hcol⟩,
                 ⟨v, hvt, x, hxt, hxv.symm, hnx.trans hdix⟩⟩
      · cases hcol : c s(x, y)
        · have hdiy : d iy = true := by revert h2; rw [hcol]; cases d iy <;> simp
          exact ⟨⟨v, hvt, y, hyt, hyv.symm, hny.trans hdiy⟩,
                 ⟨x, hxt, y, hyt, hxy_ne, hnxy.trans hcol⟩⟩
        · have hdiy : d iy = false := by revert h2; rw [hcol]; cases d iy <;> simp
          exact ⟨⟨x, hxt, y, hyt, hxy_ne, hnxy.trans hcol⟩,
                 ⟨v, hvt, y, hyt, hyv.symm, hny.trans hdiy⟩⟩
    · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t :=
        ⟨fun x hx y hy hxy => SimpleGraph.deleteIncidenceSet_adj.mpr
          ⟨ht.1 hx hy hxy, fun eq => hvt (eq ▸ hx), fun eq => hvt (eq ▸ hy)⟩, ht.2⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨p, hp, q, hq, hpq, hfalse⟩⟩ := hc t hsurv
      have hav : a ≠ v := fun eq => hvt (eq ▸ ha)
      have hbv : b ≠ v := fun eq => hvt (eq ▸ hb)
      have hpv : p ≠ v := fun eq => hvt (eq ▸ hp)
      have hqv : q ≠ v := fun eq => hvt (eq ▸ hq)
      exact ⟨⟨a, ha, b, hb, hab, by simpa [next, hav, hbv] using htrue⟩,
             ⟨p, hp, q, hq, hpq, by simpa [next, hpv, hqv] using hfalse⟩⟩
  -- Density |E(C)| <= |T(C)| via Q-linear rank!
  have hdens : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) := by
    let E := C.edgeSet
    let T := C.cliqueSet 3
    let : Fintype E := Fintype.ofFinite E
    let : Fintype T := Fintype.ofFinite T
    let prs : Finset (Fin m) → Finset (Sym2 (Fin m)) := fun s => s.sym2.filter (fun e => ¬ e.IsDiag)
    let row : T → Finset E := fun t => (prs t.val).subtype (· ∈ C.edgeSet)
    have hmk : ∀ {a b : Fin m} {s : Finset (Fin m)}, s(a, b) ∈ prs s ↔ a ∈ s ∧ b ∈ s ∧ a ≠ b := by
      intro a b s; simp [prs, and_assoc]
    have hprs_edges : ∀ {s : Finset (Fin m)}, C.IsClique (s : Set (Fin m)) →
        ∀ {e : Sym2 (Fin m)}, e ∈ prs s → e ∈ C.edgeSet := by
      intro s hs e he
      induction e using Sym2.inductionOn with
      | _ a b => obtain ⟨ha, hb, hab⟩ := hmk.mp he; exact hs ha hb hab
    have hramsey : ¬ ∃ c : E → Bool, ∀ t : T, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      rintro ⟨c, hc⟩
      apply hmin.1
      refine ⟨fun e => if h : e ∈ C.edgeSet then c ⟨e, h⟩ else false, fun t ht => ?_⟩
      obtain ⟨⟨e1, he1, ce1⟩, ⟨e2, he2, ce2⟩⟩ := hc ⟨t, ht⟩
      have h1 : e1.val ∈ prs t := Finset.mem_subtype.mp he1
      have h2 : e2.val ∈ prs t := Finset.mem_subtype.mp he2
      induction e1v : e1.val using Sym2.inductionOn with
      | _ a1 b1 =>
        rw [e1v] at h1
        obtain ⟨ha1, hb1, hab1⟩ := hmk.mp h1
        induction e2v : e2.val using Sym2.inductionOn with
        | _ a2 b2 =>
          rw [e2v] at h2
          obtain ⟨ha2, hb2, hab2⟩ := hmk.mp h2
          exact ⟨⟨a1, ha1, b1, hb1, hab1, by simpa [← e1v, e1.property] using ce1⟩,
                 ⟨a2, ha2, b2, hb2, hab2, by simpa [← e2v, e2.property] using ce2⟩⟩
    have hminimal : ∀ e : E, ∃ c : E → Bool, ∀ t : T, e ∉ row t →
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      intro e
      obtain ⟨c, hc⟩ := hdel_edge e.property
      refine ⟨fun x => c x.val, fun t hmiss => ?_⟩
      have htri : C.IsNClique 3 t.val := t.property
      have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
        refine ⟨fun a ha b hb hab => SimpleGraph.deleteEdges_adj.mpr ⟨htri.1 ha hb hab, ?_⟩, htri.2⟩
        intro eqn
        exact hmiss (Finset.mem_subtype.mpr (show e.val ∈ prs t.val from eqn ▸ hmk.mpr ⟨ha, hb, hab⟩))
      obtain ⟨⟨a1, ha1, b1, hb1, hab1, c1⟩, ⟨a2, ha2, b2, hb2, hab2, c2⟩⟩ := hc t.val hsurv
      have hm1 : s(a1, b1) ∈ prs t.val := hmk.mpr ⟨ha1, hb1, hab1⟩
      have hm2 : s(a2, b2) ∈ prs t.val := hmk.mpr ⟨ha2, hb2, hab2⟩
      exact ⟨⟨⟨s(a1, b1), hprs_edges htri.1 hm1⟩, Finset.mem_subtype.mpr hm1, c1⟩,
             ⟨⟨s(a2, b2), hprs_edges htri.1 hm2⟩, Finset.mem_subtype.mpr hm2, c2⟩⟩
    simpa only [Nat.card_eq_fintype_card] using hypergraph_rank_density row hramsey hminimal
  exact ⟨C, hCG, hmin.1, hedge, hdeg8, hdouble, hdens⟩

/- ## 1. Neighborhood Extension & Safe-Outsider Incidence Engine (Zero `def`s!) -/

private lemma cannot_extend_clique {V : Type*} {G : SimpleGraph V} {C : Finset V}
    (hC : G.IsBigMaximalClique C) (z : V) (hz : ∀ a ∈ C, G.Adj z a) : False := by
  have hins : G.IsClique ((insert z C : Finset V) : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hC.1.1, fun a ha _ => hz a ha⟩
  have hzC : z ∈ C := hC.1.2 hins (Finset.subset_insert z C) (Finset.mem_insert_self z C)
  exact G.irrefl (hz z hzC)

private lemma neighborhood_compl_is_transversal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) : G.IsCliqueTransversal (G.neighborFinset v)ᶜ := by
  intro C hC
  by_contra! hmiss
  exact cannot_extend_clique hC v fun a ha =>
    (G.mem_neighborFinset v a).mp (Finset.notMem_compl.mp (hmiss a ha))

private lemma safe_independent_union_transversal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {U T : Finset V}
    (hU : G.IsCliqueTransversal Uᶜ) (hT : G.IsIndepSet (T : Set V))
    (hsafe : ∀ x ∈ T, G.IsIndepSet {y : V | y ∈ U ∧ G.Adj x y} ∧
      ∀ y ∈ U, G.Adj x y → ∃ z : V, G.Adj z x ∧ G.Adj z y) :
    G.IsCliqueTransversal (U ∪ T)ᶜ := by
  intro C hC
  by_contra! hmiss
  have hsub (a : V) (ha : a ∈ C) : a ∈ U ∨ a ∈ T :=
    Finset.mem_union.mp (Finset.notMem_compl.mp (hmiss a ha))
  obtain ⟨x, hxC, hxoutside⟩ := hU C hC
  have hxT : x ∈ T := (hsub x hxC).resolve_left (Finset.mem_compl.mp hxoutside)
  have hother (a : V) (ha : a ∈ C) (hxa : x ≠ a) : a ∈ U ∧ G.Adj x a := by
    have hxa' := hC.1.1 hxC ha hxa
    exact ⟨(hsub a ha).resolve_right (fun haT => hT hxT haT hxa hxa'), hxa'⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hC.2
  obtain ⟨y, hyC, hxy⟩ : ∃ y ∈ C, x ≠ y := by
    by_cases hxa : x = a
    · exact ⟨b, hb, hxa ▸ hab⟩
    · exact ⟨a, ha, hxa⟩
  obtain ⟨hyU, hxy'⟩ := hother y hyC hxy
  obtain ⟨z, hzx, hzy⟩ := (hsafe x hxT).2 y hyU hxy'
  apply cannot_extend_clique hC z
  intro w hw
  by_cases hxw : x = w
  · exact hxw ▸ hzx
  by_cases hyw : y = w
  · exact hyw ▸ hzy
  exact ((hsafe x hxT).1 ⟨hyU, hxy'⟩ (hother w hw hxw) hyw (hC.1.1 hyC hw hyw)).elim

private lemma common_neighbors_eq_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) {v u : V} (hvu : C.Adj v u) :
    ((C.neighborFinset v).filter (C.Adj u)).card =
      ((C.cliqueFinset 3).filter fun t => v ∈ t ∧ u ∈ t).card := by
  refine Finset.card_bij (fun x _ => {v, u, x}) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ?_, by simp⟩
    exact is3Clique_triple_iff.mpr ⟨hvu, (C.mem_neighborFinset v x).mp hx₁, hx₂⟩
  · intro a ha b _ heq
    obtain ⟨hva, hua⟩ := Finset.mem_filter.mp ha
    have h₁ := ((C.mem_neighborFinset v a).mp hva).ne.symm
    have h₂ := hua.ne.symm
    have hab : a ∈ ({v, u, b} : Finset V) := heq ▸ (by simp)
    simpa [h₁, h₂] using hab
  · intro t ht
    obtain ⟨ht, hvt, hut⟩ := Finset.mem_filter.mp ht
    have htc := mem_cliqueFinset_iff.mp ht
    have hsub : ({v, u} : Finset V) ⊆ t :=
      Finset.insert_subset_iff.mpr ⟨hvt, Finset.singleton_subset_iff.mpr hut⟩
    have hsize : (t \ {v, u}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, htc.2]; simp [hvu.ne]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsize
    have hxt_sd : x ∈ t \ {v, u} := by rw [hx]; simp
    obtain ⟨hxt, hxn⟩ := Finset.mem_sdiff.mp hxt_sd
    have hxv : v ≠ x := by rintro rfl; exact hxn (by simp)
    have hxu : u ≠ x := by rintro rfl; exact hxn (by simp)
    refine ⟨x, Finset.mem_filter.mpr ⟨(C.mem_neighborFinset v x).mpr (htc.1 hvt hxt hxv),
      htc.1 hut hxt hxu⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr
        ⟨hvt, Finset.insert_subset_iff.mpr ⟨hut, Finset.singleton_subset_iff.mpr hxt⟩⟩
    · rw [htc.2]; simp [hvu.ne, hxv, hxu]

private lemma sum_link_count_eq_six_tri {V : Type*} [Fintype V] [DecidableEq V] (C : SimpleGraph V) :
    (∑ v : V, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      6 * (C.cliqueFinset 3).card := by
  have hlink : ∀ v : V,
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter fun t => v ∈ t).card := by
    intro v
    let Ts := (C.cliqueFinset 3).filter fun t => v ∈ t
    calc ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card
        = ∑ u ∈ C.neighborFinset v, (Ts.filter fun t => u ∈ t).card := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [common_neighbors_eq_triangles C ((C.mem_neighborFinset v u).mp hu)]
            simp [Ts, Finset.filter_filter]
      _ = ∑ t ∈ Ts, ((C.neighborFinset v).filter fun u => u ∈ t).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _t ∈ Ts, 2 := by
            refine Finset.sum_congr rfl fun t ht => ?_
            obtain ⟨ht3, hvt⟩ := Finset.mem_filter.mp ht
            have htc := mem_cliqueFinset_iff.mp ht3
            have eqf : (C.neighborFinset v).filter (fun u => u ∈ t) = t.erase v := by
              ext x; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_erase]
              exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨htc.1 hvt h.2 h.1.symm, h.2⟩⟩
            rw [eqf, Finset.card_erase_of_mem hvt, htc.2]
      _ = 2 * Ts.card := by simp [Ts, Nat.mul_comm]
  simp_rw [hlink]
  have htr : (∑ v : V, ((C.cliqueFinset 3).filter fun t => v ∈ t).card) =
      ∑ t ∈ C.cliqueFinset 3, (Finset.univ.filter fun v : V => v ∈ t).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [← Finset.mul_sum, htr]
  have hc : (∑ t ∈ C.cliqueFinset 3, (Finset.univ.filter fun v : V => v ∈ t).card) =
      ∑ _t ∈ C.cliqueFinset 3, 3 := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have eqf : Finset.univ.filter (fun v : V => v ∈ t) = t := by ext; simp
    rw [eqf, (mem_cliqueFinset_iff.mp ht).2]
  rw [hc]; simp [Nat.mul_comm]; omega

private lemma sum_neighbor_degrees_sq {V : Type*} [Fintype V] (C : SimpleGraph V) :
    (∑ v : V, ∑ u ∈ C.neighborFinset v, C.degree u) = ∑ v : V, C.degree v * C.degree v := by
  have hN (v : V) : C.neighborFinset v = Finset.univ.filter (C.Adj v) := by ext; simp
  calc (∑ v : V, ∑ u ∈ C.neighborFinset v, C.degree u)
      = ∑ u : V, ∑ v : V, if C.Adj v u then C.degree u else 0 := by
          simp_rw [hN, Finset.sum_filter]; exact Finset.sum_comm
    _ = ∑ u : V, C.degree u * C.degree u := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have h1 : (∑ v : V, if C.Adj v u then C.degree u else 0) =
              ∑ v : V, if C.Adj u v then C.degree u else 0 :=
            Finset.sum_congr rfl fun v _ => by rw [C.adj_comm v u]
          rw [h1, ← Finset.sum_filter, ← hN u]; simp

/-- Weighted Core Safe-Outsider Theorem (`safe_outsider_bound_on_core`, zero `def`s!). -/
private lemma safe_outsider_bound_on_core {V : Type*} [Fintype V] [DecidableEq V]
    (C G : SimpleGraph V) (D : ℕ)
    (hmax : ∀ u : V, 0 < C.degree u → G.degree u ≤ D) (hCG : C ≤ G)
    (hedge : ∃ x y : V, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (htri : ∀ {a b : V}, C.Adj a b → ∃ z : V, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (A : Finset V), 0 < C.degree v ∧ A ⊆ (insert v (C.neighborFinset v))ᶜ ∧
      (∀ x ∈ A, G.IsIndepSet {a : V | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z : V, G.Adj z x ∧ G.Adj z a) ∧
      2 * Fintype.card V + C.degree v * C.degree v + 2 * C.degree v +
        (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) ≤
        2 * A.card + 2 * (D * C.degree v) + 2 := by
  have hcount : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    rw [← C.coe_edgeFinset, ← C.coe_cliqueFinset 3] at hdensity
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hdensity
  have hex_v : ∃ v : V, 0 < C.degree v ∧ 3 * C.degree v + C.degree v * C.degree v ≤
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        ∑ u ∈ C.neighborFinset v, C.degree u := by
    by_contra! hn
    have weak (v : V) :
        (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
          (∑ u ∈ C.neighborFinset v, C.degree u) ≤ 3 * C.degree v + C.degree v * C.degree v := by
      by_cases hv : 0 < C.degree v
      · exact (hn v hv).le
      · have he : C.neighborFinset v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hv)
        simp [he]
    obtain ⟨x, y, hxy⟩ := hedge
    have hx : 0 < C.degree x := Finset.card_pos.mpr ⟨y, (C.mem_neighborFinset x y).mpr hxy⟩
    have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => weak v)
      ⟨x, Finset.mem_univ x, hn x hx⟩
    simp only [Finset.sum_add_distrib, sum_link_count_eq_six_tri, sum_neighbor_degrees_sq,
      ← Finset.mul_sum, C.sum_degrees_eq_twice_card_edges] at hlt
    omega
  obtain ⟨v, hv, hvdense⟩ := hex_v
  let S := C.neighborFinset v
  let X := (insert v S)ᶜ
  let lone : V → V → Prop := fun x y => G.Adj x y ∧ ¬ ∃ z : V, G.Adj z x ∧ G.Adj z y
  let safe : V → Prop := fun x => G.IsIndepSet {a : V | a ∈ S ∧ G.Adj x a} ∧
    ∀ a ∈ S, G.Adj x a → ∃ z : V, G.Adj z x ∧ G.Adj z a
  let B := X.filter fun x => ¬ safe x
  let A := X \ B
  have hvS : v ∉ S := C.notMem_neighborFinset_self v
  have hvX : v ∉ X := by simp [X]
  have hSX : Disjoint S X := Finset.disjoint_left.mpr fun u hu hx =>
    (Finset.mem_compl.mp hx) (Finset.mem_insert_of_mem hu)
  have hBX : B ⊆ X := Finset.filter_subset _ _
  have hbad_wt : ∀ x ∈ B, 2 ≤ (S.filter (G.Adj x)).card + (S.filter (lone x)).card := by
    intro x hxB
    have hns : ¬ safe x := (Finset.mem_filter.mp hxB).2
    by_cases hl : ∃ a ∈ S, lone x a
    · obtain ⟨a, ha, hla⟩ := hl
      have h1 : 0 < (S.filter (G.Adj x)).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hla.1⟩⟩
      have h2 : 0 < (S.filter (lone x)).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hla⟩⟩
      omega
    · by_contra! hlt
      apply hns
      refine ⟨fun a ha b hb hab _ => ?_, fun a ha hadj => ?_⟩
      · have hc : (S.filter (G.Adj x)).card ≤ 1 := by omega
        exact hab (Finset.card_le_one_iff.mp hc (Finset.mem_filter.mpr ha) (Finset.mem_filter.mpr hb))
      · by_contra hnone; exact hl ⟨a, ha, hadj, hnone⟩
  have hbad_sum : 2 * B.card ≤ (∑ u ∈ S, (B.filter (G.Adj u)).card) +
      ∑ u ∈ S, (X.filter (lone u)).card := by
    have hlone_symm : ∀ x y : V, lone x y ↔ lone y x := fun x y =>
      ⟨fun ⟨h, hn⟩ => ⟨G.adj_symm h, fun ⟨z, h1, h2⟩ => hn ⟨z, h2, h1⟩⟩,
       fun ⟨h, hn⟩ => ⟨G.adj_symm h, fun ⟨z, h1, h2⟩ => hn ⟨z, h2, h1⟩⟩⟩
    calc 2 * B.card = ∑ _x ∈ B, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ B, ((S.filter (G.Adj x)).card + (S.filter (lone x)).card) := Finset.sum_le_sum hbad_wt
      _ = (∑ x ∈ B, (S.filter (G.Adj x)).card) + ∑ x ∈ B, (S.filter (lone x)).card :=
          Finset.sum_add_distrib
      _ ≤ (∑ x ∈ B, (S.filter (G.Adj x)).card) + ∑ x ∈ X, (S.filter (lone x)).card :=
          Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)) _
      _ = (∑ u ∈ S, (B.filter (G.Adj u)).card) + ∑ u ∈ S, (X.filter (lone u)).card := by
          congr 1
          · simp only [Finset.card_filter]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by simp [G.adj_comm x u]
          · simp only [Finset.card_filter]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by simp [hlone_symm x u]
  have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, (A.filter (G.Adj u)).card) =
      ∑ u ∈ S, (X.filter (G.Adj u)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hdis : Disjoint (B.filter (G.Adj u)) (A.filter (G.Adj u)) :=
      Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heq : B ∪ A = X := Finset.union_sdiff_of_subset hBX
    rw [← Finset.card_union_of_disjoint hdis, ← Finset.filter_union, heq]
  have hcap : ∀ u ∈ S,
      (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
      (X.filter (lone u)).card + C.degree u ≤ G.degree u := by
    intro u hu
    have huv : G.Adj u v := hCG ((C.mem_neighborFinset v u).mp hu).symm
    let Au := X.filter (G.Adj u)
    let Bu := S.filter (C.Adj u)
    have dAB : Disjoint Au Bu := hSX.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hvAB : v ∉ Au ∪ Bu := fun h =>
      (Finset.mem_union.mp h).elim (fun ha => hvX (Finset.mem_filter.mp ha).1)
        (fun hb => hvS (Finset.mem_filter.mp hb).1)
    have hsub1 : insert v (Au ∪ Bu) ⊆ G.neighborFinset u := by
      intro a ha; apply (G.mem_neighborFinset u a).mpr
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact huv
      · exact (Finset.mem_union.mp ha).elim (fun h1 => (Finset.mem_filter.mp h1).2)
          (fun h2 => hCG (Finset.mem_filter.mp h2).2)
    have hc1 := Finset.card_le_card hsub1
    rw [Finset.card_insert_of_notMem hvAB, Finset.card_union_of_disjoint dAB,
      G.card_neighborFinset_eq_degree] at hc1
    let Lu := X.filter (lone u)
    have dLC : Disjoint Lu (C.neighborFinset u) := Finset.disjoint_left.mpr fun a ha hca => by
      obtain ⟨z, hzu, hza⟩ := htri ((C.mem_neighborFinset u a).mp hca)
      exact (Finset.mem_filter.mp ha).2.2 ⟨z, hCG hzu, hCG hza⟩
    have hsub2 : Lu ∪ C.neighborFinset u ⊆ G.neighborFinset u := by
      intro a ha; apply (G.mem_neighborFinset u a).mpr
      exact (Finset.mem_union.mp ha).elim (fun h1 => (Finset.mem_filter.mp h1).2.1)
        (fun h2 => hCG ((C.mem_neighborFinset u a).mp h2))
    have hc2 := Finset.card_le_card hsub2
    rw [Finset.card_union_of_disjoint dLC, C.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree] at hc2
    exact ⟨hc1, hc2⟩
  have hdeg_u (u : V) (hu : u ∈ S) : G.degree u ≤ D :=
    hmax u ((C.degree_pos_iff_exists_adj u).mpr ⟨v, ((C.mem_neighborFinset v u).mp hu).symm⟩)
  have hcross : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card ≤ D * S.card := by
    have hs := Finset.sum_le_sum (s := S) (fun u hu => (hcap u hu).1.trans (hdeg_u u hu))
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using hs
  have hlone_sum : (∑ u ∈ S, (X.filter (lone u)).card) +
      (∑ u ∈ S, C.degree u) ≤ D * S.card := by
    have hs := Finset.sum_le_sum (s := S) (fun u hu => (hcap u hu).2.trans (hdeg_u u hu))
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using hs
  refine ⟨v, A, hv, Finset.sdiff_subset, fun x hx => ?_, ?_⟩
  · obtain ⟨hxX, hxB⟩ := Finset.mem_sdiff.mp hx
    by_contra h; exact hxB (Finset.mem_filter.mpr ⟨hxX, h⟩)
  · have hAB_eq : A.card + B.card = X.card := Finset.card_sdiff_add_card_eq_card hBX
    have hX : X.card + (S.card + 1) = Fintype.card V := by
      change (insert v S)ᶜ.card + (S.card + 1) = _
      rw [← Finset.card_insert_of_notMem hvS, Finset.card_compl_add_card]
    have hSc : S.card = C.degree v := C.card_neighborFinset_eq_degree v
    change 2 * Fintype.card V + C.degree v * C.degree v + 2 * C.degree v +
      (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 2 * A.card + 2 * (D * C.degree v) + 2
    change 3 * C.degree v + C.degree v * C.degree v ≤
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + ∑ u ∈ S, C.degree u at hvdense
    rw [← hSc] at hvdense ⊢
    omega

/- ## 2. Complete Proof of All `K_4`-Free Thresholds `H m ≤ 11` (`m ≤ 52`) -/

private lemma ramsey_six_three_three (G : SimpleGraph (Fin 6)) :
    ¬ (G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 3) := by
  rintro ⟨hG, hGc⟩
  have low_deg (F : SimpleGraph (Fin 6)) (h : F.CliqueFree 3) (hc : Fᶜ.CliqueFree 3) :
      F.degree 0 < 3 := by
    by_contra! hdeg
    apply hc.mono hdeg (F.neighborFinset 0)
    refine ⟨?_, rfl⟩
    rw [F.coe_neighborFinset, F.isClique_compl]
    exact F.isIndepSet_neighborSet_of_triangleFree h 0
  have hd := low_deg G hG hGc
  have hdc := low_deg Gᶜ hGc (by simpa using hG)
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

private lemma ramsey_nine_three_four (G : SimpleGraph (Fin 9)) :
    ¬ (G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 4) := by
  rintro ⟨hG, hGc⟩
  have hdeg (v : Fin 9) : G.degree v = 3 := by
    have upper : G.degree v < 4 := by
      by_contra! h
      apply hGc.mono h (G.neighborFinset v)
      refine ⟨?_, rfl⟩
      rw [G.coe_neighborFinset, G.isClique_compl]
      exact G.isIndepSet_neighborSet_of_triangleFree hG v
    have comp_upper : Gᶜ.degree v < 6 := by
      by_contra! h
      obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
        (α := Fin 6) (s := Gᶜ.neighborFinset v) (by simpa using h)
      have hv (i : Fin 6) : Gᶜ.Adj v (f i) :=
        (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
      let F := G.comap f
      let e : F ↪g G := SimpleGraph.Embedding.comap f G
      let ec : Fᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
      apply ramsey_six_three_three F
      refine ⟨CliqueFree.comap e.isContained hG, fun t ht => ?_⟩
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
      have htri : Gᶜ.IsNClique 3 {f a, f b, f c} := is3Clique_triple_iff.mpr
        ⟨ec.map_adj_iff.mpr hab, ec.map_adj_iff.mpr hac, ec.map_adj_iff.mpr hbc⟩
      apply hGc _ (htri.insert (a := v) fun w hw => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hv a
      · exact hv b
      · exact hv c
    rw [G.degree_compl, Fintype.card_fin] at comp_upper
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdeg] at hsum
  omega

private lemma ramsey_in_subset {m k r s : ℕ} (G : SimpleGraph (Fin m)) (W : Finset (Fin m))
    (hr : ∀ F : SimpleGraph (Fin k), ¬ (F.CliqueFree r ∧ (Fᶜ).CliqueFree s))
    (hW : k ≤ W.card) :
    (∃ Q ⊆ W, G.IsNClique r Q) ∨ ∃ T ⊆ W, Gᶜ.IsNClique s T := by
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k) (s := W) (by simpa using hW)
  let F := G.comap f
  let e : F ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Fᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have hsubset (T : Finset (Fin k)) : T.map f ⊆ W := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx; exact hf ⟨i, rfl⟩
  by_cases hF : F.CliqueFree r
  · right
    have hn : ¬ Fᶜ.CliqueFree s := fun hc => hr F ⟨hF, hc⟩
    unfold CliqueFree at hn; push Not at hn; obtain ⟨T, hT⟩ := hn
    exact ⟨T.map f, hsubset T, ⟨fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact ec.map_adj_iff.mpr (hT.isClique ha hb (fun h => hxy (congrArg f h))),
      (card_map _).trans hT.card_eq⟩⟩
  · left
    unfold CliqueFree at hF; push Not at hF; obtain ⟨T, hT⟩ := hF
    exact ⟨T.map f, hsubset T, ⟨fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact e.map_adj_iff.mpr (hT.isClique ha hb (fun h => hxy (congrArg f h))),
      (card_map _).trans hT.card_eq⟩⟩

private lemma nonadjacent_pair_in_K4free {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.CliqueFree 4) (A : Finset (Fin m)) (hA : 4 ≤ A.card) :
    ∃ T ⊆ A, T.card = 2 ∧ G.IsIndepSet (T : Set (Fin m)) := by
  have hpair : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! h
    obtain ⟨Q, hQA, hQcard⟩ := exists_subset_card_eq hA
    exact hG Q ⟨fun x hx y hy hxy => h x (hQA hx) y (hQA hy) hxy, hQcard⟩
  obtain ⟨x, hx, y, hy, hxy, hn⟩ := hpair
  refine ⟨{x, y}, insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, card_pair hxy, ?_⟩
  rw [← SimpleGraph.isClique_compl, coe_pair, SimpleGraph.isClique_pair]
  exact fun _ => ⟨hxy, hn⟩

private lemma indep_triple_in_K4free {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.CliqueFree 4) (A : Finset (Fin m)) (hA : 9 ≤ A.card) :
    ∃ T ⊆ A, T.card = 3 ∧ G.IsIndepSet (T : Set (Fin m)) := by
  rcases ramsey_in_subset Gᶜ A ramsey_nine_three_four hA with ⟨T, hTA, hT⟩ | ⟨Q, _, hQ⟩
  · exact ⟨T, hTA, hT.card_eq, (SimpleGraph.isClique_compl G).mp hT.isClique⟩
  · exact (hG Q (by simpa using hQ)).elim

private lemma transv_mono_compl {m : ℕ} (G : SimpleGraph (Fin m)) {S T : Finset (Fin m)}
    (hTS : T ⊆ S) (hS : G.IsCliqueTransversal Sᶜ) : G.IsCliqueTransversal Tᶜ := by
  intro Q hQ
  obtain ⟨x, hxQ, hx⟩ := hS Q hQ
  exact ⟨x, hxQ, mem_compl.mpr fun ht => (mem_compl.mp hx) (hTS ht)⟩

private lemma indep_is_transv_compl {m : ℕ} (G : SimpleGraph (Fin m)) {T : Finset (Fin m)}
    (hT : G.IsIndepSet (T : Set (Fin m))) : G.IsCliqueTransversal Tᶜ := by
  intro Q hQ
  obtain ⟨x, y, hxQ, hyQ, hxy⟩ := one_lt_card_iff.mp hQ.2
  by_contra! h
  exact hT (notMem_compl.mp (h x hxQ)) (notMem_compl.mp (h y hyQ)) hxy (hQ.1.1 hxQ hyQ hxy)

private lemma safe_triple_of_six_subset {m : ℕ} (G : SimpleGraph (Fin m)) (W : Finset (Fin m))
    (hW : 6 ≤ W.card) :
    ∃ T ⊆ W, T.card = 3 ∧ G.IsCliqueTransversal Tᶜ := by
  by_cases large : ∃ v : Fin m, 3 ≤ (W.filter (G.Adj v)).card
  · obtain ⟨v, hv⟩ := large
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hv
    have hsub : T ⊆ G.neighborFinset v := fun x hx =>
      (G.mem_neighborFinset v x).mpr (mem_filter.mp (hT hx)).2
    exact ⟨T, hT.trans (filter_subset _ _), hcard,
      transv_mono_compl G hsub (neighborhood_compl_is_transversal G v)⟩
  rcases ramsey_in_subset G W ramsey_six_three_three hW with ⟨Q, hQW, hQ⟩ | ⟨T, hTW, hT⟩
  swap
  · exact ⟨T, hTW, hT.card_eq, indep_is_transv_compl G ((SimpleGraph.isClique_compl G).mp hT.isClique)⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hQ
  have haW : a ∈ W := hQW (by simp)
  have hbW : b ∈ W := hQW (by simp)
  have hcW : c ∈ W := hQW (by simp)
  have hrest : 0 < (W \ {a, b, c}).card := by
    rw [card_sdiff_of_subset hQW, hQ.card_eq]; omega
  obtain ⟨x, hx⟩ := card_pos.mp hrest
  have hxW := (mem_sdiff.mp hx).1
  have hxabc : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa using (mem_sdiff.mp hx).2
  have no_third {u v w : Fin m} (hv : v ∈ W) (hw : w ∈ W)
      (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) (hxv : x ≠ v) (hxw : x ≠ w) : ¬ G.Adj u x := by
    intro hux
    have hsub : ({v, w, x} : Finset (Fin m)) ⊆ W.filter (G.Adj u) := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨hv, huv⟩, ⟨⟨hw, huw⟩, ⟨hxW, hux⟩⟩⟩
    have hcard : ({v, w, x} : Finset (Fin m)).card = 3 := by simp [hvw, hxv.symm, hxw.symm]
    exact large ⟨u, hcard ▸ card_le_card hsub⟩
  have hax := no_third hbW hcW hab hac hbc.ne hxabc.2.1 hxabc.2.2
  have hbx := no_third haW hcW hab.symm hbc hac.ne hxabc.1 hxabc.2.2
  let P : Finset (Fin m) := {a, b}
  have hP : G.IsCliqueTransversal Pᶜ :=
    transv_mono_compl G (S := G.neighborFinset c)
      (by simpa [P, insert_subset_iff, singleton_subset_iff] using And.intro hac.symm hbc.symm)
      (neighborhood_compl_is_transversal G c)
  have hxind : G.IsIndepSet (({x} : Finset (Fin m)) : Set (Fin m)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]; exact SimpleGraph.isClique_singleton x
  have hsafe : ∀ y ∈ ({x} : Finset (Fin m)), G.IsIndepSet {z : Fin m | z ∈ P ∧ G.Adj y z} ∧
      ∀ z ∈ P, G.Adj y z → ∃ w : Fin m, G.Adj w y ∧ G.Adj w z := by
    intro y hy
    have hyx : y = x := mem_singleton.mp hy; subst y
    have hnone (z : Fin m) (hz : z ∈ P) : ¬ G.Adj x z := by
      rcases (show z = a ∨ z = b by simpa [P] using hz) with rfl | rfl
      · exact fun h => hax h.symm
      · exact fun h => hbx h.symm
    exact ⟨fun z hz _ _ _ _ => hnone z hz.1 hz.2, fun z hz ha => (hnone z hz ha).elim⟩
  have hTW : insert x P ⊆ W := insert_subset_iff.mpr
    ⟨hxW, insert_subset_iff.mpr ⟨haW, singleton_subset_iff.mpr hbW⟩⟩
  refine ⟨insert x P, hTW, by simp [P, hxabc.1, hxabc.2.1, hab.ne], ?_⟩
  have hu : P ∪ ({x} : Finset (Fin m)) = insert x P := by rw [union_comm, singleton_union]
  rw [← hu]
  exact safe_independent_union_transversal G hP hxind hsafe

private lemma compatible_union_transversal {m : ℕ} (G : SimpleGraph (Fin m)) {S T : Finset (Fin m)}
    (hs : G.IsCliqueTransversal Sᶜ) (ht : G.IsCliqueTransversal Tᶜ)
    (hsafe : ∀ x ∈ T, G.IsIndepSet {y : Fin m | y ∈ S ∧ G.Adj x y} ∧
      ∀ y ∈ S, G.Adj x y → ∃ z : Fin m, G.Adj z x ∧ G.Adj z y)
    (hcompatible : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u) :
    G.IsCliqueTransversal (S ∪ T)ᶜ := by
  intro Q hQ
  by_contra! hmiss
  have hQT (z : Fin m) (hz : z ∈ Q) : z ∈ S ∨ z ∈ T :=
    mem_union.mp (notMem_compl.mp (hmiss z hz))
  obtain ⟨a, haQ, haT⟩ := ht Q hQ
  obtain ⟨x, hxQ, hxS⟩ := hs Q hQ
  have haS := (hQT a haQ).resolve_right (mem_compl.mp haT)
  have hxT := (hQT x hxQ).resolve_left (mem_compl.mp hxS)
  have hax : x ≠ a := fun h => (mem_compl.mp hxS) (h ▸ haS)
  have hxa := hQ.1.1 hxQ haQ hax
  have sub : Q ⊆ S ∪ {x} := by
    intro y hy
    rcases hQT y hy with hyS | hyT
    · exact mem_union_left _ hyS
    by_cases hyx : y = x
    · exact mem_union_right _ (mem_singleton.mpr hyx)
    have hya : y ≠ a := fun h => (mem_compl.mp haT) (h ▸ hyT)
    exact (hcompatible x hxT y hyT (hQ.1.1 hxQ hy (fun h => hyx h.symm)) a haS hxa
      (hQ.1.1 hy haQ hya)).elim
  have hind : G.IsIndepSet (({x} : Finset (Fin m)) : Set (Fin m)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]; exact SimpleGraph.isClique_singleton x
  have hsingle : ∀ y ∈ ({x} : Finset (Fin m)), G.IsIndepSet {z : Fin m | z ∈ S ∧ G.Adj y z} ∧
      ∀ z ∈ S, G.Adj y z → ∃ w : Fin m, G.Adj w y ∧ G.Adj w z := fun y hy => by
    simpa only [mem_singleton.mp hy] using hsafe x hxT
  obtain ⟨y, hyQ, hy⟩ := safe_independent_union_transversal G hs hind hsingle Q hQ
  exact (mem_compl.mp hy) (sub hyQ)

private lemma six_compatible_outsiders_lemma {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.CliqueFree 4)
    (S A : Finset (Fin m)) (hA : A.card ≤ 8)
    (hcross : 12 + (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 2 * A.card) :
    ∃ W ⊆ A, 6 ≤ W.card ∧
      ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
  let Z := A.filter fun x => ∀ u ∈ S, ¬ G.Adj x u
  let P := A \ Z
  have hZA : Z ⊆ A := filter_subset _ _
  have hPA : P ⊆ A := sdiff_subset
  have hsum : P.card + Z.card = A.card := card_sdiff_add_card_eq_card hZA
  have hPcross : P.card ≤ ∑ u ∈ S, (A.filter (G.Adj u)).card := by
    calc P.card = ∑ _x ∈ P, 1 := by simp
      _ ≤ ∑ x ∈ P, (S.filter fun u => G.Adj u x).card := by
          refine sum_le_sum fun x hx => ?_
          have h := (mem_sdiff.mp hx).2
          simp only [Z, mem_filter, (mem_sdiff.mp hx).1, true_and] at h
          push Not at h
          obtain ⟨u, hu, hxu⟩ := h
          exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu.symm⟩⟩
      _ ≤ ∑ x ∈ A, (S.filter fun u => G.Adj u x).card :=
          sum_le_sum_of_subset_of_nonneg hPA (fun _ _ _ => Nat.zero_le _)
      _ = ∑ u ∈ S, (A.filter (G.Adj u)).card := by simp_rw [card_filter]; exact sum_comm
  obtain ⟨E, hEP, hEi, hsize⟩ : ∃ E ⊆ P, G.IsIndepSet (E : Set (Fin m)) ∧ 6 ≤ Z.card + E.card := by
    by_cases hz : 6 ≤ Z.card
    · exact ⟨∅, empty_subset P, by simp, by simpa using hz⟩
    by_cases hz5 : Z.card = 5
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
      refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp [hz5]⟩
      rw [← SimpleGraph.isClique_compl, coe_singleton]; exact SimpleGraph.isClique_singleton x
    obtain ⟨E, hEP, hEcard, hEi⟩ := nonadjacent_pair_in_K4free G hG P (by omega)
    exact ⟨E, hEP, hEi, by omega⟩
  have hd : Disjoint Z E := Finset.disjoint_left.mpr fun x hx hxE => (mem_sdiff.mp (hEP hxE)).2 hx
  refine ⟨Z ∪ E, union_subset hZA (hEP.trans hPA), by simpa only [card_union_of_disjoint hd] using hsize, ?_⟩
  intro x hx y hy hxy u hu hxu hyu
  have hxZ : x ∉ Z := fun hxZ => (mem_filter.mp hxZ).2 u hu hxu
  have hyZ : y ∉ Z := fun hyZ => (mem_filter.mp hyZ).2 u hu hyu
  exact hEi ((mem_union.mp hx).resolve_left hxZ) ((mem_union.mp hy).resolve_left hyZ) hxy.ne hxy

/-- Unified Threshold `≤ 11` Theorem: Given a Folkman core `C ≤ G` and Ramsey thresholds `H 35 ≤ 8`,
`H 39 ≤ 9`, and `H 46 ≤ 10`, EVERY `K_4`-free graph `G` on `m` vertices with `H m ≤ 11` and
`∀ v, G.degree v < H m` satisfies `G.cliqueTransversalNumber ≤ m - H m`! -/
private lemma threshold_at_most_eleven {m : ℕ}
    (G C : SimpleGraph (Fin m)) (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hk11 : Erdos151.H m ≤ 11)
    (hdeg_lt : ∀ v : Fin m, G.degree v < Erdos151.H m)
    (hedge : ∃ u v : Fin m, C.Adj u v)
    (hcdeg8 : ∀ v : Fin m, 0 < C.degree v → 8 ≤ C.degree v)
    (hctri : ∀ a b : Fin m, C.Adj a b → ∃ z : Fin m, C.Adj z a ∧ C.Adj z b)
    (hcdens : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (hram35 : ∀ x : ℕ, x ≤ 35 → Erdos151.H x ≤ 8)
    (hram39 : ∀ x : ℕ, x ≤ 39 → Erdos151.H x ≤ 9)
    (hram46 : ∀ x : ℕ, x ≤ 46 → Erdos151.H x ≤ 10) :
    G.cliqueTransversalNumber ≤ m - Erdos151.H m := by
  obtain ⟨u0, v0, huv0⟩ := hedge
  have hu0_pos : 0 < C.degree u0 := (C.degree_pos_iff_exists_adj u0).mpr ⟨v0, huv0⟩
  have h8_le_H : 9 ≤ Erdos151.H m := by
    have h8 := hcdeg8 u0 hu0_pos
    have hCG_deg : C.degree u0 ≤ G.degree u0 := C.degree_le_of_le hCG
    have hlt := hdeg_lt u0
    omega
  have hm36 : 36 ≤ m := by
    by_contra! hlt
    have := hram35 m (by omega)
    omega
  have hcases : Erdos151.H m = 9 ∨ Erdos151.H m = 10 ∨ Erdos151.H m = 11 := by omega
  rcases hcases with h9 | h10 | h11
  · -- Case H m = 9 (36 ≤ m, D = 8):
    obtain ⟨v, A, hv, hout, hsafe, hcount⟩ := safe_outsider_bound_on_core C G 8
      (fun u _ => by have := hdeg_lt u; omega) hCG ⟨u0, v0, huv0⟩ hcdens (fun hab => hctri _ _ hab)
    rw [Fintype.card_fin] at hcount
    have hcv8 : C.degree v = 8 := le_antisymm
      ((C.degree_le_of_le (v := v) hCG).trans (by have := hdeg_lt v; omega)) (hcdeg8 v hv)
    rw [hcv8] at hcount
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    let S := C.neighborFinset v
    have hS : G.IsCliqueTransversal Sᶜ :=
      transv_mono_compl G (fun z hz => (G.mem_neighborFinset v z).mpr (hCG ((C.mem_neighborFinset v z).mp hz)))
        (neighborhood_compl_is_transversal G v)
    have hxind : G.IsIndepSet (({x} : Finset (Fin m)) : Set (Fin m)) := by
      rw [← SimpleGraph.isClique_compl, coe_singleton]; exact SimpleGraph.isClique_singleton x
    have hU : G.IsCliqueTransversal (S ∪ {x})ᶜ :=
      safe_independent_union_transversal G hS hxind (fun y hy => by rw [mem_singleton.mp hy]; exact hsafe x hx)
    have hdis : Disjoint S {x} := Finset.disjoint_singleton_right.mpr fun hxS =>
      (Finset.mem_compl.mp (hout hx)) (Finset.mem_insert_of_mem hxS)
    have hle : G.cliqueTransversalNumber ≤ (S ∪ {x})ᶜ.card :=
      csInf_le' (show (S ∪ {x})ᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
        from ⟨_, hU, rfl⟩)
    change G.cliqueTransversalNumber ≤ (S ∪ {x})ᶜ.card at hle
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdis,
      Finset.card_singleton, C.card_neighborFinset_eq_degree, hcv8] at hle
    rw [h9]; omega
  · -- Case H m = 10 (40 ≤ m, D = 9):
    have hm40 : 40 ≤ m := by
      by_contra! hlt
      have := hram39 m (by omega)
      omega
    obtain ⟨v, A, hv, hout, hsafe, hcount⟩ := safe_outsider_bound_on_core C G 9
      (fun u _ => by have := hdeg_lt u; omega) hCG ⟨u0, v0, huv0⟩ hcdens (fun hab => hctri _ _ hab)
    rw [Fintype.card_fin] at hcount
    have hcv_lo := hcdeg8 v hv
    have hcv_hi : C.degree v ≤ 9 := (C.degree_le_of_le (v := v) hCG).trans (by have := hdeg_lt v; omega)
    let S := C.neighborFinset v
    have hS : G.IsCliqueTransversal Sᶜ :=
      transv_mono_compl G (fun z hz => (G.mem_neighborFinset v z).mpr (hCG ((C.mem_neighborFinset v z).mp hz)))
        (neighborhood_compl_is_transversal G v)
    have indep10 (T : Finset (Fin m)) (hTA : T ⊆ A) (hind : G.IsIndepSet (T : Set (Fin m)))
        (hsize : 10 ≤ C.degree v + T.card) : G.cliqueTransversalNumber ≤ m - Erdos151.H m := by
      have hU : G.IsCliqueTransversal (S ∪ T)ᶜ :=
        safe_independent_union_transversal G hS hind (fun x hx => hsafe x (hTA hx))
      have hdis : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT =>
        (Finset.mem_compl.mp (hout (hTA hxT))) (Finset.mem_insert_of_mem hxS)
      have hle : G.cliqueTransversalNumber ≤ (S ∪ T)ᶜ.card :=
        csInf_le' (show (S ∪ T)ᶜ.card ∈ {k | ∃ W, G.IsCliqueTransversal W ∧ W.card = k}
          from ⟨_, hU, rfl⟩)
      change G.cliqueTransversalNumber ≤ (S ∪ T)ᶜ.card at hle
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdis,
        C.card_neighborFinset_eq_degree] at hle
      rw [h10]; omega
    have hd : C.degree v = 8 ∨ C.degree v = 9 := by omega
    rcases hd with hd | hd
    · rw [hd] at hcount
      obtain ⟨T, hTA, hTcard, hTi⟩ := nonadjacent_pair_in_K4free G hG A (by omega)
      exact indep10 T hTA hTi (by omega)
    · rw [hd] at hcount
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      refine indep10 {x} (Finset.singleton_subset_iff.mpr hx) ?_ (by simp [hd])
      rw [← SimpleGraph.isClique_compl, coe_singleton]
      exact SimpleGraph.isClique_singleton x
  · -- Case H m = 11 (47 ≤ m, D = 10):
    have hm47 : 47 ≤ m := by
      by_contra! hlt
      have := hram46 m (by omega)
      omega
    obtain ⟨v, A, hv, hout, hsafe, hcount⟩ := safe_outsider_bound_on_core C G 10
      (fun u _ => by have := hdeg_lt u; omega) hCG ⟨u0, v0, huv0⟩ hcdens (fun hab => hctri _ _ hab)
    rw [Fintype.card_fin] at hcount
    have hcv_lo := hcdeg8 v hv
    have hcv_hi : C.degree v ≤ 10 := (C.degree_le_of_le (v := v) hCG).trans (by have := hdeg_lt v; omega)
    let S := C.neighborFinset v
    have hS : G.IsCliqueTransversal Sᶜ :=
      transv_mono_compl G (fun z hz => (G.mem_neighborFinset v z).mpr (hCG ((C.mem_neighborFinset v z).mp hz)))
        (neighborhood_compl_is_transversal G v)
    have assemble11 (T : Finset (Fin m)) (hTA : T ⊆ A) (ht : G.IsCliqueTransversal Tᶜ)
        (hcompatible : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u)
        (hsize : 11 ≤ C.degree v + T.card) : G.cliqueTransversalNumber ≤ m - Erdos151.H m := by
      have hdis : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT =>
        (Finset.mem_compl.mp (hout (hTA hxT))) (Finset.mem_insert_of_mem hxS)
      have hU : G.IsCliqueTransversal (S ∪ T)ᶜ :=
        compatible_union_transversal G hS ht (fun x hx => hsafe x (hTA hx)) hcompatible
      have hle : G.cliqueTransversalNumber ≤ (S ∪ T)ᶜ.card :=
        csInf_le' (show (S ∪ T)ᶜ.card ∈ {k | ∃ W, G.IsCliqueTransversal W ∧ W.card = k}
          from ⟨_, hU, rfl⟩)
      change G.cliqueTransversalNumber ≤ (S ∪ T)ᶜ.card at hle
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdis,
        C.card_neighborFinset_eq_degree] at hle
      rw [h11]; omega
    have indep11 (T : Finset (Fin m)) (hTA : T ⊆ A) (hind : G.IsIndepSet (T : Set (Fin m)))
        (hsize : 11 ≤ C.degree v + T.card) : G.cliqueTransversalNumber ≤ m - Erdos151.H m :=
      assemble11 T hTA (indep_is_transv_compl G hind)
        (fun x hx y hy hxy => (hind hx hy hxy.ne hxy).elim) hsize
    have hd : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 := by omega
    rcases hd with hd | hd | hd
    · rw [hd] at hcount
      by_cases hA : 9 ≤ A.card
      · obtain ⟨T, hTA, hTcard, hTi⟩ := indep_triple_in_K4free G hG A hA
        exact indep11 T hTA hTi (by omega)
      · obtain ⟨W, hWA, hWcard, hcompatible⟩ := six_compatible_outsiders_lemma G hG S A
          (by omega) (by dsimp only [S]; omega)
        obtain ⟨T, hTW, hTcard, hT⟩ := safe_triple_of_six_subset G W hWcard
        exact assemble11 T (hTW.trans hWA) hT
          (fun x hx y hy => hcompatible x (hTW hx) y (hTW hy)) (by omega)
    · rw [hd] at hcount
      obtain ⟨T, hTA, hTcard, hTi⟩ := nonadjacent_pair_in_K4free G hG A (by omega)
      exact indep11 T hTA hTi (by omega)
    · rw [hd] at hcount
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
      refine indep11 {x} (Finset.singleton_subset_iff.mpr hx) ?_ (by simp [hd])
      rw [← SimpleGraph.isClique_compl, coe_singleton]
      exact SimpleGraph.isClique_singleton x

/- ## 3. Minimal-Counterexample Guarded-Anchor, Link-Independent, & Separator Obstructions -/

private lemma pullback_big_clique {k m : ℕ} (G : SimpleGraph (Fin m)) (e : Fin k ↪ Fin m)
    (t : Finset (Fin m)) (ht : G.IsBigMaximalClique t)
    (hr : ∀ x ∈ t, ∃ i, e i = x) :
    (G.comap e).IsBigMaximalClique (t.preimage e e.injective.injOn) := by
  let u := t.preimage e e.injective.injOn
  have heq : u.map e = t := by
    ext x
    constructor
    · intro hx; obtain ⟨i, hi, rfl⟩ := mem_map.mp hx; exact mem_preimage.mp hi
    · intro hx; obtain ⟨i, rfl⟩ := hr x hx; exact mem_map.mpr ⟨i, mem_preimage.mpr hx, rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i hi j hj hij
    exact ht.1.1 (mem_preimage.mp hi) (mem_preimage.mp hj) (e.injective.ne hij)
  · intro w hw huw j hj
    have hc : G.IsClique (↑(w.map e) : Set (Fin m)) := by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hy
      exact hw hi hl (fun h => hxy (congrArg e h))
    have hsub : t ⊆ w.map e := by rw [← heq]; exact map_subset_map.mpr huw
    exact mem_preimage.mpr (ht.1.2 hc hsub (mem_map.mpr ⟨j, hj, rfl⟩))
  · have h := ht.2; rwa [← heq, card_map] at h

private lemma cliqueFree_comap_emb {k m c : ℕ} (G : SimpleGraph (Fin m)) (e : Fin k ↪ Fin m)
    (hG : G.CliqueFree c) : (G.comap e).CliqueFree c := by
  let embg : G.comap e ↪g G := SimpleGraph.Embedding.comap e G
  exact CliqueFree.comap embg.isContained hG

private lemma free_set_on {m : ℕ} (G : SimpleGraph (Fin m)) (U : Finset (Fin m))
    (hG : G.CliqueFree 4)
    (hbound : ∀ J : SimpleGraph (Fin U.card), J.CliqueFree 4 →
      J.cliqueTransversalNumber ≤ U.card - Erdos151.H U.card) :
    ∃ S : Finset (Fin m), S ⊆ U ∧ Erdos151.H U.card ≤ S.card ∧
      ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S := by
  let eq : Fin U.card ≃ U := (Finset.equivFin U).symm
  let e : Fin U.card ↪ Fin m := eq.toEmbedding.trans (Function.Embedding.subtype _)
  let J := G.comap e
  have hJ := hbound J (cliqueFree_comap_emb G e hG)
  have hne : {k | ∃ T : Finset (Fin U.card), J.IsCliqueTransversal T ∧ T.card = k}.Nonempty :=
    ⟨univ.card, univ, fun t ht => by
      obtain ⟨a, -, ha, -⟩ := one_lt_card_iff.mp ht.2
      exact ⟨a, ha, mem_univ a⟩, rfl⟩
  obtain ⟨T, hT, hTcard⟩ := Nat.sInf_mem hne
  change T.card = J.cliqueTransversalNumber at hTcard
  have hS := OMA.R_Erdos151_erdos_151_R1.H_le U.card
  refine ⟨Tᶜ.map e, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨i, _, rfl⟩ := mem_map.mp hx; exact (eq i).property
  · rw [card_map, card_compl, Fintype.card_fin]; omega
  · intro t ht hsub
    have hr : ∀ x ∈ t, ∃ i, e i = x := fun x hx => by
      obtain ⟨i, _, hi⟩ := mem_map.mp (hsub hx); exact ⟨i, hi⟩
    obtain ⟨i, hi, hiT⟩ := hT _ (pullback_big_clique G e t ht hr)
    obtain ⟨j, hj, he⟩ := mem_map.mp (hsub (mem_preimage.mp hi))
    have hji : j = i := e.injective he
    subst j
    exact (mem_compl.mp hj) hiT

private lemma bound_of_free_set {m : ℕ} (G : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (hS : Erdos151.H m ≤ S.card)
    (hfree : ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) :
    G.cliqueTransversalNumber ≤ m - Erdos151.H m := by
  have hT : G.IsCliqueTransversal Sᶜ := by
    intro t ht
    by_contra! h
    exact hfree t ht fun x hx => by simpa using h x hx
  have h := csInf_le' (show Sᶜ.card ∈ {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}
    from ⟨Sᶜ, hT, rfl⟩)
  change G.cliqueTransversalNumber ≤ Sᶜ.card at h
  rw [card_compl, Fintype.card_fin] at h
  exact h.trans (Nat.sub_le_sub_left hS m)

private lemma degree_lt_H_of_counterexample {m : ℕ} (G : SimpleGraph (Fin m))
    (hbad : m - Erdos151.H m < G.cliqueTransversalNumber) (v : Fin m) :
    G.degree v < Erdos151.H m := by
  by_contra! hge
  refine not_le_of_gt hbad (bound_of_free_set G (G.neighborFinset v)
    (by rwa [G.card_neighborFinset_eq_degree]) fun t ht hsub => ?_)
  exact cannot_extend_clique ht v fun a ha => (G.mem_neighborFinset v a).mp (hsub ha)

private lemma guarded_anchor_obstruction {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.CliqueFree 4)
    (ih : ∀ k < m, ∀ J : SimpleGraph (Fin k), J.CliqueFree 4 →
      J.cliqueTransversalNumber ≤ k - Erdos151.H k)
    (hbad : m - Erdos151.H m < G.cliqueTransversalNumber)
    (A B : Finset (Fin m)) (hAB : A ⊆ B) (hBne : B.Nonempty)
    (hguard : ∀ t, G.IsBigMaximalClique t → (t ∩ A).Nonempty → (t ∩ (B \ A)).Nonempty) :
    A.card + Erdos151.H (m - B.card) < Erdos151.H m := by
  let U := Bᶜ
  have hUcard : U.card = m - B.card := by
    dsimp [U]; rw [Finset.card_compl, Fintype.card_fin]
  have hBpos : 0 < B.card := Finset.card_pos.mpr hBne
  have hBm : B.card ≤ m := by simpa using Finset.card_le_univ B
  have hUlt : U.card < m := by omega
  obtain ⟨S, hSU, hScard, hSfree⟩ := free_set_on G U hG (ih U.card hUlt)
  rw [hUcard] at hScard
  have hdisj : Disjoint A S := Finset.disjoint_left.mpr fun x hxA hxS =>
    (Finset.mem_compl.mp (hSU hxS)) (hAB hxA)
  have hAS_free : ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ A ∪ S := by
    intro t ht hsub
    by_cases hmeet : (t ∩ A).Nonempty
    · obtain ⟨z, hz⟩ := hguard t ht hmeet
      obtain ⟨hzt, hzBA⟩ := Finset.mem_inter.mp hz
      obtain ⟨hzB, hznotA⟩ := Finset.mem_sdiff.mp hzBA
      have hzS : z ∈ S := (Finset.mem_union.mp (hsub hzt)).resolve_left hznotA
      exact (Finset.mem_compl.mp (hSU hzS)) hzB
    · rw [Finset.not_nonempty_iff_eq_empty] at hmeet
      apply hSfree t ht
      intro x hxt
      rcases Finset.mem_union.mp (hsub hxt) with hxA | hxS
      · exact False.elim (Finset.notMem_empty x (hmeet ▸ Finset.mem_inter.mpr ⟨hxt, hxA⟩))
      · exact hxS
  by_contra! hge
  have hUcard2 : Erdos151.H m ≤ (A ∪ S).card := by
    rw [Finset.card_union_of_disjoint hdisj]; omega
  exact not_le_of_gt hbad (bound_of_free_set G (A ∪ S) hUcard2 hAS_free)

private lemma link_indep_local_bound {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.CliqueFree 4)
    (ih : ∀ k < m, ∀ J : SimpleGraph (Fin k), J.CliqueFree 4 →
      J.cliqueTransversalNumber ≤ k - Erdos151.H k)
    (hbad : m - Erdos151.H m < G.cliqueTransversalNumber) (v : Fin m) :
    let P := (G.neighborFinset v).filter (fun u => ∃ w ∈ G.neighborFinset v, G.Adj u w)
    1 + Erdos151.H (m - 1 - (G.degree v - Erdos151.H P.card)) < Erdos151.H m := by
  intro P
  let Nv := G.neighborFinset v
  have hPNv : P ⊆ Nv := Finset.filter_subset _ _
  let eqP : Fin P.card ≃ P := (Finset.equivFin P).symm
  let eP : Fin P.card ↪ Fin m := eqP.toEmbedding.trans (Function.Embedding.subtype _)
  have hP_tf : (G.comap eP).CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := is3Clique_iff.mp hs
    have h3 : G.IsNClique 3 {eP x, eP y, eP z} := is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩
    apply hG (insert v {eP x, eP y, eP z}) (h3.insert ?_)
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (G.mem_neighborFinset v _).mp (hPNv (eqP x).property)
    · exact (G.mem_neighborFinset v _).mp (hPNv (eqP y).property)
    · exact (G.mem_neighborFinset v _).mp (hPNv (eqP z).property)
  obtain ⟨I₀, hI₀⟩ := OMA.R_Erdos151_erdos_151_R1.exists_indep_H P.card (G.comap eP) hP_tf
  let I : Finset (Fin m) := I₀.map eP
  have hIP : I ⊆ P := fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact (eqP i).property
  have hINv : I ⊆ Nv := hIP.trans hPNv
  have hIcard : I.card = Erdos151.H P.card := (Finset.card_map _).trans hI₀.card_eq
  have hIind : G.IsIndepSet (I : Set (Fin m)) := by
    intro x hx y hy hxy hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact hI₀.isIndepSet hi hj (fun h => hxy (congrArg eP h)) hadj
  let K : Finset (Fin m) := Nv \ I
  have hvNv : v ∉ Nv := G.notMem_neighborFinset_self v
  have hvK : v ∉ K := fun h => hvNv (Finset.sdiff_subset h)
  have hKcard : K.card = G.degree v - Erdos151.H P.card := by
    rw [Finset.card_sdiff_of_subset hINv, G.card_neighborFinset_eq_degree, hIcard]
  let B : Finset (Fin m) := insert v K
  have hBcard : B.card = 1 + (G.degree v - Erdos151.H P.card) := by
    rw [Finset.card_insert_of_notMem hvK, hKcard, Nat.add_comm]
  have hBsdiff : B \ {v} = K := by
    ext x; simp only [B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun hk => ⟨Or.inr hk, fun h => hvK (h ▸ hk)⟩⟩
  have hguard : ∀ t, G.IsBigMaximalClique t → (t ∩ {v}).Nonempty → (t ∩ (B \ {v})).Nonempty := by
    rw [hBsdiff]
    intro t ht ⟨z, hz⟩
    obtain ⟨hzt, hzv⟩ := Finset.mem_inter.mp hz
    rw [Finset.mem_singleton.mp hzv] at hzt
    by_cases ht2 : t.card = 2
    · have her1 : (t.erase v).card = 1 := by rw [Finset.card_erase_of_mem hzt, ht2]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp her1
      have hxer : x ∈ t.erase v := by rw [hx_eq]; simp
      obtain ⟨hxv, hxt⟩ := Finset.mem_erase.mp hxer
      have hvx : G.Adj v x := ht.1.1 hzt hxt hxv.symm
      have hxNv : x ∈ Nv := (G.mem_neighborFinset v x).mpr hvx
      have hteq : t = {v, x} :=
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hzt, Finset.singleton_subset_iff.mpr hxt⟩)
          (by rw [ht2, Finset.card_pair hxv.symm])).symm
      have hxnotP : x ∉ P := by
        intro hxP
        obtain ⟨_, w, hwNv, hxw⟩ := Finset.mem_filter.mp hxP
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hwNv
        have hcl : G.IsClique (↑(insert w t) : Set (Fin m)) := by
          rw [hteq, Finset.coe_insert]
          refine (hteq ▸ ht.1.1).insert fun y hy _ => ?_
          rcases (show y = v ∨ y = x by simpa using hy) with rfl | rfl
          · exact G.adj_symm hvw
          · exact G.adj_symm hxw
        have hw_mem : w ∈ ({v, x} : Finset (Fin m)) :=
          hteq ▸ ht.1.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
        rcases (show w = v ∨ w = x by simpa using hw_mem) with rfl | rfl
        · exact G.loopless.irrefl w hvw
        · exact G.loopless.irrefl w hxw
      have hxnotI : x ∉ I := fun hxI => hxnotP (hIP hxI)
      exact ⟨x, Finset.mem_inter.mpr ⟨hxt, Finset.mem_sdiff.mpr ⟨hxNv, hxnotI⟩⟩⟩
    · have ht3 : 3 ≤ t.card := by have := ht.2; omega
      have her2 : 1 < (t.erase v).card := by rw [Finset.card_erase_of_mem hzt]; omega
      obtain ⟨x, y, hxer, hyer, hxy⟩ := Finset.one_lt_card_iff.mp her2
      obtain ⟨hxv, hxt⟩ := Finset.mem_erase.mp hxer
      obtain ⟨hyv, hyt⟩ := Finset.mem_erase.mp hyer
      have hxNv : x ∈ Nv := (G.mem_neighborFinset v x).mpr (ht.1.1 hzt hxt hxv.symm)
      have hyNv : y ∈ Nv := (G.mem_neighborFinset v y).mpr (ht.1.1 hzt hyt hyv.symm)
      have hadj_xy : G.Adj x y := ht.1.1 hxt hyt hxy
      by_cases hxI : x ∈ I
      · have hynotI : y ∉ I := fun hyI => hIind hxI hyI hxy hadj_xy
        exact ⟨y, Finset.mem_inter.mpr ⟨hyt, Finset.mem_sdiff.mpr ⟨hyNv, hynotI⟩⟩⟩
      · exact ⟨x, Finset.mem_inter.mpr ⟨hxt, Finset.mem_sdiff.mpr ⟨hxNv, hxI⟩⟩⟩
  have hobs := guarded_anchor_obstruction G hG ih hbad {v} B
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v K))
    ⟨v, Finset.mem_insert_self v K⟩
    hguard
  have hsub_eq : m - B.card = m - 1 - (G.degree v - Erdos151.H P.card) := by omega
  rw [Finset.card_singleton, hsub_eq] at hobs
  exact hobs

private lemma no_ramsey_separator {m : ℕ} (G : SimpleGraph (Fin m))
    (hG : G.CliqueFree 4)
    (hexp : ∀ a b c : ℕ, c ≤ Erdos151.H a → c ≤ Erdos151.H b →
      Erdos151.H (a + b + c) ≤ Erdos151.H a + Erdos151.H b)
    (ih : ∀ k < m, ∀ J : SimpleGraph (Fin k), J.CliqueFree 4 →
      J.cliqueTransversalNumber ≤ k - Erdos151.H k)
    (hbad : m - Erdos151.H m < G.cliqueTransversalNumber)
    (A B : Finset (Fin m)) (hcover : A ∪ B = univ) (ha : A.card < m) (hb : B.card < m)
    (hinter : (A ∩ B).card ≤ min (Erdos151.H (A \ B).card) (Erdos151.H (B \ A).card))
    (hcross : ∀ x ∈ A \ B, ∀ y ∈ B \ A, ¬ G.Adj x y) : False := by
  have hAB : (A \ B).card < m := (card_le_card sdiff_subset).trans_lt ha
  have hBA : (B \ A).card < m := (card_le_card sdiff_subset).trans_lt hb
  obtain ⟨S, hSA, hSc, hS⟩ := free_set_on G (A \ B) hG (ih _ hAB)
  obtain ⟨T, hTB, hTc, hT⟩ := free_set_on G (B \ A) hG (ih _ hBA)
  have hA := card_sdiff_add_card_inter A B
  have hB := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at hB
  have hn := card_union_add_card_inter A B
  rw [hcover, card_univ, Fintype.card_fin] at hn
  have hn' : (A \ B).card + (B \ A).card + (A ∩ B).card = m := by omega
  have hH := hexp (A \ B).card (B \ A).card (A ∩ B).card
    (hinter.trans (min_le_left _ _)) (hinter.trans (min_le_right _ _))
  rw [hn'] at hH
  have hdisj : Disjoint S T := disjoint_left.mpr fun x hxs hxt =>
    (mem_sdiff.mp (hSA hxs)).2 (mem_sdiff.mp (hTB hxt)).1
  apply not_le_of_gt hbad
  refine bound_of_free_set G (S ∪ T) ?_ ?_
  · rw [card_union_of_disjoint hdisj]; omega
  · intro t ht hsub
    by_cases htS : t ⊆ S
    · exact hS t ht htS
    · obtain ⟨y, hyt, hyS⟩ := not_subset.mp htS
      have hyT := (mem_union.mp (hsub hyt)).resolve_left hyS
      apply hT t ht
      intro x hxt
      by_contra hxT
      have hxS := (mem_union.mp (hsub hxt)).resolve_right hxT
      have hxy : x ≠ y := fun heq => hyS (heq ▸ hxS)
      exact hcross x (hSA hxS) y (hTB hyT) (ht.1.1 hxt hyt hxy)

end Proofs

/- ## Master Strong-Induction Assembly (`H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R1.H1`) -/

private lemma all_orders (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 4 →
      G.cliqueTransversalNumber ≤ m - Erdos151.H m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      intro G _
      have h0 : G.cliqueTransversalNumber ≤ 0 := by
        refine csInf_le' (show (∅ : Finset (Fin 0)).card ∈
          {k | ∃ T : Finset (Fin 0), G.IsCliqueTransversal T ∧ T.card = k} from ⟨∅, ?_, rfl⟩)
        intro s hs
        obtain ⟨a, -, -, -⟩ := Finset.one_lt_card_iff.mp hs.2
        exact a.elim0
      omega
    | succ k =>
      intro G hG
      by_contra! hbad
      have hjump : Erdos151.H ((k + 1) - 1) < Erdos151.H (k + 1) := by
        change Erdos151.H k < Erdos151.H (k + 1)
        by_contra! hno_jump
        have hdel := OMA.R_Erdos151_erdos_151_R1.transversal_delete k G
        have hsubK4 : (G.comap (Fin.castSucc : Fin k → Fin (k + 1))).CliqueFree 4 :=
          cliqueFree_comap_emb G Fin.castSuccEmb hG
        have hih := ih k (Nat.lt_succ_self k) (G.comap (Fin.castSucc : Fin k → Fin (k + 1))) hsubK4
        have hHk := OMA.R_Erdos151_erdos_151_R1.H_le k
        omega
      have hno_hit : ¬ ∃ F : SimpleGraph (Fin (k + 1)), F.CliqueFree 3 ∧
          ∀ s, G.IsBigMaximalClique s → ∃ u ∈ s, ∃ v ∈ s, F.Adj u v := by
        rintro ⟨F, hF, hit⟩
        exact not_le_of_gt hbad (OMA.R_Erdos151_erdos_151_R1.bound_of_hitting (k + 1) G F hF hit)
      have hnot5 : ¬ G.Colorable 5 := not_five_colorable_of_no_hitting G hno_hit
      have hdeg_lt : ∀ v : Fin (k + 1), G.degree v < Erdos151.H (k + 1) :=
        degree_lt_H_of_counterexample G hbad
      obtain ⟨C, hCG, hArrowC, hedge, hcdeg8, hcdouble, hcdens⟩ :=
        exists_folkman_core G hG hno_hit
      have h12 : 12 ≤ Erdos151.H (k + 1) := by
        by_contra! hlt12
        have hle11 : Erdos151.H (k + 1) ≤ 11 := by omega
        have hok := threshold_at_most_eleven G C hG hCG hle11 hdeg_lt hedge hcdeg8
          (fun a b hab => by
            obtain ⟨w, _, _, hwa, hwb, _, _⟩ := hcdouble a b hab
            exact ⟨w, hwa, hwb⟩)
          hcdens
          (fun x hx => (H_mono hx).trans H_thirtyFive_le)
          (fun x hx => (H_mono hx).trans H_thirtyNine_le)
          (fun x hx => (H_mono hx).trans H_fortySix_le)
        exact not_le_of_gt hbad hok
      have hm53 : 53 ≤ k + 1 := by
        by_contra! hlt53
        have := (H_mono (by omega : k + 1 ≤ 52)).trans H_fiftyTwo_le
        omega
      have hfour : 4 * Erdos151.H (k + 1) ≤ k + 1 :=
        four_mul_H_le (k + 1) (by omega)
      have hnot_cc4 : ¬ ∃ col : Fin (k + 1) → Fin 4, ∀ K, G.IsBigMaximalClique K →
          ∃ x ∈ K, ∃ y ∈ K, col x ≠ col y := by
        intro hcol4
        exact not_le_of_gt hbad
          (clique_colorable_bound (by decide : 1 ≤ 4) G (by omega) hcol4)
      have hlink : ∀ v : Fin (k + 1),
          1 + Erdos151.H ((k + 1) - 1 - (G.degree v - Erdos151.H
            ((G.neighborFinset v).filter (fun u => ∃ w ∈ G.neighborFinset v, G.Adj u w)).card)) <
            Erdos151.H (k + 1) :=
        link_indep_local_bound G hG ih hbad
      have hguard : ∀ A B : Finset (Fin (k + 1)), A ⊆ B → B.Nonempty →
          (∀ t, G.IsBigMaximalClique t → (t ∩ A).Nonempty → (t ∩ (B \ A)).Nonempty) →
          A.card + Erdos151.H ((k + 1) - B.card) < Erdos151.H (k + 1) :=
        guarded_anchor_obstruction G hG ih hbad
      by_cases h15 : Erdos151.H (k + 1) ≤ 15
      · obtain ⟨S, hScard, hSfree⟩ := h1 (k + 1) G C hm53 h12 h15 hjump hfour hG hnot5
          hnot_cc4 hdeg_lt hlink hguard hCG hArrowC hedge hcdeg8 hcdouble hcdens
        exact not_le_of_gt hbad (bound_of_free_set G S hScard hSfree)
      by_cases h19 : Erdos151.H (k + 1) ≤ 19
      · have h16 : 16 ≤ Erdos151.H (k + 1) := by omega
        have hm64 : 64 ≤ k + 1 := by omega
        obtain ⟨S, hScard, hSfree⟩ := h2 (k + 1) G C hm64 h16 h19 hjump hfour hG hnot5
          hnot_cc4 hdeg_lt hlink hguard hCG hArrowC hedge hcdeg8 hcdouble hcdens
        exact not_le_of_gt hbad (bound_of_free_set G S hScard hSfree)
      · have h20 : 20 ≤ Erdos151.H (k + 1) := by omega
        have hm96 : 96 ≤ k + 1 := by
          by_contra! hlt96
          have := (H_mono (by omega : k + 1 ≤ 95)).trans H_95_le
          omega
        have hfive : 5 * Erdos151.H (k + 1) ≤ (k + 1) + 4 :=
          five_clique_ramsey_bound (k + 1) h20
        have hnot_cc5 : ¬ ∃ col : Fin (k + 1) → Fin 5, ∀ K, G.IsBigMaximalClique K →
            ∃ x ∈ K, ∃ y ∈ K, col x ≠ col y := by
          intro hcol5
          exact not_le_of_gt hbad
            (clique_colorable_bound (by decide : 1 ≤ 5) G hfive hcol5)
        by_cases hdense : ∃ v : Fin (k + 1), Erdos151.H (k + 1) ≤ 2 * C.degree v
        · obtain ⟨S, hScard, hSfree⟩ := h3 (k + 1) G C hm96 h20 hjump hfive hG hnot5
            hnot_cc5 hdeg_lt hlink hguard hCG hdense hArrowC hedge hcdeg8 hcdouble hcdens
          exact not_le_of_gt hbad (bound_of_free_set G S hScard hSfree)
        · push Not at hdense
          obtain ⟨S, hScard, hSfree⟩ := h4 (k + 1) G C hm96 h20 hjump hfive hG hnot5
            hnot_cc5 hdeg_lt hlink hguard hCG hdense hArrowC hedge hcdeg8 hcdouble hcdens
          exact not_le_of_gt hbad (bound_of_free_set G S hScard hSfree)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R1.H1 := by
  intro h1 h2 h3 h4 n G _ hK4 _
  exact all_orders h1 h2 h3 h4 (n + 1) G hK4

end OMA.R_Erdos151_erdos_151_R1_H1_R3
