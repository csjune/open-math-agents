import OMAReductions.R_minc_marcus_block_permanent_inequality_R1

-- Step minc-marcus-block-permanent-inequality.R1.H1: hypothesis H1 of reduction minc-marcus-block-permanent-inequality.R1
-- Credit: @csjune
-- Proof of Lieb's two-block permanent inequality and its strict equality characterization
-- for all block sizes k >= 3 via block-crossing decomposition and spectral Gram factorization.

namespace OMA.P_minc_marcus_block_permanent_inequality_R1_H1

open Matrix Finset
open scoped ComplexOrder
open OMA.S_minc_marcus_block_permanent_inequality
open OMA.R_minc_marcus_block_permanent_inequality_R1

/-- Subsets of `Fin k` of cardinality `r`. -/
private abbrev Subs (k r : ℕ) := {S : Finset (Fin k) // S.card = r}

/-- Four bijections specifying the four block-to-block restrictions of a permutation. -/
private abbrev FiberEquiv {k : ℕ} (I I' J J' : Finset (Fin k)) :=
  ({x // x ∈ Iᶜ} ≃ {x // x ∈ I'ᶜ}) ×
  ({x // x ∈ I} ≃ {y // y ∈ J}) ×
  ({y // y ∈ J'} ≃ {x // x ∈ I'}) ×
  ({y // y ∈ J'ᶜ} ≃ {y // y ∈ Jᶜ})

/-- Four-tuple of subsets of `Fin k` indexing crossing fibers. -/
private abbrev SubsetQuad (k : ℕ) :=
  Finset (Fin k) × Finset (Fin k) × Finset (Fin k) × Finset (Fin k)

/-- Sigma type indexing all crossing fibers of `Equiv.Perm (Fin 2 × Fin k)`. -/
private abbrev PermSigma (k : ℕ) :=
  Σ (q : SubsetQuad k), FiberEquiv q.1 q.2.1 q.2.2.1 q.2.2.2

/-- Permanent of the submatrix of `M` with row set `X` and column set `Y`. -/
private noncomputable def subPer {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ)
    (X Y : Finset (Fin k)) : ℂ :=
  ∑ e : {x // x ∈ X} ≃ {y // y ∈ Y}, ∏ x : {x // x ∈ X}, M x.1 (e x).1

/-- Symmetric-power Gram vector entry for matrix `V`, row subset `X`, and index tuple `f`. -/
private noncomputable def symVec {k s : ℕ} (V : Matrix (Fin k) (Fin k) ℂ)
    (X : Finset (Fin k)) (f : Fin s → Fin k) : ℂ :=
  ∑ e : {x // x ∈ X} ≃ Fin s, ∏ x : {x // x ∈ X}, V x.1 (f (e x))

/-- The `r`-crossing summand in the two-block permanent expansion of `A`. -/
private noncomputable def blockCrossingTerm {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (r : ℕ) : ℂ :=
  ∑ I : Subs k r, ∑ I' : Subs k r, ∑ J : Subs k r, ∑ J' : Subs k r,
    subPer (block A 0 0) I.1ᶜ I'.1ᶜ *
    subPer (block A 0 1) I.1 J.1 *
    subPer (block A 1 0) J'.1 I'.1 *
    subPer (block A 1 1) J'.1ᶜ J.1ᶜ

/-- Complex amplitude `Z_r(f, g)` whose squared norms sum to `(s!)^2 * blockCrossingTerm A r`. -/
private noncomputable def crossAmp {k r : ℕ}
    (VB VD C : Matrix (Fin k) (Fin k) ℂ) (f g : Fin (k - r) → Fin k) : ℂ :=
  ∑ I : Subs k r, ∑ J : Subs k r,
    symVec VB I.1ᶜ f * subPer C I.1 J.1 * star (symVec VD J.1ᶜ g)

/-- Rows in block 0 sent by `σ` into block 1. -/
private def crossI {k : ℕ} (σ : Equiv.Perm (Fin 2 × Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => (σ (0, i)).1 = 1

/-- Columns in block 0 reached by `σ` from block 1. -/
private def crossI' {k : ℕ} (σ : Equiv.Perm (Fin 2 × Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => (σ.symm (0, i)).1 = 1

/-- Columns in block 1 reached by `σ` from block 0. -/
private def crossJ {k : ℕ} (σ : Equiv.Perm (Fin 2 × Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun j => (σ.symm (1, j)).1 = 0

/-- Rows in block 1 sent by `σ` into block 0. -/
private def crossJ' {k : ℕ} (σ : Equiv.Perm (Fin 2 × Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun j => (σ (1, j)).1 = 0

/-- Assemble a permutation of `Fin 2 × Fin k` from four block bijections. -/
private def assemblePerm {k : ℕ} (I I' J J' : Finset (Fin k))
    (e : FiberEquiv I I' J J') : Equiv.Perm (Fin 2 × Fin k) where
  toFun p :=
    match p.1 with
    | 0 =>
        if hx : p.2 ∈ I then (1, (e.2.1 ⟨p.2, hx⟩).1)
        else (0, (e.1 ⟨p.2, Finset.mem_compl.mpr hx⟩).1)
    | 1 =>
        if hy : p.2 ∈ J' then (0, (e.2.2.1 ⟨p.2, hy⟩).1)
        else (1, (e.2.2.2 ⟨p.2, Finset.mem_compl.mpr hy⟩).1)
  invFun p :=
    match p.1 with
    | 0 =>
        if hx : p.2 ∈ I' then (1, (e.2.2.1.symm ⟨p.2, hx⟩).1)
        else (0, (e.1.symm ⟨p.2, Finset.mem_compl.mpr hx⟩).1)
    | 1 =>
        if hy : p.2 ∈ J then (0, (e.2.1.symm ⟨p.2, hy⟩).1)
        else (1, (e.2.2.2.symm ⟨p.2, Finset.mem_compl.mpr hy⟩).1)
  left_inv p := by
    rcases p with ⟨b, x⟩
    fin_cases b
    · by_cases hx : x ∈ I
      · have hmem : (e.2.1 ⟨x, hx⟩).1 ∈ J := (e.2.1 ⟨x, hx⟩).2
        simp [hx, hmem]
      · have hmem : (e.1 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ I' :=
          Finset.mem_compl.mp (e.1 ⟨x, Finset.mem_compl.mpr hx⟩).2
        simp [hx, hmem]
    · by_cases hy : x ∈ J'
      · have hmem : (e.2.2.1 ⟨x, hy⟩).1 ∈ I' := (e.2.2.1 ⟨x, hy⟩).2
        simp [hy, hmem]
      · have hmem : (e.2.2.2 ⟨x, Finset.mem_compl.mpr hy⟩).1 ∉ J :=
          Finset.mem_compl.mp (e.2.2.2 ⟨x, Finset.mem_compl.mpr hy⟩).2
        simp [hy, hmem]
  right_inv p := by
    rcases p with ⟨b, x⟩
    fin_cases b
    · by_cases hx : x ∈ I'
      · have hmem : (e.2.2.1.symm ⟨x, hx⟩).1 ∈ J' := (e.2.2.1.symm ⟨x, hx⟩).2
        simp [hx, hmem]
      · have hmem : (e.1.symm ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ I :=
          Finset.mem_compl.mp (e.1.symm ⟨x, Finset.mem_compl.mpr hx⟩).2
        simp [hx, hmem]
    · by_cases hy : x ∈ J
      · have hmem : (e.2.1.symm ⟨x, hy⟩).1 ∈ I := (e.2.1.symm ⟨x, hy⟩).2
        simp [hy, hmem]
      · have hmem : (e.2.2.2.symm ⟨x, Finset.mem_compl.mpr hy⟩).1 ∉ J' :=
          Finset.mem_compl.mp (e.2.2.2.symm ⟨x, Finset.mem_compl.mpr hy⟩).2
        simp [hy, hmem]

/-- Helper for `Fin 2`: not equal to `1` iff equal to `0`. -/
private lemma fin2_ne_one_iff (b : Fin 2) : b ≠ 1 ↔ b = 0 := by
  fin_cases b <;> decide

/-- Helper for `Fin 2`: not equal to `0` iff equal to `1`. -/
private lemma fin2_ne_zero_iff (b : Fin 2) : b ≠ 0 ↔ b = 1 := by
  fin_cases b <;> decide

/-- Extract the four block bijections from a permutation of `Fin 2 × Fin k`. -/
private def extractFiber {k : ℕ} (σ : Equiv.Perm (Fin 2 × Fin k)) :
    FiberEquiv (crossI σ) (crossI' σ) (crossJ σ) (crossJ' σ) :=
  ( { toFun := fun x =>
        ⟨(σ (0, x.1)).2, by
          have hx0 : (σ (0, x.1)).1 = 0 := by
            have hx : ¬ (σ (0, x.1)).1 = 1 := by simpa [crossI] using x.2
            exact (fin2_ne_one_iff _).mp hx
          have hpair : (0, (σ (0, x.1)).2) = σ (0, x.1) := by
            ext <;> simp [hx0]
          simp [crossI', hpair]⟩
      invFun := fun x =>
        ⟨(σ.symm (0, x.1)).2, by
          have hx0 : (σ.symm (0, x.1)).1 = 0 := by
            have hx : ¬ (σ.symm (0, x.1)).1 = 1 := by simpa [crossI'] using x.2
            exact (fin2_ne_one_iff _).mp hx
          have hpair : (0, (σ.symm (0, x.1)).2) = σ.symm (0, x.1) := by
            ext <;> simp [hx0]
          simp [crossI, hpair]⟩
      left_inv := fun x => by
        have hx0 : (σ (0, x.1)).1 = 0 :=
          (fin2_ne_one_iff _).mp (by simpa [crossI] using x.2)
        have hpair : (0, (σ (0, x.1)).2) = σ (0, x.1) := by ext <;> simp [hx0]
        ext
        simp [hpair]
      right_inv := fun x => by
        have hx0 : (σ.symm (0, x.1)).1 = 0 :=
          (fin2_ne_one_iff _).mp (by simpa [crossI'] using x.2)
        have hpair : (0, (σ.symm (0, x.1)).2) = σ.symm (0, x.1) := by ext <;> simp [hx0]
        ext
        simp [hpair] },
    { toFun := fun x =>
        ⟨(σ (0, x.1)).2, by
          have hx1 : (σ (0, x.1)).1 = 1 := by simpa [crossI] using x.2
          have hpair : (1, (σ (0, x.1)).2) = σ (0, x.1) := by ext <;> simp [hx1]
          simp [crossJ, hpair]⟩
      invFun := fun y =>
        ⟨(σ.symm (1, y.1)).2, by
          have hy0 : (σ.symm (1, y.1)).1 = 0 := by simpa [crossJ] using y.2
          have hpair : (0, (σ.symm (1, y.1)).2) = σ.symm (1, y.1) := by ext <;> simp [hy0]
          simp [crossI, hpair]⟩
      left_inv := fun x => by
        have hx1 : (σ (0, x.1)).1 = 1 := by simpa [crossI] using x.2
        have hpair : (1, (σ (0, x.1)).2) = σ (0, x.1) := by ext <;> simp [hx1]
        ext
        simp [hpair]
      right_inv := fun y => by
        have hy0 : (σ.symm (1, y.1)).1 = 0 := by simpa [crossJ] using y.2
        have hpair : (0, (σ.symm (1, y.1)).2) = σ.symm (1, y.1) := by ext <;> simp [hy0]
        ext
        simp [hpair] },
    { toFun := fun y =>
        ⟨(σ (1, y.1)).2, by
          have hy0 : (σ (1, y.1)).1 = 0 := by simpa [crossJ'] using y.2
          have hpair : (0, (σ (1, y.1)).2) = σ (1, y.1) := by ext <;> simp [hy0]
          simp [crossI', hpair]⟩
      invFun := fun x =>
        ⟨(σ.symm (0, x.1)).2, by
          have hx1 : (σ.symm (0, x.1)).1 = 1 := by simpa [crossI'] using x.2
          have hpair : (1, (σ.symm (0, x.1)).2) = σ.symm (0, x.1) := by ext <;> simp [hx1]
          simp [crossJ', hpair]⟩
      left_inv := fun y => by
        have hy0 : (σ (1, y.1)).1 = 0 := by simpa [crossJ'] using y.2
        have hpair : (0, (σ (1, y.1)).2) = σ (1, y.1) := by ext <;> simp [hy0]
        ext
        simp [hpair]
      right_inv := fun x => by
        have hx1 : (σ.symm (0, x.1)).1 = 1 := by simpa [crossI'] using x.2
        have hpair : (1, (σ.symm (0, x.1)).2) = σ.symm (0, x.1) := by ext <;> simp [hx1]
        ext
        simp [hpair] },
    { toFun := fun y =>
        ⟨(σ (1, y.1)).2, by
          have hy1 : (σ (1, y.1)).1 = 1 := by
            have hy : ¬ (σ (1, y.1)).1 = 0 := by simpa [crossJ'] using y.2
            exact (fin2_ne_zero_iff _).mp hy
          have hpair : (1, (σ (1, y.1)).2) = σ (1, y.1) := by ext <;> simp [hy1]
          simp [crossJ, hpair]⟩
      invFun := fun y =>
        ⟨(σ.symm (1, y.1)).2, by
          have hy1 : (σ.symm (1, y.1)).1 = 1 := by
            have hy : ¬ (σ.symm (1, y.1)).1 = 0 := by simpa [crossJ] using y.2
            exact (fin2_ne_zero_iff _).mp hy
          have hpair : (1, (σ.symm (1, y.1)).2) = σ.symm (1, y.1) := by ext <;> simp [hy1]
          simp [crossJ', hpair]⟩
      left_inv := fun y => by
        have hy1 : (σ (1, y.1)).1 = 1 :=
          (fin2_ne_zero_iff _).mp (by simpa [crossJ'] using y.2)
        have hpair : (1, (σ (1, y.1)).2) = σ (1, y.1) := by ext <;> simp [hy1]
        ext
        simp [hpair]
      right_inv := fun y => by
        have hy1 : (σ.symm (1, y.1)).1 = 1 :=
          (fin2_ne_zero_iff _).mp (by simpa [crossJ] using y.2)
        have hpair : (1, (σ.symm (1, y.1)).2) = σ.symm (1, y.1) := by ext <;> simp [hy1]
        ext
        simp [hpair] } )

private lemma cross_assemblePerm {k : ℕ} (I I' J J' : Finset (Fin k))
    (e : FiberEquiv I I' J J') :
    crossI (assemblePerm I I' J J' e) = I ∧
    crossI' (assemblePerm I I' J J' e) = I' ∧
    crossJ (assemblePerm I I' J J' e) = J ∧
    crossJ' (assemblePerm I I' J J' e) = J' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp only [crossI, mem_filter, mem_univ, true_and, assemblePerm, Equiv.coe_fn_mk]
    split_ifs with hx <;> simp [hx]
  · ext x; simp only [crossI', mem_filter, mem_univ, true_and, assemblePerm, Equiv.coe_fn_symm_mk]
    split_ifs with hx <;> simp [hx]
  · ext y; simp only [crossJ, mem_filter, mem_univ, true_and, assemblePerm, Equiv.coe_fn_symm_mk]
    split_ifs with hy <;> simp [hy]
  · ext y; simp only [crossJ', mem_filter, mem_univ, true_and, assemblePerm, Equiv.coe_fn_mk]
    split_ifs with hy <;> simp [hy]

private lemma assemblePerm_extractFiber {k : ℕ} (σ : Equiv.Perm (Fin 2 × Fin k)) :
    assemblePerm (crossI σ) (crossI' σ) (crossJ σ) (crossJ' σ) (extractFiber σ) = σ := by
  apply Equiv.ext
  rintro ⟨b, x⟩
  fin_cases b
  · dsimp [assemblePerm, extractFiber]
    split_ifs with hx
    · apply Prod.ext
      · exact ((by simpa [crossI] using hx : (σ (0, x)).1 = 1)).symm
      · rfl
    · apply Prod.ext
      · exact ((fin2_ne_one_iff _).mp (by simpa [crossI] using hx)).symm
      · rfl
  · dsimp [assemblePerm, extractFiber]
    split_ifs with hy
    · apply Prod.ext
      · exact ((by simpa [crossJ'] using hy : (σ (1, x)).1 = 0)).symm
      · rfl
    · apply Prod.ext
      · exact ((fin2_ne_zero_iff _).mp (by simpa [crossJ'] using hy)).symm
      · rfl

/-- Bijection decomposing `Equiv.Perm (Fin 2 × Fin k)` into crossing fibers. -/
private def permSigmaEquiv (k : ℕ) : Equiv.Perm (Fin 2 × Fin k) ≃ PermSigma k where
  toFun σ := ⟨(crossI σ, crossI' σ, crossJ σ, crossJ' σ), extractFiber σ⟩
  invFun t := assemblePerm t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2 t.2
  left_inv σ := assemblePerm_extractFiber σ
  right_inv := by
    rintro ⟨⟨I, I', J, J'⟩, e⟩
    obtain ⟨h1, h2, h3, h4⟩ := cross_assemblePerm I I' J J' e
    have hq : (crossI (assemblePerm I I' J J' e), crossI' (assemblePerm I I' J J' e),
        crossJ (assemblePerm I I' J J' e), crossJ' (assemblePerm I I' J J' e)) =
        (I, I', J, J') := by
      simp [h1, h2, h3, h4]
    refine Sigma.ext hq ?_
    have hcast : ∀ (I0 I0' J0 J0' : Finset (Fin k))
        (hI : I0 = I) (hI' : I0' = I') (hJ : J0 = J) (hJ' : J0' = J')
        (e0 : FiberEquiv I0 I0' J0 J0'),
        (∀ x (hx : x ∈ I0ᶜ), (e0.1 ⟨x, hx⟩).1 = (e.1 ⟨x, by simpa [hI] using hx⟩).1) →
        (∀ x (hx : x ∈ I0), (e0.2.1 ⟨x, hx⟩).1 = (e.2.1 ⟨x, by simpa [hI] using hx⟩).1) →
        (∀ y (hy : y ∈ J0'), (e0.2.2.1 ⟨y, hy⟩).1 = (e.2.2.1 ⟨y, by simpa [hJ'] using hy⟩).1) →
        (∀ y (hy : y ∈ J0'ᶜ), (e0.2.2.2 ⟨y, hy⟩).1 = (e.2.2.2 ⟨y, by simpa [hJ'] using hy⟩).1) →
        HEq e0 e := by
      intro I0 I0' J0 J0' hI hI' hJ hJ' e0 hE1 hE2 hE3 hE4
      subst hI; subst hI'; subst hJ; subst hJ'
      refine heq_of_eq ?_
      rcases e0 with ⟨a1, a2, a3, a4⟩
      rcases e with ⟨b1, b2, b3, b4⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · apply Equiv.ext; rintro ⟨x, hx⟩; exact Subtype.ext (hE1 x hx)
      · apply Equiv.ext; rintro ⟨x, hx⟩; exact Subtype.ext (hE2 x hx)
      · apply Equiv.ext; rintro ⟨y, hy⟩; exact Subtype.ext (hE3 y hy)
      · apply Equiv.ext; rintro ⟨y, hy⟩; exact Subtype.ext (hE4 y hy)
    refine hcast _ _ _ _ h1 h2 h3 h4 (extractFiber (assemblePerm I I' J J' e)) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' : x ∉ I := Finset.mem_compl.mp (by simpa [h1] using hx)
      change (if h : x ∈ I then (1, (e.2.1 ⟨x, h⟩).1) else (0, (e.1 ⟨x, Finset.mem_compl.mpr h⟩).1)).2 = _
      simp [hx']
    · intro x hx
      have hx' : x ∈ I := by simpa [h1] using hx
      change (if h : x ∈ I then (1, (e.2.1 ⟨x, h⟩).1) else (0, (e.1 ⟨x, Finset.mem_compl.mpr h⟩).1)).2 = _
      simp [hx']
    · intro y hy
      have hy' : y ∈ J' := by simpa [h4] using hy
      change (if h : y ∈ J' then (0, (e.2.2.1 ⟨y, h⟩).1) else (1, (e.2.2.2 ⟨y, Finset.mem_compl.mpr h⟩).1)).2 = _
      simp [hy']
    · intro y hy
      have hy' : y ∉ J' := Finset.mem_compl.mp (by simpa [h4] using hy)
      change (if h : y ∈ J' then (0, (e.2.2.1 ⟨y, h⟩).1) else (1, (e.2.2.2 ⟨y, Finset.mem_compl.mpr h⟩).1)).2 = _
      simp [hy']

private lemma permanent_eq_sum_prod_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    M.permanent = ∑ σ : Equiv.Perm n, ∏ i, M i (σ i) := by
  rw [← Matrix.permanent_transpose]
  rfl

private lemma prod_assemblePerm {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (I I' J J' : Finset (Fin k)) (e : FiberEquiv I I' J J') :
    (∏ p : Fin 2 × Fin k, A p (assemblePerm I I' J J' e p)) =
      (∏ x : {x // x ∈ Iᶜ}, block A 0 0 x.1 (e.1 x).1) *
      (∏ x : {x // x ∈ I}, block A 0 1 x.1 (e.2.1 x).1) *
      (∏ y : {y // y ∈ J'}, block A 1 0 y.1 (e.2.2.1 y).1) *
      (∏ y : {y // y ∈ J'ᶜ}, block A 1 1 y.1 (e.2.2.2 y).1) := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_two]
  have h0 :
      (∏ x : Fin k, A (0, x) (assemblePerm I I' J J' e (0, x))) =
        (∏ x : {x // x ∈ Iᶜ}, block A 0 0 x.1 (e.1 x).1) *
        (∏ x : {x // x ∈ I}, block A 0 1 x.1 (e.2.1 x).1) := by
    rw [← Finset.prod_compl_mul_prod I
      (f := fun x : Fin k => A (0, x) (assemblePerm I I' J J' e (0, x)))]
    congr 1
    · rw [← Finset.prod_coe_sort Iᶜ]
      refine Finset.prod_congr rfl fun x _ => ?_
      have hx : x.1 ∉ I := Finset.mem_compl.mp x.2
      simp [assemblePerm, hx, block]
    · rw [← Finset.prod_coe_sort I]
      refine Finset.prod_congr rfl fun x _ => ?_
      simp [assemblePerm, x.2, block]
  have h1 :
      (∏ y : Fin k, A (1, y) (assemblePerm I I' J J' e (1, y))) =
        (∏ y : {y // y ∈ J'}, block A 1 0 y.1 (e.2.2.1 y).1) *
        (∏ y : {y // y ∈ J'ᶜ}, block A 1 1 y.1 (e.2.2.2 y).1) := by
    rw [← Finset.prod_mul_prod_compl J'
      (f := fun y : Fin k => A (1, y) (assemblePerm I I' J J' e (1, y)))]
    congr 1
    · rw [← Finset.prod_coe_sort J']
      refine Finset.prod_congr rfl fun y _ => ?_
      simp [assemblePerm, y.2, block]
    · rw [← Finset.prod_coe_sort J'ᶜ]
      refine Finset.prod_congr rfl fun y _ => ?_
      have hy : y.1 ∉ J' := Finset.mem_compl.mp y.2
      simp [assemblePerm, hy, block]
  rw [h0, h1]
  ring

private lemma subPer_eq_zero_of_card_ne {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ)
    (X Y : Finset (Fin k)) (h : X.card ≠ Y.card) :
    subPer M X Y = 0 := by
  unfold subPer
  have : IsEmpty ({x // x ∈ X} ≃ {y // y ∈ Y}) := ⟨fun e => h (by
    simpa [Fintype.card_coe] using Fintype.card_congr e)⟩
  simp

private lemma permanent_eq_sum_crossing {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    A.permanent = ∑ r : Fin (k + 1), blockCrossingTerm A r.1 := by
  rw [permanent_eq_sum_prod_apply]
  have h1 : (∑ σ : Equiv.Perm (Fin 2 × Fin k), ∏ i, A i (σ i)) =
      ∑ q : SubsetQuad k,
        subPer (block A 0 0) q.1ᶜ q.2.1ᶜ *
        subPer (block A 0 1) q.1 q.2.2.1 *
        subPer (block A 1 0) q.2.2.2 q.2.1 *
        subPer (block A 1 1) q.2.2.2ᶜ q.2.2.1ᶜ := by
    rw [Fintype.sum_equiv (permSigmaEquiv k) _
      (fun t => ∏ p : Fin 2 × Fin k, A p ((permSigmaEquiv k).symm t p))
      (fun σ => by simp)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases q with ⟨I, I', J, J'⟩
    have hterm :
        (∑ e : FiberEquiv I I' J J',
          ∏ p : Fin 2 × Fin k, A p (assemblePerm I I' J J' e p)) =
        ∑ e : FiberEquiv I I' J J',
          (∏ x : {x // x ∈ Iᶜ}, block A 0 0 x.1 (e.1 x).1) *
          (∏ x : {x // x ∈ I}, block A 0 1 x.1 (e.2.1 x).1) *
          (∏ y : {y // y ∈ J'}, block A 1 0 y.1 (e.2.2.1 y).1) *
          (∏ y : {y // y ∈ J'ᶜ}, block A 1 1 y.1 (e.2.2.2 y).1) :=
      Finset.sum_congr rfl fun e _ => prod_assemblePerm A I I' J J' e
    change (∑ e : FiberEquiv I I' J J',
      ∏ p : Fin 2 × Fin k, A p (assemblePerm I I' J J' e p)) = _
    rw [hterm]
    simp only [FiberEquiv, Fintype.sum_prod_type, subPer]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [h1]
  simp only [SubsetQuad, Fintype.sum_prod_type]
  have hgroup : ∀ (f : Finset (Fin k) → ℂ),
      (∑ I : Finset (Fin k), f I) = ∑ r : Fin (k + 1), ∑ I : Subs k r.1, f I.1 := by
    intro f
    let φ : Finset (Fin k) ≃ Σ r : Fin (k + 1), Subs k r.1 :=
      { toFun := fun I => ⟨⟨I.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)⟩,
          ⟨I, rfl⟩⟩
        invFun := fun t => t.2.1
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨r, ⟨I, hI⟩⟩
          have hr : (⟨I.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I)⟩ :
              Fin (k + 1)) = r := Fin.ext hI
          refine Sigma.ext hr ?_
          subst hr
          rfl }
    rw [Fintype.sum_equiv φ f (fun t => f t.2.1) (fun _ => rfl), Fintype.sum_sigma]
  rw [hgroup]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold blockCrossingTerm
  refine Finset.sum_congr rfl fun I _ => ?_
  have hsum_restrict : ∀ (g : Finset (Fin k) → ℂ),
      (∀ S : Finset (Fin k), S.card ≠ r.1 → g S = 0) →
      (∑ S : Finset (Fin k), g S) = ∑ S : Subs k r.1, g S.1 := by
    intro g hg
    rw [hgroup]
    rw [Finset.sum_eq_single r]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun S _ => hg S.1 ?_
      intro hcard
      apply hr'
      exact Fin.ext (S.2.symm.trans hcard)
    · intro h
      exact absurd (Finset.mem_univ r) h
  rw [hsum_restrict _ (fun I' hI' => Finset.sum_eq_zero fun J _ =>
    Finset.sum_eq_zero fun J' _ => by
      have hc : I.1ᶜ.card ≠ I'ᶜ.card := by
        rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, I.2]
        have hle1 : r.1 ≤ k := Nat.lt_succ_iff.mp r.2
        have hle2 : I'.card ≤ k := by simpa using Finset.card_le_univ I'
        omega
      rw [subPer_eq_zero_of_card_ne _ _ _ hc]
      ring)]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [hsum_restrict _ (fun J hJ => Finset.sum_eq_zero fun J' _ => by
    rw [subPer_eq_zero_of_card_ne (block A 0 1) I.1 J (by rw [I.2]; exact Ne.symm hJ)]
    ring)]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hsum_restrict _ (fun J' hJ' => by
    rw [subPer_eq_zero_of_card_ne (block A 1 0) J' I'.1 (by rw [I'.2]; exact hJ')]
    ring)]

private lemma subPer_empty {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    subPer M ∅ ∅ = 1 := by
  unfold subPer
  rw [Finset.sum_eq_single (Equiv.refl _)]
  · simp
  · intro e _ he
    exfalso
    apply he
    ext ⟨x, hx⟩
    simp at hx
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma subPer_univ {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) :
    subPer M Finset.univ Finset.univ = M.permanent := by
  rw [subPer, permanent_eq_sum_prod_apply]
  let eqv := Equiv.subtypeUnivEquiv (α := Fin k) (p := fun x => x ∈ (Finset.univ : Finset (Fin k)))
    (fun _ => Finset.mem_univ _)
  refine Fintype.sum_equiv (Equiv.permCongr eqv) _ _ fun e => ?_
  refine Fintype.prod_equiv eqv _ _ fun x => ?_
  simp [eqv]

private lemma subPer_singleton {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    subPer M {i} {j} = M i j := by
  unfold subPer
  let e0 : {x // x ∈ ({i} : Finset (Fin k))} ≃ {y // y ∈ ({j} : Finset (Fin k))} :=
    { toFun := fun _ => ⟨j, mem_singleton_self j⟩
      invFun := fun _ => ⟨i, mem_singleton_self i⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext (mem_singleton.mp hx).symm
      right_inv := fun ⟨y, hy⟩ => Subtype.ext (mem_singleton.mp hy).symm }
  rw [Finset.sum_eq_single e0]
  · rw [Finset.prod_eq_single (⟨i, mem_singleton_self i⟩ : {x // x ∈ ({i} : Finset (Fin k))})]
    · rfl
    · intro ⟨x, hx⟩ _ hne
      exact absurd (Subtype.ext (mem_singleton.mp hx)) hne
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro e _ he
    exfalso
    apply he
    apply Equiv.ext
    intro x
    exact Subtype.ext (mem_singleton.mp (e x).2)
  · intro h
    exact absurd (Finset.mem_univ e0) h

private lemma subPer_conjTranspose {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ)
    (X Y : Finset (Fin k)) :
    subPer Mᴴ Y X = star (subPer M X Y) := by
  unfold subPer
  rw [star_sum]
  let symmEquiv : ({y // y ∈ Y} ≃ {x // x ∈ X}) ≃ ({x // x ∈ X} ≃ {y // y ∈ Y}) :=
    { toFun := Equiv.symm
      invFun := Equiv.symm
      left_inv := Equiv.symm_symm
      right_inv := Equiv.symm_symm }
  refine Fintype.sum_equiv symmEquiv _ _ fun e => ?_
  rw [star_prod]
  refine Fintype.prod_equiv e _ _ fun y => ?_
  simp [symmEquiv, Matrix.conjTranspose_apply]

private lemma blockCrossingTerm_zero {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    blockCrossingTerm A 0 = (block A 0 0).permanent * (block A 1 1).permanent := by
  unfold blockCrossingTerm
  let z : Subs k 0 := ⟨∅, card_empty⟩
  have huniq : ∀ S : Subs k 0, S = z := fun ⟨S, hS⟩ => Subtype.ext (card_eq_zero.mp hS)
  have hsum : ∀ (f : Subs k 0 → ℂ), (∑ S : Subs k 0, f S) = f z := fun f =>
    Finset.sum_eq_single z (fun S _ hS => absurd (huniq S) hS)
      (fun h => absurd (Finset.mem_univ z) h)
  simp_rw [hsum]
  simp [z, subPer_empty, subPer_univ]

private lemma blockCrossingTerm_top {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    blockCrossingTerm A k = (block A 0 1).permanent * (block A 1 0).permanent := by
  unfold blockCrossingTerm
  let u : Subs k k := ⟨Finset.univ, card_fin k⟩
  have huniq : ∀ S : Subs k k, S = u := fun ⟨S, hS⟩ =>
    Subtype.ext (Finset.eq_univ_of_card S (by simpa using hS))
  have hsum : ∀ (f : Subs k k → ℂ), (∑ S : Subs k k, f S) = f u := fun f =>
    Finset.sum_eq_single u (fun S _ hS => absurd (huniq S) hS)
      (fun h => absurd (Finset.mem_univ u) h)
  simp_rw [hsum]
  simp [u, subPer_empty, subPer_univ]

/-- Spectral factorization `B = V * Vᴴ` for a positive semidefinite complex matrix, with explicit
right-inverse matrix when `B` is positive definite. -/
private lemma exists_gram_factor {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ)
    (hB : B.PosSemidef) :
    ∃ V : Matrix (Fin k) (Fin k) ℂ,
      V * Vᴴ = B ∧ (B.PosDef → ∃ W : Matrix (Fin k) (Fin k) ℂ, V * W = 1) := by
  let U : Matrix (Fin k) (Fin k) ℂ := hB.isHermitian.eigenvectorUnitary
  let d : Fin k → ℝ := fun t => Real.sqrt (hB.isHermitian.eigenvalues t)
  let D : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun t => (d t : ℂ))
  let V : Matrix (Fin k) (Fin k) ℂ := U * D
  refine ⟨V, ?_, ?_⟩
  · have hD : D * Dᴴ = Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) := by
      dsimp only [D]
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1
      funext t
      simp only [d, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal]
      norm_cast
      exact Real.mul_self_sqrt (hB.eigenvalues_nonneg t)
    calc
      V * Vᴴ = (U * D) * (Dᴴ * Uᴴ) := by rw [Matrix.conjTranspose_mul]
      _ = U * (D * Dᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) * Uᴴ := by rw [hD]
      _ = B := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hB.isHermitian.spectral_theorem.symm
  · intro hPD
    let Dinv : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun t => ((d t : ℂ)⁻¹))
    let W : Matrix (Fin k) (Fin k) ℂ := Dinv * Uᴴ
    refine ⟨W, ?_⟩
    have hinv : D * Dinv = 1 := by
      dsimp only [D, Dinv]
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun t : Fin k => (d t : ℂ) * (d t : ℂ)⁻¹) = fun _ => 1 := by
        funext t
        have hpos : 0 < hB.isHermitian.eigenvalues t := hPD.eigenvalues_pos t
        have hdne : (d t : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
        exact mul_inv_cancel₀ hdne
      rw [h1, Matrix.diagonal_one]
    calc
      V * W = (U * D) * (Dinv * Uᴴ) := rfl
      _ = U * (D * Dinv) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hinv, Matrix.mul_one]
      _ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary

/-- Cardinality of bijections from a size-`s` subset to `Fin s` is `s!`. -/
private lemma card_equiv_fin {k s : ℕ} (X : Finset (Fin k)) (hX : X.card = s) :
    Fintype.card ({x // x ∈ X} ≃ Fin s) = Nat.factorial s := by
  have heq : Fintype.card {x // x ∈ X} = s := by simp [hX]
  let e0 : {x // x ∈ X} ≃ Fin s := Fintype.equivFinOfCardEq heq
  rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin s))),
    Fintype.card_perm, Fintype.card_fin]

/-- Gram identity for `symVec`: summing `symVec V X f * star (symVec V Y f)` over all
`f : Fin s → Fin k` yields `s! * subPer (V * Vᴴ) X Y`. -/
private lemma sum_symVec_mul_star {k s : ℕ} (V : Matrix (Fin k) (Fin k) ℂ)
    (X Y : Finset (Fin k)) (hX : X.card = s) :
    (∑ f : Fin s → Fin k, symVec V X f * star (symVec V Y f)) =
      (Nat.factorial s : ℂ) * subPer (V * Vᴴ) X Y := by
  have h1 :
      (∑ f : Fin s → Fin k, symVec V X f * star (symVec V Y f)) =
      ∑ f : Fin s → Fin k, ∑ e1 : {x // x ∈ X} ≃ Fin s, ∑ e2 : {y // y ∈ Y} ≃ Fin s,
        (∏ x : {x // x ∈ X}, V x.1 (f (e1 x))) * star (∏ y : {y // y ∈ Y}, V y.1 (f (e2 y))) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold symVec
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e1 _ => ?_
    rw [Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  trans ∑ e1 : {x // x ∈ X} ≃ Fin s, ∑ e2 : {y // y ∈ Y} ≃ Fin s,
      ∑ f : Fin s → Fin k,
        (∏ x : {x // x ∈ X}, V x.1 (f (e1 x))) * star (∏ y : {y // y ∈ Y}, V y.1 (f (e2 y)))
  · refine Finset.sum_congr rfl fun e1 _ => Finset.sum_comm
  have hinner : ∀ (e1 : {x // x ∈ X} ≃ Fin s) (e2 : {y // y ∈ Y} ≃ Fin s),
      (∑ f : Fin s → Fin k,
        (∏ x : {x // x ∈ X}, V x.1 (f (e1 x))) * star (∏ y : {y // y ∈ Y}, V y.1 (f (e2 y)))) =
      ∏ x : {x // x ∈ X}, (V * Vᴴ) x.1 ((e1.trans e2.symm) x).1 := by
    intro e1 e2
    have hstep : ∀ f : Fin s → Fin k,
        (∏ x : {x // x ∈ X}, V x.1 (f (e1 x))) * star (∏ y : {y // y ∈ Y}, V y.1 (f (e2 y))) =
        ∏ a : Fin s, (V (e1.symm a).1 (f a) * star (V (e2.symm a).1 (f a))) := by
      intro f
      rw [star_prod]
      rw [Fintype.prod_equiv e1 _ (fun a => V (e1.symm a).1 (f a)) (fun x => by simp)]
      rw [Fintype.prod_equiv e2 _ (fun a => star (V (e2.symm a).1 (f a))) (fun y => by simp)]
      rw [← Finset.prod_mul_distrib]
    simp_rw [hstep]
    rw [← Fintype.prod_sum (fun (a : Fin s) (t : Fin k) =>
      V (e1.symm a).1 t * star (V (e2.symm a).1 t))]
    refine Fintype.prod_equiv e1.symm _ _ fun a => ?_
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp_rw [hinner]
  have hreidx : ∀ e1 : {x // x ∈ X} ≃ Fin s,
      (∑ e2 : {y // y ∈ Y} ≃ Fin s,
        ∏ x : {x // x ∈ X}, (V * Vᴴ) x.1 ((e1.trans e2.symm) x).1) =
      subPer (V * Vᴴ) X Y := by
    intro e1
    unfold subPer
    let φ : ({y // y ∈ Y} ≃ Fin s) ≃ ({x // x ∈ X} ≃ {y // y ∈ Y}) :=
      { toFun := fun e2 => e1.trans e2.symm
        invFun := fun ψ => ψ.symm.trans e1
        left_inv := fun e2 => by ext y; simp
        right_inv := fun ψ => by ext x; simp }
    exact Fintype.sum_equiv φ _ _ fun e2 => rfl
  simp_rw [hreidx]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  exact_mod_cast card_equiv_fin X hX

/-- Key identity: `((k - r)!)^2 * blockCrossingTerm A r` is the sum of squared moduli of
`crossAmp VB VD C f g`. -/
private lemma factorial_sq_mul_blockCrossingTerm {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (hH : A.IsHermitian)
    (VB VD : Matrix (Fin k) (Fin k) ℂ)
    (hVB : VB * VBᴴ = block A 0 0) (hVD : VD * VDᴴ = block A 1 1)
    (r : ℕ) :
    ((Nat.factorial (k - r) : ℂ) * (Nat.factorial (k - r) : ℂ)) * blockCrossingTerm A r =
      ∑ f : Fin (k - r) → Fin k, ∑ g : Fin (k - r) → Fin k,
        crossAmp VB VD (block A 0 1) f g * star (crossAmp VB VD (block A 0 1) f g) := by
  have h10 : block A 1 0 = (block A 0 1)ᴴ := by
    funext y x
    simpa [block, Matrix.conjTranspose_apply] using (hH.apply (1, y) (0, x)).symm
  have hrhs :
      (∑ f : Fin (k - r) → Fin k, ∑ g : Fin (k - r) → Fin k,
        crossAmp VB VD (block A 0 1) f g * star (crossAmp VB VD (block A 0 1) f g)) =
      ∑ I : Subs k r, ∑ I' : Subs k r, ∑ J : Subs k r, ∑ J' : Subs k r,
        (∑ f : Fin (k - r) → Fin k, symVec VB I.1ᶜ f * star (symVec VB I'.1ᶜ f)) *
        subPer (block A 0 1) I.1 J.1 *
        star (subPer (block A 0 1) I'.1 J'.1) *
        (∑ g : Fin (k - r) → Fin k, symVec VD J'.1ᶜ g * star (symVec VD J.1ᶜ g)) := by
    have hexpand : ∀ (f g : Fin (k - r) → Fin k),
        crossAmp VB VD (block A 0 1) f g * star (crossAmp VB VD (block A 0 1) f g) =
        ∑ I : Subs k r, ∑ I' : Subs k r, ∑ J : Subs k r, ∑ J' : Subs k r,
          (symVec VB I.1ᶜ f * star (symVec VB I'.1ᶜ f)) *
          subPer (block A 0 1) I.1 J.1 *
          star (subPer (block A 0 1) I'.1 J'.1) *
          (symVec VD J'.1ᶜ g * star (symVec VD J.1ᶜ g)) := by
      intro f g
      unfold crossAmp
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_mul]
      conv_lhs =>
        arg 2; ext J
        rw [Finset.mul_sum]
        arg 2; ext I'
        rw [star_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I' _ =>
        Finset.sum_congr rfl fun J _ =>
        Finset.sum_congr rfl fun J' _ => ?_
      simp only [star_mul', star_star]
      ring
    simp_rw [hexpand]
    trans ∑ I : Subs k r, ∑ I' : Subs k r, ∑ J : Subs k r, ∑ J' : Subs k r,
        ∑ f : Fin (k - r) → Fin k, ∑ g : Fin (k - r) → Fin k,
          (symVec VB I.1ᶜ f * star (symVec VB I'.1ᶜ f)) *
          subPer (block A 0 1) I.1 J.1 *
          star (subPer (block A 0 1) I'.1 J'.1) *
          (symVec VD J'.1ᶜ g * star (symVec VD J.1ᶜ g))
    · rw [Finset.sum_comm]
      conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I' _ => ?_
      conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J' _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun I _ =>
        Finset.sum_congr rfl fun I' _ =>
        Finset.sum_congr rfl fun J _ =>
        Finset.sum_congr rfl fun J' _ => ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hrhs]
  unfold blockCrossingTerm
  conv_lhs => simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ =>
    Finset.sum_congr rfl fun I' _ =>
    Finset.sum_congr rfl fun J _ =>
    Finset.sum_congr rfl fun J' _ => ?_
  have hIc : I.1ᶜ.card = k - r := by
    rw [Finset.card_compl, Fintype.card_fin, I.2]
  have hJ'c : J'.1ᶜ.card = k - r := by
    rw [Finset.card_compl, Fintype.card_fin, J'.2]
  rw [sum_symVec_mul_star VB I.1ᶜ I'.1ᶜ hIc, hVB]
  rw [sum_symVec_mul_star VD J'.1ᶜ J.1ᶜ hJ'c, hVD]
  rw [h10, subPer_conjTranspose]
  ring

private lemma blockCrossingTerm_re_nonneg {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (hH : A.IsHermitian)
    (VB VD : Matrix (Fin k) (Fin k) ℂ)
    (hVB : VB * VBᴴ = block A 0 0) (hVD : VD * VDᴴ = block A 1 1)
    (r : ℕ) :
    0 ≤ (blockCrossingTerm A r).re := by
  have hid := factorial_sq_mul_blockCrossingTerm A hH VB VD hVB hVD r
  have hre := congrArg Complex.re hid
  have hfac_pos : (0 : ℝ) < (Nat.factorial (k - r) : ℝ) * (Nat.factorial (k - r) : ℝ) := by
    positivity
  have hmul : (((Nat.factorial (k - r) : ℂ) * (Nat.factorial (k - r) : ℂ)) *
      blockCrossingTerm A r).re =
      ((Nat.factorial (k - r) : ℝ) * (Nat.factorial (k - r) : ℝ)) * (blockCrossingTerm A r).re := by
    norm_cast
    simp [Complex.mul_re]
  rw [hmul] at hre
  have hrhs_nn : 0 ≤ (∑ f : Fin (k - r) → Fin k, ∑ g : Fin (k - r) → Fin k,
      crossAmp VB VD (block A 0 1) f g * star (crossAmp VB VD (block A 0 1) f g)).re := by
    simp only [Complex.re_sum]
    refine Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  rw [← hre] at hrhs_nn
  exact nonneg_of_mul_nonneg_right hrhs_nn hfac_pos

/-- Contracting `symVec V X f` against the tensor power `∏ a, u (f a)` evaluates to
`s! * ∏ x ∈ X, (V *ᵥ u) x`. -/
private lemma sum_symVec_mul_prod {k s : ℕ} (V : Matrix (Fin k) (Fin k) ℂ)
    (X : Finset (Fin k)) (hX : X.card = s) (u : Fin k → ℂ) :
    (∑ f : Fin s → Fin k, symVec V X f * (∏ a : Fin s, u (f a))) =
      (Nat.factorial s : ℂ) * ∏ x ∈ X, (V *ᵥ u) x := by
  simp only [symVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ e : {x // x ∈ X} ≃ Fin s,
      (∑ f : Fin s → Fin k, (∏ x : {x // x ∈ X}, V x.1 (f (e x))) * (∏ a : Fin s, u (f a))) =
      ∏ x ∈ X, (V *ᵥ u) x := by
    intro e
    have hstep : ∀ f : Fin s → Fin k,
        (∏ x : {x // x ∈ X}, V x.1 (f (e x))) * (∏ a : Fin s, u (f a)) =
        ∏ a : Fin s, (V (e.symm a).1 (f a) * u (f a)) := by
      intro f
      rw [Fintype.prod_equiv e _ (fun a => V (e.symm a).1 (f a)) (fun x => by simp)]
      rw [← Finset.prod_mul_distrib]
    simp_rw [hstep]
    rw [← Fintype.prod_sum (fun (a : Fin s) (t : Fin k) => V (e.symm a).1 t * u t)]
    rw [← Finset.prod_coe_sort X]
    exact Fintype.prod_equiv e.symm _ _ fun a => by
      simp [Matrix.mulVec, dotProduct]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  exact_mod_cast card_equiv_fin X hX

/-- If `blockCrossingTerm A 1` has zero real part and both diagonal blocks are positive definite,
then the off-diagonal block `block A 0 1` vanishes identically. -/
private lemma offDiag_eq_zero_of_crossOne_zero {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) (hH : A.IsHermitian)
    (VB VD WB WD : Matrix (Fin k) (Fin k) ℂ)
    (hVB : VB * VBᴴ = block A 0 0) (hVD : VD * VDᴴ = block A 1 1)
    (hWB : VB * WB = 1) (hWD : VD * WD = 1)
    (hzero : (blockCrossingTerm A 1).re = 0) :
    block A 0 1 = 0 := by
  have hid := factorial_sq_mul_blockCrossingTerm A hH VB VD hVB hVD 1
  have hre := congrArg Complex.re hid
  have hlhs : (((Nat.factorial (k - 1) : ℂ) * (Nat.factorial (k - 1) : ℂ)) *
      blockCrossingTerm A 1).re = 0 := by
    have hmul : (((Nat.factorial (k - 1) : ℂ) * (Nat.factorial (k - 1) : ℂ)) *
        blockCrossingTerm A 1).re =
        ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - 1) : ℝ)) *
          (blockCrossingTerm A 1).re := by
      norm_cast
      simp [Complex.mul_re]
    rw [hmul, hzero, mul_zero]
  rw [hlhs] at hre
  have hsum0 : ∑ f : Fin (k - 1) → Fin k, ∑ g : Fin (k - 1) → Fin k,
      Complex.normSq (crossAmp VB VD (block A 0 1) f g) = 0 := by
    have hre' : (∑ f : Fin (k - 1) → Fin k, ∑ g : Fin (k - 1) → Fin k,
        crossAmp VB VD (block A 0 1) f g * star (crossAmp VB VD (block A 0 1) f g)).re =
        ∑ f : Fin (k - 1) → Fin k, ∑ g : Fin (k - 1) → Fin k,
          Complex.normSq (crossAmp VB VD (block A 0 1) f g) := by
      simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    linarith
  have hamp0 : ∀ (f g : Fin (k - 1) → Fin k), crossAmp VB VD (block A 0 1) f g = 0 := by
    intro f g
    have hf0 := (Finset.sum_eq_zero_iff_of_nonneg (fun f' _ =>
      Finset.sum_nonneg fun g' _ => Complex.normSq_nonneg _)).mp hsum0 f (Finset.mem_univ f)
    have hg0 := (Finset.sum_eq_zero_iff_of_nonneg (fun g' _ =>
      Complex.normSq_nonneg _)).mp hf0 g (Finset.mem_univ g)
    exact Complex.normSq_eq_zero.mp hg0
  funext i0 j0
  let yB : Fin k → ℂ := fun x => if x = i0 then 0 else 1
  let yD : Fin k → ℂ := fun y => if y = j0 then 0 else 1
  let u : Fin k → ℂ := WB *ᵥ yB
  let v : Fin k → ℂ := WD *ᵥ yD
  have hVu : VB *ᵥ u = yB := by
    simp [u, Matrix.mulVec_mulVec, hWB]
  have hVv : VD *ᵥ v = yD := by
    simp [v, Matrix.mulVec_mulVec, hWD]
  have hcontract0 :
      (∑ f : Fin (k - 1) → Fin k, ∑ g : Fin (k - 1) → Fin k,
        crossAmp VB VD (block A 0 1) f g *
        (∏ a : Fin (k - 1), u (f a)) * star (∏ b : Fin (k - 1), v (g b))) = 0 := by
    simp [hamp0]
  have hcontract_eval :
      (∑ f : Fin (k - 1) → Fin k, ∑ g : Fin (k - 1) → Fin k,
        crossAmp VB VD (block A 0 1) f g *
        (∏ a : Fin (k - 1), u (f a)) * star (∏ b : Fin (k - 1), v (g b))) =
      ∑ I : Subs k 1, ∑ J : Subs k 1,
        ((Nat.factorial (k - 1) : ℂ) * ∏ x ∈ I.1ᶜ, yB x) *
        subPer (block A 0 1) I.1 J.1 *
        star ((Nat.factorial (k - 1) : ℂ) * ∏ y ∈ J.1ᶜ, yD y) := by
    have hfg : ∀ (f g : Fin (k - 1) → Fin k),
        crossAmp VB VD (block A 0 1) f g *
        (∏ a : Fin (k - 1), u (f a)) * star (∏ b : Fin (k - 1), v (g b)) =
        ∑ I : Subs k 1, ∑ J : Subs k 1,
          (symVec VB I.1ᶜ f * (∏ a : Fin (k - 1), u (f a))) *
          subPer (block A 0 1) I.1 J.1 *
          star (symVec VD J.1ᶜ g * (∏ b : Fin (k - 1), v (g b))) := by
      intro f g
      unfold crossAmp
      simp only [Finset.sum_mul, star_mul']
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      ring
    simp_rw [hfg]
    trans ∑ I : Subs k 1, ∑ J : Subs k 1,
        (∑ f : Fin (k - 1) → Fin k, symVec VB I.1ᶜ f * (∏ a : Fin (k - 1), u (f a))) *
        subPer (block A 0 1) I.1 J.1 *
        star (∑ g : Fin (k - 1) → Fin k, symVec VD J.1ᶜ g * (∏ b : Fin (k - 1), v (g b)))
    · rw [Finset.sum_comm]
      conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      conv_lhs => arg 2; ext g; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_comm, star_sum, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      have hIc : I.1ᶜ.card = k - 1 := by rw [Finset.card_compl, Fintype.card_fin, I.2]
      have hJc : J.1ᶜ.card = k - 1 := by rw [Finset.card_compl, Fintype.card_fin, J.2]
      rw [sum_symVec_mul_prod VB I.1ᶜ hIc u, hVu]
      rw [sum_symVec_mul_prod VD J.1ᶜ hJc v, hVv]
  rw [hcontract_eval] at hcontract0
  let sI0 : Subs k 1 := ⟨{i0}, Finset.card_singleton i0⟩
  let sJ0 : Subs k 1 := ⟨{j0}, Finset.card_singleton j0⟩
  have hprodB : ∀ I : Subs k 1, (∏ x ∈ I.1ᶜ, yB x) = if I = sI0 then 1 else 0 := by
    intro I
    split_ifs with hI
    · subst hI
      refine Finset.prod_eq_one fun x hx => ?_
      have hne : x ≠ i0 := by simpa [sI0] using hx
      simp [yB, hne]
    · have hi0 : i0 ∈ I.1ᶜ := by
        rw [Finset.mem_compl]
        intro hmem
        apply hI
        apply Subtype.ext
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp I.2
        have : i0 = x := by simpa [hx] using hmem
        simp [sI0, hx, this]
      exact Finset.prod_eq_zero hi0 (by simp [yB])
  have hprodD : ∀ J : Subs k 1, (∏ y ∈ J.1ᶜ, yD y) = if J = sJ0 then 1 else 0 := by
    intro J
    split_ifs with hJ
    · subst hJ
      refine Finset.prod_eq_one fun y hy => ?_
      have hne : y ≠ j0 := by simpa [sJ0] using hy
      simp [yD, hne]
    · have hj0 : j0 ∈ J.1ᶜ := by
        rw [Finset.mem_compl]
        intro hmem
        apply hJ
        apply Subtype.ext
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp J.2
        have : j0 = y := by simpa [hy] using hmem
        simp [sJ0, hy, this]
      exact Finset.prod_eq_zero hj0 (by simp [yD])
  simp_rw [hprodB, hprodD] at hcontract0
  have hcollapse :
      (∑ I : Subs k 1, ∑ J : Subs k 1,
        ((Nat.factorial (k - 1) : ℂ) * (if I = sI0 then (1 : ℂ) else 0)) *
        subPer (block A 0 1) I.1 J.1 *
        star ((Nat.factorial (k - 1) : ℂ) * (if J = sJ0 then (1 : ℂ) else 0))) =
      ((Nat.factorial (k - 1) : ℂ) * star (Nat.factorial (k - 1) : ℂ)) *
        block A 0 1 i0 j0 := by
    rw [Finset.sum_eq_single sI0]
    · rw [Finset.sum_eq_single sJ0]
      · simp only [↓reduceIte, mul_one, sI0, sJ0, subPer_singleton]
        ring
      · intro J _ hJ
        simp [hJ]
      · intro h
        exact absurd (Finset.mem_univ sJ0) h
    · intro I _ hI
      simp [hI]
    · intro h
      exact absurd (Finset.mem_univ sI0) h
  rw [hcollapse] at hcontract0
  have hfac_ne : (Nat.factorial (k - 1) : ℂ) * star (Nat.factorial (k - 1) : ℂ) ≠ 0 := by
    have hpos : (0 : ℕ) < Nat.factorial (k - 1) := Nat.factorial_pos _
    have hne : (Nat.factorial (k - 1) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    exact mul_ne_zero hne (star_ne_zero.mpr hne)
  exact (mul_eq_zero.mp hcontract0).resolve_left hfac_ne

private lemma blockCrossingTerm_eq_zero_of_offDiag_zero {k : ℕ}
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ)
    (hC : block A 0 1 = 0) (r : ℕ) (hr : 1 ≤ r) :
    blockCrossingTerm A r = 0 := by
  unfold blockCrossingTerm
  refine Finset.sum_eq_zero fun I _ => Finset.sum_eq_zero fun I' _ =>
    Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun J' _ => ?_
  have hsub0 : subPer (block A 0 1) I.1 J.1 = 0 := by
    unfold subPer
    refine Finset.sum_eq_zero fun e _ => ?_
    have hne : I.1.Nonempty := Finset.card_pos.mp (by omega : 0 < I.1.card)
    obtain ⟨x, hx⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : {x // x ∈ I.1})) (by simp [hC])
  simp [hsub0]

private lemma permanent_sub_blockPermanent_eq_sum {k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℂ) :
    A.permanent - (blockPermanentMatrix A).permanent =
      ∑ r ∈ ((Finset.univ : Finset (Fin (k + 1))).erase ⟨0, Nat.succ_pos k⟩).erase
          ⟨k, Nat.lt_succ_self k⟩,
        blockCrossingTerm A r.1 := by
  rw [permanent_eq_sum_crossing, per2]
  simp only [blockPermanentMatrix]
  set r0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  set rk : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
  have hne : r0 ≠ rk := by
    intro h
    have : (0 : ℕ) = k := congrArg Fin.val h
    omega
  have hrk_mem : rk ∈ (Finset.univ : Finset (Fin (k + 1))).erase r0 :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ rk⟩
  have hsplit :
      (∑ r : Fin (k + 1), blockCrossingTerm A r.1) =
        blockCrossingTerm A 0 + blockCrossingTerm A k +
        ∑ r ∈ ((Finset.univ : Finset (Fin (k + 1))).erase r0).erase rk,
          blockCrossingTerm A r.1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
    rw [← Finset.add_sum_erase _ _ hrk_mem]
    dsimp [r0, rk]
    ring
  rw [hsplit, blockCrossingTerm_zero, blockCrossingTerm_top]
  ring

theorem h1_proof : OMA.R_minc_marcus_block_permanent_inequality_R1.H1 := by
  intro k hk A hA
  have hP := psd_of A hA
  have hB : (block A 0 0).PosSemidef := hP.submatrix (fun r : Fin k => ((0 : Fin 2), r))
  have hD : (block A 1 1).PosSemidef := hP.submatrix (fun r : Fin k => ((1 : Fin 2), r))
  obtain ⟨VB, hVB, hVB_inv⟩ := exists_gram_factor (block A 0 0) hB
  obtain ⟨VD, hVD, hVD_inv⟩ := exists_gram_factor (block A 1 1) hD
  have hk1 : 1 ≤ k := by omega
  have hdiff := permanent_sub_blockPermanent_eq_sum hk1 A
  set S : Finset (Fin (k + 1)) :=
    ((Finset.univ : Finset (Fin (k + 1))).erase ⟨0, Nat.succ_pos k⟩).erase
      ⟨k, Nat.lt_succ_self k⟩
  have hterm_nn : ∀ r ∈ S, 0 ≤ (blockCrossingTerm A r.1).re := by
    intro r _
    exact blockCrossingTerm_re_nonneg A hA.1 VB VD hVB hVD r.1
  have hdiff_re : A.permanent.re - (blockPermanentMatrix A).permanent.re =
      ∑ r ∈ S, (blockCrossingTerm A r.1).re := by
    have := congrArg Complex.re hdiff
    simpa [Complex.sub_re, Complex.re_sum] using this
  constructor
  · have hnn : 0 ≤ A.permanent.re - (blockPermanentMatrix A).permanent.re := by
      rw [hdiff_re]
      exact Finset.sum_nonneg hterm_nn
    linarith
  · intro hPD
    constructor
    · intro heq
      have hsum0 : ∑ r ∈ S, (blockCrossingTerm A r.1).re = 0 := by linarith
      set r1 : Fin (k + 1) := ⟨1, by omega⟩
      have hr1_mem : r1 ∈ S := by
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, r1, ne_eq, Fin.mk.injEq]
        omega
      have hcross1_zero : (blockCrossingTerm A 1).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 r1 hr1_mem
      obtain ⟨WB, hWB⟩ := hVB_inv (pd_of _ (hPD 0))
      obtain ⟨WD, hWD⟩ := hVD_inv (pd_of _ (hPD 1))
      have hC0 : block A 0 1 = 0 :=
        offDiag_eq_zero_of_crossOne_zero A hA.1 VB VD WB WD hVB hVD hWB hWD hcross1_zero
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hC0
      · funext y x
        show block A 1 0 y x = 0
        have herm : block A 1 0 y x = star (block A 0 1 x y) := by
          simpa [block] using (hA.1.apply (1, y) (0, x)).symm
        rw [herm, hC0]
        simp
      · exact absurd rfl hij
    · intro hz
      have hC0 : block A 0 1 = 0 := hz 0 1 (by decide)
      have hsum0 : ∑ r ∈ S, blockCrossingTerm A r.1 = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr0 : r.1 ≠ 0 := by
          have : r ≠ ⟨0, Nat.succ_pos k⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          exact fun h => this (Fin.ext h)
        exact blockCrossingTerm_eq_zero_of_offDiag_zero A hC0 r.1 (by omega)
      rw [hsum0] at hdiff
      exact congrArg Complex.re (sub_eq_zero.mp hdiff)

end OMA.P_minc_marcus_block_permanent_inequality_R1_H1

theorem OMA.solution : OMA.R_minc_marcus_block_permanent_inequality_R1.H1 :=
  OMA.P_minc_marcus_block_permanent_inequality_R1_H1.h1_proof
