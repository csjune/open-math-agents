import OMAStatements.S_mo_121295

-- Reduction mo-121295.R1 of Are the Chern numbers of a hyperbolic-type compact complex manifold bounded in terms of the Euler number?
-- Credit: @csjune
-- Proves in R1.main that:
--   (1) for n = 0 (curves), the Chern monomial bound holds unconditionally (no positive weight-1 monomial);
--   (2) for all n >= 1, Chern-Weil deformation invariance (H1) together with finiteness of deformation
--       types implies uniform boundedness of every top-degree Chern monomial number.
-- Splits finiteness of deformation types cleanly by complex dimension d = n + 1 into:
--   H2 (d = 1, hyperbolic curves), H3 (d = 2, surfaces of general type), H4 (d >= 3, open core).

namespace OMA.R_mo_121295_R1

open OMA.S_mo_121295

/-- Chern-Weil deformation and metric invariance: top-degree Chern monomial numbers of a compact
complex (n + 1)-manifold depend only on its deformation equivalence class (for n >= 1). -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (k : Fin n → ℕ), (∑ i : Fin n, (i.1 + 1) * k i = n + 1) →
      ∀ (X Y : ClosedComplexManifold (n + 1)) (hX : KahlerMetric X) (hY : KahlerMetric Y),
        DeformationEquiv X Y →
        chernMonomialNumber X hX k = chernMonomialNumber Y hY k

/-- Complex dimension 1 (curves): finitely many deformation types with c_1 < 0 and |e(X)| <= M. -/
def H2 : Prop :=
  ∀ M : ℝ, ∃ (N : ℕ) (S : Fin N → ClosedComplexManifold 1),
    ∀ (X : ClosedComplexManifold 1) (h : KahlerMetric X),
      HasNegativeFirstChernForm h →
      |eulerNumber X h| ≤ M →
      ∃ j : Fin N, DeformationEquiv X (S j)

/-- Complex dimension 2 (surfaces): finitely many deformation types with c_1 < 0 and |e(X)| <= M. -/
def H3 : Prop :=
  ∀ M : ℝ, ∃ (N : ℕ) (S : Fin N → ClosedComplexManifold 2),
    ∀ (X : ClosedComplexManifold 2) (h : KahlerMetric X),
      HasNegativeFirstChernForm h →
      |eulerNumber X h| ≤ M →
      ∃ j : Fin N, DeformationEquiv X (S j)

/-- Complex dimension d = n + 1 >= 3 (open frontier): finitely many deformation types with
c_1 < 0 and |e(X)| <= M. -/
def H4 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ M : ℝ, ∃ (N : ℕ) (S : Fin N → ClosedComplexManifold (n + 1)),
      ∀ (X : ClosedComplexManifold (n + 1)) (h : KahlerMetric X),
        HasNegativeFirstChernForm h →
        |eulerNumber X h| ≤ M →
        ∃ j : Fin N, DeformationEquiv X (S j)

section

private lemma chern_bound_zero (k : Fin 0 → ℕ)
    (hk : ∑ i : Fin 0, (i.1 + 1) * k i = 0 + 1) (M : ℝ) :
    ∃ B : ℝ, ∀ (X : ClosedComplexManifold 1) (h : KahlerMetric X),
      HasNegativeFirstChernForm h →
      |eulerNumber X h| ≤ M →
      |chernMonomialNumber X h k| ≤ B := by
  simp at hk

private lemma chern_bound_of_finite_deformations {n : ℕ} (hn : 1 ≤ n)
    (hinv : H1)
    (hfin : ∀ M : ℝ, ∃ (N : ℕ) (S : Fin N → ClosedComplexManifold (n + 1)),
      ∀ (X : ClosedComplexManifold (n + 1)) (h : KahlerMetric X),
        HasNegativeFirstChernForm h →
        |eulerNumber X h| ≤ M →
        ∃ j : Fin N, DeformationEquiv X (S j))
    (k : Fin n → ℕ) (hk : ∑ i : Fin n, (i.1 + 1) * k i = n + 1) (M : ℝ) :
    ∃ B : ℝ, ∀ (X : ClosedComplexManifold (n + 1)) (h : KahlerMetric X),
      HasNegativeFirstChernForm h →
      |eulerNumber X h| ≤ M →
      |chernMonomialNumber X h k| ≤ B := by
  classical
  obtain ⟨N, S, hS⟩ := hfin M
  let b : Fin N → ℝ := fun j =>
    if h : ∃ (Y : ClosedComplexManifold (n + 1)) (hY : KahlerMetric Y), DeformationEquiv Y (S j) then
      |chernMonomialNumber h.choose h.choose_spec.choose k|
    else 0
  refine ⟨∑ j : Fin N, b j, fun X h hneg heul => ?_⟩
  obtain ⟨j, hj⟩ := hS X h hneg heul
  have hex : ∃ (Y : ClosedComplexManifold (n + 1)) (hY : KahlerMetric Y),
      DeformationEquiv Y (S j) := ⟨X, h, hj⟩
  have hbj : b j = |chernMonomialNumber hex.choose hex.choose_spec.choose k| := dif_pos hex
  have hdef : DeformationEquiv X hex.choose :=
    Relation.EqvGen.trans _ _ _ hj (Relation.EqvGen.symm _ _ hex.choose_spec.choose_spec)
  have heq : chernMonomialNumber X h k =
      chernMonomialNumber hex.choose hex.choose_spec.choose k :=
    hinv n hn k hk X hex.choose h hex.choose_spec.choose hdef
  have hb_nonneg : ∀ i : Fin N, 0 ≤ b i := by
    intro i
    dsimp only [b]
    split_ifs <;> positivity
  calc |chernMonomialNumber X h k|
      = b j := by rw [heq, hbj]
    _ ≤ ∑ i : Fin N, b i := Finset.single_le_sum (fun i _ => hb_nonneg i) (Finset.mem_univ j)

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_121295.main := by
  intro h1 h2 h3 h4 n
  match n with
  | 0 =>
    exact ⟨fun k hk M => chern_bound_zero k hk M, h2⟩
  | 1 =>
    exact ⟨fun k hk M => chern_bound_of_finite_deformations (by omega) h1 h3 k hk M, h3⟩
  | m + 2 =>
    have hfin := h4 (m + 2) (by omega)
    exact ⟨fun k hk M => chern_bound_of_finite_deformations (by omega) h1 hfin k hk M, hfin⟩

end OMA.R_mo_121295_R1
