import OMAStatements.S_mo_235288

-- Problem: Throwing darts at a barn and putting a bullseye around them in higher dimensions
-- Upstream: formal-conjectures statements/mo-235288.lean:0 (declaration OMA.S_mo_235288.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)

open Filter MeasureTheory Metric Set BigOperators
open scoped Topology ENNReal RealInnerProductSpace

namespace MO235288

open OMA.S_mo_235288

/-! ### Hoisted definitions -/

/-- Volume of the unit closed ball in `Space d`. -/
noncomputable def kappa (d : ℕ) : ℝ :=
  (volume (closedBall (0 : Space d) 1)).toReal

/-- Product Lebesgue measure on `Fin m → Space d`. -/
noncomputable abbrev piVol (d m : ℕ) : Measure (Fin m → Space d) :=
  Measure.pi (fun _ : Fin m => (volume : Measure (Space d)))

/-- Anchored configurations of `m` points sharing a closed unit ball with `0`. -/
def anchoredSet (d m : ℕ) : Set (Fin m → Space d) :=
  {y | ∃ c : Space d, ‖c‖ ≤ 1 ∧ ∀ i, ‖y i - c‖ ≤ 1}

/-- Measure of `anchoredSet d m`. -/
noncomputable def Ival (d m : ℕ) : ℝ :=
  (piVol d m (anchoredSet d m)).toReal

/-- Prepend the origin `0` to `y : Fin m → Space d`. -/
def fullPts {d m : ℕ} (y : Fin m → Space d) : Fin (m + 1) → Space d :=
  Fin.cases 0 y

/-- Gram matrix of `y : Fin k → Space d`. -/
noncomputable def gramMat {d k : ℕ} (y : Fin k → Space d) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of (fun i j => ⟪y i, y j⟫)

/-- Right-hand side vector `1/2 * ‖y i‖^2` for circumcenter equations. -/
noncomputable def halfNormSq {d k : ℕ} (y : Fin k → Space d) : Fin k → ℝ :=
  fun i => (1 / 2 : ℝ) * ‖y i‖ ^ 2

/-- Barycentric weights of the circumcenter of `(0, y 0, ..., y (k-1))` in its affine span. -/
noncomputable def circumAlpha {d k : ℕ} (y : Fin k → Space d) : Fin k → ℝ :=
  (gramMat y)⁻¹.mulVec (halfNormSq y)

/-- Weight at the origin `0` in the affine combination for the circumcenter. -/
noncomputable def circumAlpha0 {d k : ℕ} (y : Fin k → Space d) : ℝ :=
  1 - ∑ i : Fin k, circumAlpha y i

/-- Circumcenter of `(0, y 0, ..., y (k-1))` in the span of `y`. -/
noncomputable def circumCenter {d k : ℕ} (y : Fin k → Space d) : Space d :=
  ∑ i : Fin k, circumAlpha y i • y i

/-- Circumradius of `(0, y 0, ..., y (k-1))`. -/
noncomputable def circumRadius {d k : ℕ} (y : Fin k → Space d) : ℝ :=
  ‖circumCenter y‖

/-- Tuples `y : Fin k → Space d` whose simplex `(0, y)` is nondegenerate, acute (circumcenter in
convex hull), and has circumradius at most `1`. -/
def simplexSet (d k : ℕ) : Set (Fin k → Space d) :=
  {y | (gramMat y).det ≠ 0 ∧ (∀ i, 0 ≤ circumAlpha y i) ∧ 0 ≤ circumAlpha0 y ∧
    circumRadius y ≤ 1}

/-- Measure of `simplexSet d k`. -/
noncomputable def Mval (d k : ℕ) : ℝ :=
  (piVol d k (simplexSet d k)).toReal

/-- Candidate limit sequence `C d` for `d ≥ 1`. -/
noncomputable def Cval (d : ℕ) : ℝ :=
  if d = 0 then 0 else ((d : ℝ) / ((d + 1).factorial : ℝ)) * (Mval d d / kappa d ^ d)

/-- Canonical equivalence from `Fin (T.card - 1)` to `T.erase (T.min' _)`. -/
noncomputable def relEquiv {m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) :
    Fin (T.card - 1) ≃ (T.erase (T.min' (Finset.card_pos.mp (by omega))) : Finset (Fin (m + 1))) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.min'_mem T _)])).symm

/-- Extract the relative vectors of a nonempty subset `T` of `Fin (m + 1)` anchored at its
minimum element `t₀`, indexed by `Fin (T.card - 1)`. -/
noncomputable def relVecs {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card)
    (y : Fin m → Space d) : Fin (T.card - 1) → Space d :=
  fun i => fullPts y (relEquiv T hT i).1 - fullPts y (T.min' (Finset.card_pos.mp (by omega)))

/-- The circumcenter of the points indexed by `T` inside `fullPts y`. -/
noncomputable def subCenter {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card)
    (y : Fin m → Space d) : Space d :=
  fullPts y (T.min' (Finset.card_pos.mp (by omega))) + circumCenter (relVecs T hT y)

/-- The circumradius of the points indexed by `T` inside `fullPts y`. -/
noncomputable def subRadius {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card)
    (y : Fin m → Space d) : ℝ :=
  circumRadius (relVecs T hT y)

/-- Configurations in `anchoredSet d m` whose unique minimal enclosing ball support is `T`. -/
def pieceSet {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) :
    Set (Fin m → Space d) :=
  {y | relVecs T hT y ∈ simplexSet d (T.card - 1) ∧
    ∀ j : Fin (m + 1), j ∉ T → ‖fullPts y j - subCenter T hT y‖ < subRadius T hT y}

/-- Degenerate set where a subset `T` of size `2 ≤ |T| ≤ d + 1` is affinely dependent. -/
def badAff {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) :
    Set (Fin m → Space d) :=
  {y | (gramMat (relVecs T hT y)).det = 0}

/-- Degenerate set where `T` is affinely independent and a point `j ∉ T` lies on its circumsphere. -/
def badSph {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) (j : Fin (m + 1)) :
    Set (Fin m → Space d) :=
  {y | (gramMat (relVecs T hT y)).det ≠ 0 ∧
    ‖fullPts y j - subCenter T hT y‖ = subRadius T hT y}

/-- Explicit vertex `v₀ = -(1 / (2 √d)) * (1, ..., 1)` for positivity of `Mval d d`. -/
noncomputable def starV0 (d : ℕ) : Space d :=
  WithLp.toLp 2 (fun _ : Fin d => -(1 / (2 * Real.sqrt d)))

/-- Explicit simplex `y⋆ i = (1/2) eᵢ - v₀` in the interior of `simplexSet d d`. -/
noncomputable def starPt (d : ℕ) : Fin d → Space d :=
  fun i => WithLp.toLp 2 (fun j : Fin d => (if j = i then (1 / 2 : ℝ) else 0) + 1 / (2 * Real.sqrt d))

/-- Open domain for the flat-space change of variables in `Fin (d + 1) → Space d`. -/
def covDom (d : ℕ) : Set (Fin (d + 1) → Space d) :=
  {w | (∀ k : Fin (d + 1), 0 < ‖w k‖ ∧ ‖w k‖ < 1) ∧
    (gramMat (fun i : Fin d => (‖w 0‖ / ‖w i.succ‖) • w i.succ - w 0)).det ≠ 0}

/-- Flat-space change of variables map on `Fin (d + 1) → Space d`. -/
noncomputable def covMap (d : ℕ) (w : Fin (d + 1) → Space d) : Fin (d + 1) → Space d :=
  Fin.cases
    (WithLp.toLp 2 (fun i : Fin d => ‖w i.succ‖))
    (fun i : Fin d => (‖w 0‖ / ‖w i.succ‖) • w i.succ - w 0)

/-- Target box `(0, 1)^d` inside `Space d`. -/
def unitCubeOpen (d : ℕ) : Set (Space d) :=
  {v | ∀ i : Fin d, 0 < v.ofLp i ∧ v.ofLp i < 1}

/-- Unit direction `‖x‖⁻¹ • x` (for `x ≠ 0`). -/
noncomputable def unitDir {d : ℕ} (x : Space d) : Space d :=
  ‖x‖⁻¹ • x

/-- Frechet derivative of `covMap d` at `w` as a continuous linear map. -/
noncomputable def covDeriv (d : ℕ) (w : Fin (d + 1) → Space d) :
    (Fin (d + 1) → Space d) →L[ℝ] (Fin (d + 1) → Space d) :=
  ContinuousLinearMap.pi (fun k =>
    Fin.cases
      (((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi (fun i : Fin d =>
          (innerSL ℝ (unitDir (w i.succ))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ))))
      (fun i : Fin d =>
        let ui := unitDir (w i.succ)
        let u0 := unitDir (w 0)
        let sc : ℝ := ‖w 0‖ / ‖w i.succ‖
        let p0 : (Fin (d + 1) → Space d) →L[ℝ] Space d :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) 0
        let pi : (Fin (d + 1) → Space d) →L[ℝ] Space d :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ
        sc • (pi - (((innerSL ℝ ui).smulRight ui).comp pi)) +
          (((innerSL ℝ u0).smulRight ui).comp p0) - p0)
      k)

/-- Block-diagonal scaling factor `D` of `covDeriv d w`. -/
noncomputable def covDiag (d : ℕ) (w : Fin (d + 1) → Space d) :
    (Fin (d + 1) → Space d) →ₗ[ℝ] (Fin (d + 1) → Space d) :=
  LinearMap.pi (fun k =>
    Fin.cases
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) (0 : Fin (d + 1)))
      (fun i : Fin d =>
        let ui := unitDir (w i.succ)
        let sc : ℝ := ‖w 0‖ / ‖w i.succ‖
        ((innerSL ℝ ui).toLinearMap.smulRight ui +
          sc • (LinearMap.id - (innerSL ℝ ui).toLinearMap.smulRight ui)).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ))
      k)

/-- Unitriangular shear inverse `S⁻¹` in the factorization `L = K ∘ S⁻¹ ∘ D`. -/
noncomputable def covShearInv (d : ℕ) (w : Fin (d + 1) → Space d) :
    (Fin (d + 1) → Space d) →ₗ[ℝ] (Fin (d + 1) → Space d) :=
  LinearMap.pi (fun k =>
    Fin.cases
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) (0 : Fin (d + 1)))
      (fun i : Fin d =>
        let ui := unitDir (w i.succ)
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ -
          (LinearMap.id - (innerSL ℝ ui).toLinearMap.smulRight ui).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) (0 : Fin (d + 1))))
      k)

/-- Core factor `K` in `L = K ∘ S⁻¹ ∘ D`. -/
noncomputable def covCore (d : ℕ) (w : Fin (d + 1) → Space d) :
    (Fin (d + 1) → Space d) →ₗ[ℝ] (Fin (d + 1) → Space d) :=
  LinearMap.pi (fun k =>
    Fin.cases
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        (LinearMap.pi (fun i : Fin d =>
          (innerSL ℝ (unitDir (w i.succ))).toLinearMap.comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ))))
      (fun i : Fin d =>
        let ui := unitDir (w i.succ)
        let u0 := unitDir (w 0)
        (LinearMap.id - (innerSL ℝ ui).toLinearMap.smulRight ui).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ) +
          ((innerSL ℝ (u0 - ui)).toLinearMap.smulRight ui).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) (0 : Fin (d + 1))))
      k)

/-- Orthogonal involution `P` swapping slot `0` with the `uᵢ`-components of slots `i.succ`. -/
noncomputable def covPerm (d : ℕ) (w : Fin (d + 1) → Space d) :
    (Fin (d + 1) → Space d) →ₗ[ℝ] (Fin (d + 1) → Space d) :=
  LinearMap.pi (fun k =>
    Fin.cases
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
        (LinearMap.pi (fun i : Fin d =>
          (innerSL ℝ (unitDir (w i.succ))).toLinearMap.comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ))))
      (fun i : Fin d =>
        let ui := unitDir (w i.succ)
        ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
            ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp
              (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) (0 : Fin (d + 1))))).smulRight ui +
          (LinearMap.id - (innerSL ℝ ui).toLinearMap.smulRight ui).comp
            (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ))
      k)

/-- `d × d` matrix with `i`-th row `unitDir (w 0) - unitDir (w i.succ)`. -/
noncomputable def covCoreMat (d : ℕ) (w : Fin (d + 1) → Space d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of (fun i j => (unitDir (w 0) - unitDir (w i.succ)).ofLp j)

/-- Linear map on `Space d` corresponding to `covCoreMat d w`. -/
noncomputable def covCoreA (d : ℕ) (w : Fin (d + 1) → Space d) : Space d →ₗ[ℝ] Space d :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi (fun i : Fin d => (innerSL ℝ (unitDir (w 0) - unitDir (w i.succ))).toLinearMap))

/-- Standard basis on `Fin m → Space d` indexed by `Fin m × Fin d`. -/
noncomputable def piSpaceEquiv (d m : ℕ) : (Fin m × Fin d → ℝ) ≃ₗ[ℝ] (Fin m → Space d) where
  toFun f k := WithLp.toLp 2 (fun j => f (k, j))
  invFun x p := (x p.1).ofLp p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard coordinate basis on `Fin m → Space d`. -/
noncomputable def piSpaceBasis (d m : ℕ) : Module.Basis (Fin m × Fin d) ℝ (Fin m → Space d) :=
  (Pi.basisFun ℝ (Fin m × Fin d)).map (piSpaceEquiv d m)

/-- Measure-preserving shear shifting coordinates in `T \ {i₀.succ}` by `+ u i₀`. -/
def shearMap {d m : ℕ} (T : Finset (Fin (m + 1))) (i₀ : Fin m)
    (u : Fin m → Space d) : Fin m → Space d :=
  fun i => if i = i₀ then u i₀ else if i.succ ∈ T then u i + u i₀ else u i

/-- Inverse of `shearMap`. -/
def shearInv {d m : ℕ} (T : Finset (Fin (m + 1))) (i₀ : Fin m)
    (y : Fin m → Space d) : Fin m → Space d :=
  fun i => if i = i₀ then y i₀ else if i.succ ∈ T then y i - y i₀ else y i

/-- `shearMap` packaged as a `MeasurableEquiv`. -/
def shearEquiv {d m : ℕ} (T : Finset (Fin (m + 1))) (i₀ : Fin m) :
    (Fin m → Space d) ≃ᵐ (Fin m → Space d) where
  toFun := shearMap T i₀
  invFun := shearInv T i₀
  left_inv u := by
    funext i
    by_cases h1 : i = i₀
    · simp [shearMap, shearInv, h1]
    · by_cases h2 : i.succ ∈ T <;> simp [shearMap, shearInv, h1, h2]
  right_inv y := by
    funext i
    by_cases h1 : i = i₀
    · simp [shearMap, shearInv, h1]
    · by_cases h2 : i.succ ∈ T <;> simp [shearMap, shearInv, h1, h2]
  measurable_toFun := by
    refine measurable_pi_lambda _ (fun i => ?_)
    by_cases h1 : i = i₀
    · simpa [shearMap, h1] using (measurable_pi_apply (a := i₀) : Measurable fun u : Fin m → Space d => u i₀)
    · by_cases h2 : i.succ ∈ T
      · have hm : Measurable (fun u : Fin m → Space d => u i + u i₀) :=
          (measurable_pi_apply i).add (measurable_pi_apply i₀)
        simpa [shearMap, h1, h2] using hm
      · simpa [shearMap, h1, h2] using (measurable_pi_apply (a := i) : Measurable fun u : Fin m → Space d => u i)
  measurable_invFun := by
    refine measurable_pi_lambda _ (fun i => ?_)
    by_cases h1 : i = i₀
    · simpa [shearInv, h1] using (measurable_pi_apply (a := i₀) : Measurable fun y : Fin m → Space d => y i₀)
    · by_cases h2 : i.succ ∈ T
      · have hm : Measurable (fun y : Fin m → Space d => y i - y i₀) :=
          (measurable_pi_apply i).sub (measurable_pi_apply i₀)
        simpa [shearInv, h1, h2] using hm
      · simpa [shearInv, h1, h2] using (measurable_pi_apply (a := i) : Measurable fun y : Fin m → Space d => y i)

/-! ### Section 1: Ball volume and uniform boundary sandwich -/

private lemma piVol_eq_volume (d m : ℕ) :
    piVol d m = (volume : Measure (Fin m → Space d)) := rfl

private lemma kappa_pos {d : ℕ} (hd : 0 < d) : 0 < kappa d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold kappa
  have hlt : volume (closedBall (0 : Space d) 1) < ⊤ := measure_closedBall_lt_top
  have hne : volume (closedBall (0 : Space d) 1) ≠ 0 := by
    rw [EuclideanSpace.volume_closedBall]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact ENNReal.toReal_pos hne hlt.ne

private lemma kappa_eq {d : ℕ} (hd : 0 < d) :
    kappa d = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  unfold kappa
  have h1 : volume (closedBall (0 : Space d) 1) =
      ENNReal.ofReal (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    rw [EuclideanSpace.volume_closedBall]
    simp [Fintype.card_fin]
  rw [h1, ENNReal.toReal_ofReal (by positivity)]

private lemma volume_closedBall_eq {d : ℕ} (hd : 0 < d) (r : ℝ) (hr : 0 ≤ r) :
    volume (closedBall (0 : Space d) r) = ENNReal.ofReal (r ^ d * kappa d) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← kappa_eq hd,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d)]

private lemma volume_closedBall_toReal {d : ℕ} (hd : 0 < d) (r : ℝ) (hr : 0 ≤ r) :
    (volume (closedBall (0 : Space d) r)).toReal = r ^ d * kappa d := by
  rw [volume_closedBall_eq hd r hr,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr d) (kappa_pos hd).le)]

private lemma volume_ball_eq {d : ℕ} (hd : 0 < d) (x : Space d) (r : ℝ) (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (r ^ d * kappa d) := by
  have : Nontrivial (Space d) := by
    refine ⟨⟨0, WithLp.toLp 2 (fun _ => 1), fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Space d => v.ofLp ⟨0, hd⟩) h
    norm_num at h0
  rw [← Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_closedBall_center]
  exact volume_closedBall_eq hd r hr

private lemma anchoredSet_subset_box (d m : ℕ) :
    anchoredSet d m ⊆ Set.univ.pi (fun _ : Fin m => closedBall (0 : Space d) 2) := by
  intro y hy i _
  rcases hy with ⟨c, hc, hyc⟩
  simp only [mem_closedBall_zero_iff]
  calc ‖y i‖ = ‖(y i - c) + c‖ := by abel_nf
    _ ≤ ‖y i - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add (hyc i) hc
    _ = 2 := by norm_num

private lemma anchoredSet_measure_lt_top (d m : ℕ) :
    piVol d m (anchoredSet d m) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (anchoredSet_subset_box d m)) ?_
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top (fun _ _ => measure_closedBall_lt_top)

private lemma isClosed_anchoredSet (d m : ℕ) : IsClosed (anchoredSet d m) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hu hlim
  have hmem : ∀ n, ∃ c : Space d, ‖c‖ ≤ 1 ∧ ∀ i, ‖u n i - c‖ ≤ 1 := hu
  choose cs hcs_norm hcs_dist using hmem
  have hK : IsCompact (closedBall (0 : Space d) 1) := isCompact_closedBall 0 1
  obtain ⟨c, hcK, φ, hφ_mono, hφ_lim⟩ :=
    hK.tendsto_subseq (fun n => by simpa [mem_closedBall_zero_iff] using hcs_norm n)
  refine ⟨c, by simpa [mem_closedBall_zero_iff] using hcK, fun i => ?_⟩
  have hlim_i : Tendsto (fun n => ‖u (φ n) i - cs (φ n)‖) atTop (𝓝 ‖y i - c‖) :=
    (((continuous_apply i).tendsto y).comp (hlim.comp hφ_mono.tendsto_atTop) |>.sub hφ_lim).norm
  exact le_of_tendsto hlim_i (Eventually.of_forall (fun n => hcs_dist (φ n) i))

private lemma measurableSet_anchoredSet (d m : ℕ) : MeasurableSet (anchoredSet d m) :=
  (isClosed_anchoredSet d m).measurableSet

private lemma isClosed_configurations (d n : ℕ) (r : ℝ) : IsClosed (configurations d n r) := by
  by_cases hn : n = 0
  · subst hn
    have : configurations d 0 r = Set.univ := by
      ext x; exact ⟨fun _ => trivial, fun _ => ⟨fun i => Fin.elim0 i, 0, fun i => Fin.elim0 i⟩⟩
    rw [this]; exact isClosed_univ
  · have h0 : 0 < n := Nat.pos_of_ne_zero hn
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu hlim
    have hmem : ∀ k, (∀ i, ‖u k i‖ ≤ r) ∧ ∃ c : Space d, ∀ i, ‖u k i - c‖ ≤ 1 := hu
    choose hu_r hcs using hmem
    choose cs hcs_dist using hcs
    have hK : IsCompact (closedBall (0 : Space d) (max r 0 + 1)) := isCompact_closedBall 0 _
    have hcsK : ∀ k, cs k ∈ closedBall (0 : Space d) (max r 0 + 1) := by
      intro k
      simp only [mem_closedBall_zero_iff]
      let i0 : Fin n := ⟨0, h0⟩
      calc ‖cs k‖ = ‖u k i0 - (u k i0 - cs k)‖ := by abel_nf
        _ ≤ ‖u k i0‖ + ‖u k i0 - cs k‖ := norm_sub_le _ _
        _ ≤ r + 1 := add_le_add (hu_r k i0) (hcs_dist k i0)
        _ ≤ max r 0 + 1 := by linarith [le_max_left r 0]
    obtain ⟨c, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hcsK
    refine ⟨fun i => ?_, c, fun i => ?_⟩
    · have hlim_i : Tendsto (fun k => ‖u k i‖) atTop (𝓝 ‖x i‖) :=
        (((continuous_apply i).tendsto x).comp hlim).norm
      exact le_of_tendsto hlim_i (Eventually.of_forall (fun k => hu_r k i))
    · have hlim_i : Tendsto (fun k => ‖u (φ k) i - cs (φ k)‖) atTop (𝓝 ‖x i - c‖) :=
        (((continuous_apply i).tendsto x).comp (hlim.comp hφ_mono.tendsto_atTop) |>.sub hφ_lim).norm
      exact le_of_tendsto hlim_i (Eventually.of_forall (fun k => hcs_dist (φ k) i))

private lemma configurations_measure_bounds (d m : ℕ) {r : ℝ} (_hr : 2 ≤ r) :
    volume (closedBall (0 : Space d) (r - 2)) * piVol d m (anchoredSet d m) ≤
      piVol d (m + 1) (configurations d (m + 1) r) ∧
    piVol d (m + 1) (configurations d (m + 1) r) ≤
      volume (closedBall (0 : Space d) r) * piVol d m (anchoredSet d m) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Space d) (0 : Fin (m + 1))
  have hmp : MeasurePreserving e (piVol d (m + 1)) ((volume : Measure (Space d)).prod (piVol d m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure (Space d))) 0
  let s : Set (Space d × (Fin m → Space d)) := e.symm ⁻¹' configurations d (m + 1) r
  have hs_meas : MeasurableSet s :=
    (isClosed_configurations d (m + 1) r).measurableSet.preimage e.symm.measurable
  have heq : piVol d (m + 1) (configurations d (m + 1) r) =
      ((volume : Measure (Space d)).prod (piVol d m)) s := by
    rw [← hmp.measure_preimage hs_meas.nullMeasurableSet]
    congr 1; ext x; simp [s]
  rw [heq, Measure.prod_apply hs_meas]
  have hshift : ∀ x₀ : Space d,
      piVol d m (Prod.mk x₀ ⁻¹' {p | (fun i => p.2 i - p.1) ∈ anchoredSet d m}) =
        piVol d m (anchoredSet d m) := by
    intro x₀
    have hpre : Prod.mk x₀ ⁻¹' {p : Space d × (Fin m → Space d) |
        (fun i => p.2 i - p.1) ∈ anchoredSet d m} =
        (fun y : Fin m → Space d => y + fun _ => -x₀) ⁻¹' anchoredSet d m := by
      ext y; change (fun i => y i - x₀) ∈ anchoredSet d m ↔ (y + fun _ => -x₀) ∈ anchoredSet d m
      have : (fun i => y i - x₀) = (y + fun _ => -x₀) := by ext i; exact sub_eq_add_neg _ _
      rw [this]
    rw [hpre]
    exact measure_preimage_add_right (piVol d m) (fun _ => -x₀) (anchoredSet d m)
  have he0 : ∀ (x₀ : Space d) (y : Fin m → Space d), e.symm (x₀, y) 0 = x₀ := fun x₀ y =>
    Fin.insertNth_apply_same (α := fun _ => Space d) 0 x₀ y
  have hes : ∀ (x₀ : Space d) (y : Fin m → Space d) (j : Fin m), e.symm (x₀, y) j.succ = y j :=
    fun x₀ y j => Fin.insertNth_apply_succAbove (α := fun _ => Space d) 0 x₀ y j
  constructor
  · have hlow : ∀ x₀ : Space d,
        (closedBall (0 : Space d) (r - 2)).indicator (fun _ => piVol d m (anchoredSet d m)) x₀ ≤
          piVol d m (Prod.mk x₀ ⁻¹' s) := by
      intro x₀
      by_cases hx₀ : x₀ ∈ closedBall (0 : Space d) (r - 2)
      · rw [indicator_of_mem hx₀, ← hshift x₀]
        refine measure_mono ?_
        intro y hy
        simp only [mem_preimage, mem_ofPred_eq] at hy
        rcases hy with ⟨c, hc, hyc⟩
        simp only [s, mem_preimage, configurations, mem_ofPred_eq]
        refine ⟨?_, x₀ + c, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · rw [he0]
            have hx0' : ‖x₀‖ ≤ r - 2 := by simpa [mem_closedBall_zero_iff] using hx₀
            linarith
          · intro j
            rw [hes]
            have hx0' : ‖x₀‖ ≤ r - 2 := by simpa [mem_closedBall_zero_iff] using hx₀
            have hstep : ‖y j - x₀‖ ≤ 2 := by
              calc ‖y j - x₀‖ = ‖(y j - x₀ - c) + c‖ := by abel_nf
                _ ≤ ‖y j - x₀ - c‖ + ‖c‖ := norm_add_le _ _
                _ ≤ 1 + 1 := add_le_add (hyc j) hc
                _ = 2 := by norm_num
            calc ‖y j‖ = ‖(y j - x₀) + x₀‖ := by abel_nf
              _ ≤ ‖y j - x₀‖ + ‖x₀‖ := norm_add_le _ _
              _ ≤ 2 + (r - 2) := add_le_add hstep hx0'
              _ = r := by ring
        · intro i
          refine Fin.cases ?_ ?_ i
          · rw [he0]
            have : x₀ - (x₀ + c) = -c := by abel
            rw [this, norm_neg]; exact hc
          · intro j
            rw [hes]
            have : y j - (x₀ + c) = (y j - x₀) - c := by abel
            rw [this]; exact hyc j
      · rw [indicator_of_notMem hx₀]; exact bot_le
    calc volume (closedBall (0 : Space d) (r - 2)) * piVol d m (anchoredSet d m)
        = ∫⁻ x₀, (closedBall (0 : Space d) (r - 2)).indicator
            (fun _ => piVol d m (anchoredSet d m)) x₀ ∂volume := by
          rw [lintegral_indicator measurableSet_closedBall, lintegral_const,
            Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ x₀, piVol d m (Prod.mk x₀ ⁻¹' s) ∂volume := lintegral_mono hlow
  · have hupp : ∀ x₀ : Space d,
        piVol d m (Prod.mk x₀ ⁻¹' s) ≤
          (closedBall (0 : Space d) r).indicator (fun _ => piVol d m (anchoredSet d m)) x₀ := by
      intro x₀
      by_cases hx₀ : x₀ ∈ closedBall (0 : Space d) r
      · rw [indicator_of_mem hx₀, ← hshift x₀]
        refine measure_mono ?_
        intro y hy
        simp only [s, mem_preimage, configurations, mem_ofPred_eq] at hy
        rcases hy with ⟨_, c, hxc⟩
        simp only [mem_preimage, mem_ofPred_eq, anchoredSet]
        refine ⟨c - x₀, ?_, ?_⟩
        · have h0 := hxc 0
          rw [he0] at h0
          rw [← norm_neg]; simpa [neg_sub] using h0
        · intro j
          have hj := hxc j.succ
          rw [hes] at hj
          have : (y j - x₀) - (c - x₀) = y j - c := by abel
          rw [this]; exact hj
      · rw [indicator_of_notMem hx₀]
        have hempty : Prod.mk x₀ ⁻¹' s = ∅ := by
          ext y
          simp only [mem_preimage, s, configurations, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hx, _⟩
          have h0 := hx 0
          rw [he0] at h0
          exact hx₀ (by simpa [mem_closedBall_zero_iff] using h0)
        rw [hempty, measure_empty]
    calc ∫⁻ x₀, piVol d m (Prod.mk x₀ ⁻¹' s) ∂volume
        ≤ ∫⁻ x₀, (closedBall (0 : Space d) r).indicator
            (fun _ => piVol d m (anchoredSet d m)) x₀ ∂volume := lintegral_mono hupp
      _ = volume (closedBall (0 : Space d) r) * piVol d m (anchoredSet d m) := by
          rw [lintegral_indicator measurableSet_closedBall, lintegral_const,
            Measure.restrict_apply_univ, mul_comm]

private lemma ratio_bounds {d : ℕ} (hd : 0 < d) (m : ℕ) {r : ℝ} (hr : 2 < r) :
    (1 - 2 / r) ^ d * (Ival d m / (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d)) ≤
      ratio d (m + 1) r ∧
    ratio d (m + 1) r ≤
      Ival d m / (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d) := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 ≤ r - 2 := by linarith
  have hk : 0 < kappa d := kappa_pos hd
  have hb := configurations_measure_bounds d m hr.le
  have hI_lt : piVol d m (anchoredSet d m) ≠ ⊤ := (anchoredSet_measure_lt_top d m).ne
  have hvol_r_lt : volume (closedBall (0 : Space d) r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hcfg_lt : piVol d (m + 1) (configurations d (m + 1) r) ≠ ⊤ :=
    (lt_of_le_of_lt hb.2 (ENNReal.mul_lt_top hvol_r_lt.lt_top hI_lt.lt_top)).ne
  have hlow_real :
      (volume (closedBall (0 : Space d) (r - 2))).toReal * Ival d m ≤
        (piVol d (m + 1) (configurations d (m + 1) r)).toReal := by
    rw [Ival, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono hcfg_lt hb.1
  have hupp_real :
      (piVol d (m + 1) (configurations d (m + 1) r)).toReal ≤
        (volume (closedBall (0 : Space d) r)).toReal * Ival d m := by
    rw [Ival, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hvol_r_lt hI_lt) hb.2
  rw [volume_closedBall_toReal hd (r - 2) hr2] at hlow_real
  rw [volume_closedBall_toReal hd r hr0.le] at hupp_real
  have hden_pos : 0 < r ^ d * kappa d * (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d) := by positivity
  have hratio : ratio d (m + 1) r =
      (piVol d (m + 1) (configurations d (m + 1) r)).toReal /
        (r ^ d * kappa d * (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d)) := by
    unfold ratio
    rw [volume_closedBall_toReal hd r hr0.le]
    change _ / (_ * kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d) = _
    ring
  rw [hratio]
  have h1m : (r - 2) ^ d / r ^ d = (1 - 2 / r) ^ d := by
    rw [← div_pow]; congr 1; field_simp
  constructor
  · calc (1 - 2 / r) ^ d * (Ival d m / (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d))
        = ((r - 2) ^ d * kappa d * Ival d m) /
            (r ^ d * kappa d * (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d)) := by
          rw [← h1m]
          have hkd : kappa d ≠ 0 := hk.ne'
          have hrd : r ^ d ≠ 0 := (pow_pos hr0 d).ne'
          field_simp
      _ ≤ (piVol d (m + 1) (configurations d (m + 1) r)).toReal /
            (r ^ d * kappa d * (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d)) :=
          div_le_div_of_nonneg_right hlow_real hden_pos.le
  · calc (piVol d (m + 1) (configurations d (m + 1) r)).toReal /
            (r ^ d * kappa d * (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d))
        ≤ (r ^ d * kappa d * Ival d m) /
            (r ^ d * kappa d * (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d)) :=
          div_le_div_of_nonneg_right hupp_real hden_pos.le
      _ = Ival d m / (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d) := by
          have hkd : kappa d ≠ 0 := hk.ne'
          have hrd : r ^ d ≠ 0 := (pow_pos hr0 d).ne'
          field_simp

/-! ### Section 2: Gram matrix and circumcenter algebra, continuity, homogeneity -/

private lemma gramMat_mulVec_dot {d k : ℕ} (y : Fin k → Space d) (a : Fin k → ℝ) :
    dotProduct a ((gramMat y).mulVec a) = ‖∑ i : Fin k, a i • y i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [dotProduct, Matrix.mulVec, gramMat, Matrix.of_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  congr 1; ext i; congr 1; ext j
  rw [real_inner_comm (y i) (y j)]; ring

private lemma gramMat_det_ne_zero_iff {d k : ℕ} (y : Fin k → Space d) :
    (gramMat y).det ≠ 0 ↔ LinearIndependent ℝ y := by
  constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hmul : (gramMat y).mulVec a = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
      have : ∑ j : Fin k, ⟪y i, y j⟫ * a j = ⟪y i, ∑ j : Fin k, a j • y j⟫ := by
        rw [inner_sum]
        congr 1; ext j; rw [inner_smul_right, mul_comm]
      rw [this, ha, inner_zero_right]
    have hunit : IsUnit (gramMat y).det := isUnit_iff_ne_zero.mpr hdet
    have ha0 : a = 0 := by
      have := congrArg ((gramMat y)⁻¹.mulVec) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    intro i; exact congrFun ha0 i
  · intro hli hdet
    obtain ⟨a, ha0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hnorm : ‖∑ i : Fin k, a i • y i‖ ^ 2 = 0 := by
      rw [← gramMat_mulVec_dot, hmul, dotProduct_zero]
    have hsum : ∑ i : Fin k, a i • y i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    apply ha0
    ext i
    exact (Fintype.linearIndependent_iff.mp hli a hsum) i

private lemma gramMat_inner_circumCenter {d k : ℕ} {y : Fin k → Space d}
    (hdet : (gramMat y).det ≠ 0) (i : Fin k) :
    ⟪y i, circumCenter y⟫ = (1 / 2 : ℝ) * ‖y i‖ ^ 2 := by
  have h1 : ⟪y i, circumCenter y⟫ = ((gramMat y).mulVec (circumAlpha y)) i := by
    unfold circumCenter
    rw [inner_sum]
    simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, inner_smul_right]
    congr 1; ext j; ring
  rw [h1, circumAlpha, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  rfl

private lemma norm_sub_circumCenter_eq {d k : ℕ} {y : Fin k → Space d}
    (hdet : (gramMat y).det ≠ 0) (i : Fin k) :
    ‖y i - circumCenter y‖ = circumRadius y := by
  have hsq : ‖y i - circumCenter y‖ ^ 2 = ‖circumCenter y‖ ^ 2 := by
    rw [norm_sub_sq_real, gramMat_inner_circumCenter hdet i]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma circumCenter_unique {d k : ℕ} {y : Fin k → Space d}
    (hdet : (gramMat y).det ≠ 0) {a : Fin k → ℝ}
    (heq : ∀ i, ‖y i - ∑ j, a j • y j‖ = ‖∑ j, a j • y j‖) :
    a = circumAlpha y := by
  have hmul : (gramMat y).mulVec a = halfNormSq y := by
    ext i
    have hsq := congrArg (fun t : ℝ => t ^ 2) (heq i)
    rw [norm_sub_sq_real] at hsq
    have hdot : ⟪y i, ∑ j, a j • y j⟫ = (1 / 2 : ℝ) * ‖y i‖ ^ 2 := by linarith
    simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, halfNormSq]
    rw [← hdot, inner_sum]
    congr 1; ext j; rw [inner_smul_right, mul_comm]
  unfold circumAlpha
  rw [← hmul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

private lemma circumRadius_pos_of_det {d k : ℕ} (hk : 0 < k) {y : Fin k → Space d}
    (hdet : (gramMat y).det ≠ 0) : 0 < circumRadius y := by
  have hli := (gramMat_det_ne_zero_iff y).mp hdet
  have hy0 : y ⟨0, hk⟩ ≠ 0 := hli.ne_zero ⟨0, hk⟩
  by_contra h
  have hr0 : circumRadius y = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
  have hc0 : circumCenter y = 0 := norm_eq_zero.mp hr0
  have h0 := norm_sub_circumCenter_eq hdet ⟨0, hk⟩
  rw [hc0, sub_zero, hr0] at h0
  exact hy0 (norm_eq_zero.mp h0)

private lemma gramMat_smul {d k : ℕ} (r : ℝ) (y : Fin k → Space d) :
    gramMat (r • y) = (r ^ 2) • gramMat y := by
  ext i j
  simp only [gramMat, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

private lemma matrix_inv_smul_real {k : ℕ} {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin k) (Fin k) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : A.det = 0
  · have hcA : (c • A).det = 0 := by rw [Matrix.det_smul, hA, mul_zero]
    simp [Matrix.inv_def, hcA, hA]
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)

private lemma circumAlpha_smul {d k : ℕ} {r : ℝ} (hr : r ≠ 0) (y : Fin k → Space d) :
    circumAlpha (r • y) = circumAlpha y := by
  unfold circumAlpha
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  have hinv : (gramMat (r • y))⁻¹ = (r ^ 2)⁻¹ • (gramMat y)⁻¹ := by
    rw [gramMat_smul, matrix_inv_smul_real hr2]
  have hb : halfNormSq (r • y) = (r ^ 2) • halfNormSq y := by
    ext i
    simp only [halfNormSq, Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  rw [hinv, hb]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  field_simp

private lemma circumAlpha0_smul {d k : ℕ} {r : ℝ} (hr : r ≠ 0) (y : Fin k → Space d) :
    circumAlpha0 (r • y) = circumAlpha0 y := by
  simp only [circumAlpha0, circumAlpha_smul hr]

private lemma circumCenter_smul {d k : ℕ} {r : ℝ} (hr : r ≠ 0) (y : Fin k → Space d) :
    circumCenter (r • y) = r • circumCenter y := by
  unfold circumCenter
  rw [circumAlpha_smul hr, Finset.smul_sum]
  congr 1; ext i
  simp only [Pi.smul_apply]
  rw [smul_comm]

private lemma circumRadius_smul {d k : ℕ} {r : ℝ} (hr : 0 < r) (y : Fin k → Space d) :
    circumRadius (r • y) = r * circumRadius y := by
  unfold circumRadius
  rw [circumCenter_smul hr.ne', norm_smul, Real.norm_of_nonneg hr.le]

private lemma continuous_gramMat (d k : ℕ) :
    Continuous (fun y : Fin k → Space d => gramMat y) := by
  refine continuous_pi (fun i => continuous_pi (fun j => ?_))
  have hi : Continuous (fun y : Fin k → Space d => y i) := continuous_apply i
  have hj : Continuous (fun y : Fin k → Space d => y j) := continuous_apply j
  exact hi.inner hj

private lemma continuous_gramDet (d k : ℕ) :
    Continuous (fun y : Fin k → Space d => (gramMat y).det) :=
  (continuous_gramMat d k).matrix_det

private lemma continuousOn_circumAlpha (d k : ℕ) :
    ContinuousOn (fun y : Fin k → Space d => circumAlpha y)
      {y | (gramMat y).det ≠ 0} := by
  have hinv : ContinuousOn (fun y : Fin k → Space d => (gramMat y)⁻¹)
      {y | (gramMat y).det ≠ 0} := by
    have hcongr : EqOn (fun y : Fin k → Space d => (gramMat y)⁻¹)
        (fun y : Fin k → Space d => ((gramMat y).det)⁻¹ • (gramMat y).adjugate)
        {y | (gramMat y).det ≠ 0} := by
      intro y _
      dsimp only
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ContinuousOn.congr ?_ hcongr
    exact ((continuous_gramDet d k).continuousOn.inv₀ (fun y hy => hy)).smul
      ((continuous_gramMat d k).matrix_adjugate.continuousOn)
  have hb : Continuous (fun y : Fin k → Space d => halfNormSq y) := by
    refine continuous_pi (fun i => ?_)
    exact continuous_const.mul ((continuous_norm.comp (continuous_apply i)).pow 2)
  refine continuousOn_pi.mpr (fun i => ?_)
  have : ∀ y : Fin k → Space d, circumAlpha y i =
      ∑ j : Fin k, (gramMat y)⁻¹ i j * halfNormSq y j := fun _ => rfl
  simp_rw [this]
  exact continuousOn_finsetSum _ (fun j _ =>
    (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hinv).mul
      (((continuous_apply j).comp hb).continuousOn))

private lemma continuousOn_circumCenter (d k : ℕ) :
    ContinuousOn (fun y : Fin k → Space d => circumCenter y)
      {y | (gramMat y).det ≠ 0} := by
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  exact ((continuous_apply i).comp_continuousOn (continuousOn_circumAlpha d k)).smul
    (continuous_apply i).continuousOn

private lemma continuousOn_circumRadius (d k : ℕ) :
    ContinuousOn (fun y : Fin k → Space d => circumRadius y)
      {y | (gramMat y).det ≠ 0} :=
  continuous_norm.comp_continuousOn (continuousOn_circumCenter d k)

private lemma measurableSet_inter_of_continuousOn_le {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] {U : Set α} (hU : IsOpen U) {f g : α → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    MeasurableSet (U ∩ {y | f y ≤ g y}) := by
  have hcl : IsClosed {p : U | f p.1 ≤ g p.1} := isClosed_le hf.domRestrict hg.domRestrict
  have heq : U ∩ {y | f y ≤ g y} = Subtype.val '' {p : U | f p.1 ≤ g p.1} := by
    ext y
    constructor
    · rintro ⟨hyU, hfg⟩; exact ⟨⟨y, hyU⟩, hfg, rfl⟩
    · rintro ⟨⟨z, hzU⟩, hfg, rfl⟩; exact ⟨hzU, hfg⟩
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr
    hcl.measurableSet

private lemma measurableSet_simplexSet (d k : ℕ) : MeasurableSet (simplexSet d k) := by
  let U : Set (Fin k → Space d) := {y | (gramMat y).det ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (continuous_gramDet d k)
  have h1 : ∀ i : Fin k, MeasurableSet (U ∩ {y | 0 ≤ circumAlpha y i}) := fun i =>
    measurableSet_inter_of_continuousOn_le hU continuousOn_const
      ((continuous_apply i).comp_continuousOn (continuousOn_circumAlpha d k))
  have h2 : MeasurableSet (U ∩ {y | 0 ≤ circumAlpha0 y}) :=
    measurableSet_inter_of_continuousOn_le hU continuousOn_const
      (continuousOn_const.sub (continuousOn_finsetSum _ (fun i _ =>
        (continuous_apply i).comp_continuousOn (continuousOn_circumAlpha d k))))
  have h3 : MeasurableSet (U ∩ {y | circumRadius y ≤ 1}) :=
    measurableSet_inter_of_continuousOn_le hU (continuousOn_circumRadius d k) continuousOn_const
  have hEq : simplexSet d k =
      (U ∩ {y | 0 ≤ circumAlpha0 y}) ∩ (U ∩ {y | circumRadius y ≤ 1}) ∩
        ⋂ i : Fin k, (U ∩ {y | 0 ≤ circumAlpha y i}) := by
    ext y
    simp only [simplexSet, U, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hd, ha, ha0, hr⟩; exact ⟨⟨⟨hd, ha0⟩, ⟨hd, hr⟩⟩, fun i => ⟨hd, ha i⟩⟩
    · rintro ⟨⟨⟨hd, ha0⟩, ⟨_, hr⟩⟩, ha⟩; exact ⟨hd, fun i => (ha i).2, ha0, hr⟩
  rw [hEq]
  exact (h2.inter h3).inter (MeasurableSet.iInter h1)

private lemma measurable_circumRadius_indicator (d k : ℕ) :
    Measurable (fun y : Fin k → Space d =>
      if (gramMat y).det ≠ 0 then circumRadius y else 0) := by
  let U : Set (Fin k → Space d) := {y | (gramMat y).det ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (continuous_gramDet d k)
  have hc : ContinuousOn (fun y : Fin k → Space d => circumRadius y) U :=
    continuousOn_circumRadius d k
  intro s hs
  have him : MeasurableSet (Subtype.val '' ((fun p : U => circumRadius p.1) ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr
      (hc.domRestrict.measurable hs)
  by_cases h0s : (0 : ℝ) ∈ s
  · have hpre : (fun y : Fin k → Space d => if (gramMat y).det ≠ 0 then circumRadius y else 0) ⁻¹' s =
        (Subtype.val '' ((fun p : U => circumRadius p.1) ⁻¹' s)) ∪ Uᶜ := by
      ext y
      by_cases hy : y ∈ U
      · have hdy : (gramMat y).det ≠ 0 := hy
        simp only [mem_preimage, mem_union, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, mem_compl_iff, if_pos hdy]
        exact ⟨fun hys => Or.inl ⟨hy, hys⟩, fun h => h.elim (fun h1 => h1.2) (fun h2 => absurd hy h2)⟩
      · have hdy : ¬ (gramMat y).det ≠ 0 := hy
        simp only [mem_preimage, mem_union, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, mem_compl_iff, if_neg hdy]
        exact ⟨fun _ => Or.inr hy, fun _ => h0s⟩
    rw [hpre]
    exact him.union hU.measurableSet.compl
  · have hpre : (fun y : Fin k → Space d => if (gramMat y).det ≠ 0 then circumRadius y else 0) ⁻¹' s =
        Subtype.val '' ((fun p : U => circumRadius p.1) ⁻¹' s) := by
      ext y
      by_cases hy : y ∈ U
      · have hdy : (gramMat y).det ≠ 0 := hy
        simp only [mem_preimage, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, if_pos hdy]
        exact ⟨fun hys => ⟨hy, hys⟩, fun h => h.2⟩
      · have hdy : ¬ (gramMat y).det ≠ 0 := hy
        simp only [mem_preimage, mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, if_neg hdy]
        exact ⟨fun h => absurd h h0s, fun h => absurd h.1 hy⟩
    rw [hpre]
    exact him

/-! ### Section 3: Minimum enclosing ball and Caratheodory decomposition -/

private lemma exists_unique_meb {d m : ℕ} (x : Fin (m + 1) → Space d) :
    ∃! c : Space d, ∀ c' : Space d,
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c‖) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖) := by
  let f : Space d → ℝ := fun c => Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c‖)
  have hf_cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr (fun c => ?_)
    refine Metric.continuousAt_iff.mpr (fun ε hε => ⟨ε, hε, fun c' hc' => ?_⟩)
    have h1 : ∀ a b : Space d, f a ≤ f b + ‖a - b‖ := by
      intro a b
      rw [Finset.sup'_le_iff]
      intro i _
      have htri : ‖x i - a‖ ≤ ‖x i - b‖ + ‖a - b‖ := by
        calc ‖x i - a‖ = ‖(x i - b) + (b - a)‖ := by abel_nf
          _ ≤ ‖x i - b‖ + ‖b - a‖ := norm_add_le _ _
          _ = ‖x i - b‖ + ‖a - b‖ := by rw [norm_sub_rev b a]
      have hle : ‖x i - b‖ ≤ f b := Finset.le_sup' (fun j => ‖x j - b‖) (Finset.mem_univ i)
      linarith
    rw [Real.dist_eq, abs_lt]
    rw [dist_eq_norm] at hc'
    constructor
    · have := h1 c c'; rw [norm_sub_rev] at this; linarith
    · have := h1 c' c; linarith
  have hK : IsCompact (closedBall (0 : Space d) (2 * f 0 + ‖x 0‖)) := isCompact_closedBall 0 _
  have hf0_nn : 0 ≤ f 0 := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun j => ‖x j - 0‖) (Finset.mem_univ 0))
  have h0K : (0 : Space d) ∈ closedBall (0 : Space d) (2 * f 0 + ‖x 0‖) := by
    simp only [mem_closedBall_zero_iff, norm_zero]
    linarith [norm_nonneg (x 0)]
  obtain ⟨c, _, hcmin⟩ := hK.exists_isMinOn ⟨0, h0K⟩ hf_cont.continuousOn
  have hc_global : ∀ c' : Space d, f c ≤ f c' := by
    intro c'
    by_cases hmem : c' ∈ closedBall (0 : Space d) (2 * f 0 + ‖x 0‖)
    · exact hcmin hmem
    · have hc'norm : 2 * f 0 + ‖x 0‖ < ‖c'‖ := by
        simpa [mem_closedBall_zero_iff, not_le] using hmem
      have hfc0 : f c ≤ f 0 := hcmin h0K
      have hfc' : ‖c'‖ - ‖x 0‖ ≤ f c' := by
        have hle := Finset.le_sup' (fun j => ‖x j - c'‖) (Finset.mem_univ 0)
        have htri : ‖c'‖ - ‖x 0‖ ≤ ‖x 0 - c'‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le c' (x 0)
        linarith
      linarith
  refine ⟨c, hc_global, ?_⟩
  intro c₁ hc₁
  by_contra hne_c
  have hR : f c₁ = f c := le_antisymm (hc₁ c) (hc_global c₁)
  let mid : Space d := (1 / 2 : ℝ) • (c₁ + c)
  have hdiff_pos : 0 < ‖c₁ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_c)
  have hstrict : f mid < f c₁ := by
    rw [Finset.sup'_lt_iff]
    intro i _
    have hi1 : ‖x i - c₁‖ ≤ f c₁ := Finset.le_sup' (fun j => ‖x j - c₁‖) (Finset.mem_univ i)
    have hi2 : ‖x i - c‖ ≤ f c₁ := by
      rw [hR]; exact Finset.le_sup' (fun j => ‖x j - c‖) (Finset.mem_univ i)
    have hpar := parallelogram_law_with_norm ℝ (x i - c₁) (x i - c)
    have hsum : (x i - c₁) + (x i - c) = (2 : ℝ) • (x i - mid) := by
      ext k; simp [mid]; ring
    have hsub : (x i - c₁) - (x i - c) = -(c₁ - c) := by abel
    rw [hsum, hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_neg] at hpar
    have hsq : 4 * ‖x i - mid‖ ^ 2 < 4 * (f c₁) ^ 2 := by
      have h1sq : ‖x i - c₁‖ ^ 2 ≤ (f c₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi1 2
      have h2sq : ‖x i - c‖ ^ 2 ≤ (f c₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi2 2
      have hd2 : 0 < ‖c₁ - c‖ ^ 2 := sq_pos_of_pos hdiff_pos
      nlinarith
    have hf1_nn : 0 ≤ f c₁ := le_trans (norm_nonneg _) hi1
    nlinarith [norm_nonneg (x i - mid)]
  exact not_lt.mpr (hc₁ mid) hstrict

private lemma meb_center_mem_convexHull {d m : ℕ} (x : Fin (m + 1) → Space d) (c : Space d)
    (hc : ∀ c' : Space d,
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c‖) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖)) :
    let R := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c‖)
    c ∈ convexHull ℝ {p : Space d | ∃ i : Fin (m + 1), ‖x i - c‖ = R ∧ p = x i} := by
  intro R
  let S : Set (Space d) := {p : Space d | ∃ i : Fin (m + 1), ‖x i - c‖ = R ∧ p = x i}
  have hS_fin : S.Finite := by
    refine (Set.finite_range x).subset ?_
    rintro p ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have hK_cl : IsClosed (convexHull ℝ S) := (Set.Finite.isCompact_convexHull ℝ hS_fin).isClosed
  by_contra hnot
  obtain ⟨L, u, hLu, hLsep⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hK_cl hnot
  let v : Space d := (InnerProductSpace.toDual ℝ (Space d)).symm L
  have hv_eq : ∀ z : Space d, ⟪v, z⟫ = L z := fun z => by simp [v]
  have hpos_bdry : ∀ i : Fin (m + 1), ‖x i - c‖ = R → 0 < ⟪x i - c, v⟫ := by
    intro i hi
    have hxi : x i ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨i, hi, rfl⟩
    have hlt : L c < L (x i) := lt_trans hLu (hLsep (x i) hxi)
    rw [real_inner_comm, hv_eq, map_sub]
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => ‖x i - c‖)
    have := hpos_bdry i0 hi0.symm
    rw [hv0, inner_zero_right] at this
    exact lt_irrefl 0 this
  have hB : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin (m + 1), ‖x i - (c + t • v)‖ < R := by
    have hex_i : ∀ i : Fin (m + 1), ∃ tᵢ : ℝ, 0 < tᵢ ∧ ∀ t, 0 < t → t ≤ tᵢ →
        ‖x i - (c + t • v)‖ < R := by
      intro i
      have hle : ‖x i - c‖ ≤ R := Finset.le_sup' (fun j => ‖x j - c‖) (Finset.mem_univ i)
      by_cases heq : ‖x i - c‖ = R
      · have hip := hpos_bdry i heq
        refine ⟨⟪x i - c, v⟫ / ‖v‖ ^ 2, by positivity, fun t ht htle => ?_⟩
        have hsq : ‖x i - (c + t • v)‖ ^ 2 < R ^ 2 := by
          have : x i - (c + t • v) = (x i - c) - t • v := by abel
          rw [this, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, inner_smul_right, heq]
          have hmul : t * ‖v‖ ^ 2 ≤ ⟪x i - c, v⟫ := by
            have := mul_le_mul_of_nonneg_right htle (sq_nonneg ‖v‖)
            rwa [div_mul_cancel₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hv_ne)).ne'] at this
          nlinarith
        have hRnn : 0 ≤ R := le_trans (norm_nonneg _) hle
        nlinarith [norm_nonneg (x i - (c + t • v))]
      · have hlt : ‖x i - c‖ < R := lt_of_le_of_ne hle heq
        refine ⟨(R - ‖x i - c‖) / (2 * ‖v‖), by positivity, fun t ht htle => ?_⟩
        have : x i - (c + t • v) = (x i - c) - t • v := by abel
        rw [this]
        have htv : t * ‖v‖ ≤ (R - ‖x i - c‖) / 2 := by
          have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
          have := mul_le_mul_of_nonneg_right htle hvpos.le
          have hEq : (R - ‖x i - c‖) / (2 * ‖v‖) * ‖v‖ = (R - ‖x i - c‖) / 2 := by
            field_simp
          linarith
        calc ‖(x i - c) - t • v‖ ≤ ‖x i - c‖ + ‖t • v‖ := norm_sub_le _ _
          _ = ‖x i - c‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
          _ ≤ ‖x i - c‖ + (R - ‖x i - c‖) / 2 := by linarith
          _ < R := by linarith
    choose ts hts_pos hts_lt using hex_i
    let t0 : ℝ := Finset.univ.inf' Finset.univ_nonempty ts
    refine ⟨t0, (Finset.lt_inf'_iff _).mpr (fun i _ => hts_pos i), fun i => ?_⟩
    exact hts_lt i t0 ((Finset.lt_inf'_iff _).mpr (fun j _ => hts_pos j))
      (Finset.inf'_le ts (Finset.mem_univ i))
  obtain ⟨t, _, ht⟩ := hB
  have hlt : Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - (c + t • v)‖) < R :=
    (Finset.sup'_lt_iff _).mpr (fun i _ => ht i)
  exact not_lt.mpr (hc (c + t • v)) hlt

private lemma eq_meb_of_mem_convexHull {d m : ℕ} (x : Fin (m + 1) → Space d)
    (T : Finset (Fin (m + 1))) (c : Space d) (R : ℝ)
    (_hR : 0 ≤ R)
    (hT_eq : ∀ i ∈ T, ‖x i - c‖ = R)
    (h_le : ∀ i : Fin (m + 1), ‖x i - c‖ ≤ R)
    (hc_conv : c ∈ convexHull ℝ (x '' (T : Set (Fin (m + 1))))) :
    ∀ c' : Space d,
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c‖) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖) := by
  intro c'
  rw [Finset.sup'_le_iff]
  intro j _
  have hR_le : R ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖) := by
    rw [mem_convexHull_iff_exists_fintype] at hc_conv
    rcases hc_conv with ⟨ι, _, w, p, hw0, hw1, hp, hsum⟩
    have hcomb : ∑ k : ι, w k • (p k - c) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hsum, sub_self]
    have hsq_sum : ∑ k : ι, w k * ‖p k - c'‖ ^ 2 = R ^ 2 + ‖c - c'‖ ^ 2 := by
      have hpR : ∀ k : ι, ‖p k - c‖ = R := by
        intro k
        rcases hp k with ⟨i, hi, hi_eq⟩
        rw [← hi_eq]
        exact hT_eq i hi
      have hterm : ∀ k : ι, w k * ‖p k - c'‖ ^ 2 =
          w k * R ^ 2 + 2 * ⟪w k • (p k - c), c - c'⟫ + w k * ‖c - c'‖ ^ 2 := by
        intro k
        have : p k - c' = (p k - c) + (c - c') := by abel
        rw [this, norm_add_sq_real, hpR k, inner_smul_left, RCLike.conj_to_real]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        ← sum_inner, hcomb, inner_zero_left, mul_zero, add_zero, hw1, one_mul]
    have hM_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖) :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun i => ‖x i - c'‖) (Finset.mem_univ 0))
    have hle_sum : ∑ k : ι, w k * ‖p k - c'‖ ^ 2 ≤
        (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖)) ^ 2 := by
      calc ∑ k : ι, w k * ‖p k - c'‖ ^ 2
          ≤ ∑ k : ι, w k * (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖)) ^ 2 := by
            refine Finset.sum_le_sum (fun k _ => ?_)
            rcases hp k with ⟨i, _, hi_eq⟩
            rw [← hi_eq]
            refine mul_le_mul_of_nonneg_left ?_ (hw0 k)
            exact pow_le_pow_left₀ (norm_nonneg _)
              (Finset.le_sup' (fun l => ‖x l - c'‖) (Finset.mem_univ i)) 2
        _ = (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖)) ^ 2 := by
            rw [← Finset.sum_mul, hw1, one_mul]
    have hRsq : R ^ 2 ≤ (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖)) ^ 2 := by
      nlinarith [sq_nonneg ‖c - c'‖]
    nlinarith [sq_nonneg (R - Finset.univ.sup' Finset.univ_nonempty (fun i => ‖x i - c'‖))]
  exact le_trans (h_le j) hR_le

private lemma subCenter_dist_eq {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card)
    {y : Fin m → Space d} (hdet : (gramMat (relVecs T hT y)).det ≠ 0)
    {i : Fin (m + 1)} (hi : i ∈ T) :
    ‖fullPts y i - subCenter T hT y‖ = subRadius T hT y := by
  let t₀ := T.min' (Finset.card_pos.mp (by omega))
  by_cases hit : i = t₀
  · subst hit
    unfold subCenter subRadius
    have : fullPts y t₀ - (fullPts y t₀ + circumCenter (relVecs T hT y)) =
        -circumCenter (relVecs T hT y) := by abel
    rw [this, norm_neg]; rfl
  · have hiS : i ∈ T.erase t₀ := Finset.mem_erase.mpr ⟨hit, hi⟩
    let k : Fin (T.card - 1) := (relEquiv T hT).symm ⟨i, hiS⟩
    have hk_eq : (relEquiv T hT k).1 = i := by simp [k]
    have hrel : relVecs T hT y k = fullPts y i - fullPts y t₀ := by
      dsimp only [relVecs]; rw [hk_eq]
    have hsub : fullPts y i - subCenter T hT y = relVecs T hT y k - circumCenter (relVecs T hT y) := by
      rw [hrel]; unfold subCenter; abel
    rw [hsub]
    exact norm_sub_circumCenter_eq hdet k

private lemma subCenter_mem_convexHull {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card)
    {y : Fin m → Space d} (hS : relVecs T hT y ∈ simplexSet d (T.card - 1)) :
    subCenter T hT y ∈ convexHull ℝ (fullPts y '' (T : Set (Fin (m + 1)))) := by
  rcases hS with ⟨_, hα, hα0, _⟩
  let t₀ := T.min' (Finset.card_pos.mp (by omega))
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨Option (Fin (T.card - 1)), inferInstance,
    fun o => Option.casesOn o (circumAlpha0 (relVecs T hT y)) (circumAlpha (relVecs T hT y)),
    fun o => Option.casesOn o (fullPts y t₀) (fun i => fullPts y (relEquiv T hT i).1),
    ?_, ?_, ?_, ?_⟩
  · intro o; cases o with
    | none => exact hα0
    | some i => exact hα i
  · rw [Fintype.sum_option]
    dsimp only [circumAlpha0]
    ring
  · intro o; cases o with
    | none => exact ⟨t₀, Finset.min'_mem T _, rfl⟩
    | some i => exact ⟨(relEquiv T hT i).1, Finset.mem_of_mem_erase (relEquiv T hT i).2, rfl⟩
  · rw [Fintype.sum_option]
    unfold subCenter circumCenter
    dsimp only [circumAlpha0, relVecs]
    simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul, Finset.sum_smul]
    abel

private lemma pieceSet_disjoint {d m : ℕ}
    {T₁ T₂ : Finset (Fin (m + 1))} (hT₁ : 2 ≤ T₁.card) (hT₂ : 2 ≤ T₂.card)
    (hne : T₁ ≠ T₂) :
    Disjoint (pieceSet (d := d) T₁ hT₁) (pieceSet (d := d) T₂ hT₂) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases hy₁ with ⟨hS₁, hlt₁⟩
  rcases hy₂ with ⟨hS₂, hlt₂⟩
  have hmin₁ := eq_meb_of_mem_convexHull (fullPts y) T₁ (subCenter T₁ hT₁ y) (subRadius T₁ hT₁ y)
    (norm_nonneg _)
    (fun i hi => subCenter_dist_eq T₁ hT₁ hS₁.1 hi)
    (fun i => by
      by_cases hi : i ∈ T₁
      · exact (subCenter_dist_eq T₁ hT₁ hS₁.1 hi).le
      · exact (hlt₁ i hi).le)
    (subCenter_mem_convexHull T₁ hT₁ hS₁)
  have hmin₂ := eq_meb_of_mem_convexHull (fullPts y) T₂ (subCenter T₂ hT₂ y) (subRadius T₂ hT₂ y)
    (norm_nonneg _)
    (fun i hi => subCenter_dist_eq T₂ hT₂ hS₂.1 hi)
    (fun i => by
      by_cases hi : i ∈ T₂
      · exact (subCenter_dist_eq T₂ hT₂ hS₂.1 hi).le
      · exact (hlt₂ i hi).le)
    (subCenter_mem_convexHull T₂ hT₂ hS₂)
  obtain ⟨c, _, huniq⟩ := exists_unique_meb (fullPts y)
  have hcEq : subCenter T₁ hT₁ y = subCenter T₂ hT₂ y :=
    (huniq _ hmin₁).trans (huniq _ hmin₂).symm
  have hR₁ : subRadius T₁ hT₁ y =
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖fullPts y i - subCenter T₁ hT₁ y‖) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨t₀, ht₀⟩ : T₁.Nonempty := Finset.card_pos.mp (by omega)
      rw [← subCenter_dist_eq T₁ hT₁ hS₁.1 ht₀]
      exact Finset.le_sup' (fun i => ‖fullPts y i - subCenter T₁ hT₁ y‖) (Finset.mem_univ t₀)
    · rw [Finset.sup'_le_iff]
      intro i _
      by_cases hi : i ∈ T₁
      · exact (subCenter_dist_eq T₁ hT₁ hS₁.1 hi).le
      · exact (hlt₁ i hi).le
  have hR₂ : subRadius T₂ hT₂ y =
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖fullPts y i - subCenter T₂ hT₂ y‖) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨t₀, ht₀⟩ : T₂.Nonempty := Finset.card_pos.mp (by omega)
      rw [← subCenter_dist_eq T₂ hT₂ hS₂.1 ht₀]
      exact Finset.le_sup' (fun i => ‖fullPts y i - subCenter T₂ hT₂ y‖) (Finset.mem_univ t₀)
    · rw [Finset.sup'_le_iff]
      intro i _
      by_cases hi : i ∈ T₂
      · exact (subCenter_dist_eq T₂ hT₂ hS₂.1 hi).le
      · exact (hlt₂ i hi).le
  have hREq : subRadius T₁ hT₁ y = subRadius T₂ hT₂ y := by
    rw [hR₁, hR₂, hcEq]
  apply hne
  ext i
  constructor
  · intro hi₁
    by_contra hi₂
    have hlt := hlt₂ i hi₂
    rw [← hcEq, ← hREq, subCenter_dist_eq T₁ hT₁ hS₁.1 hi₁] at hlt
    exact lt_irrefl _ hlt
  · intro hi₂
    by_contra hi₁
    have hlt := hlt₁ i hi₁
    rw [hcEq, hREq, subCenter_dist_eq T₂ hT₂ hS₂.1 hi₂] at hlt
    exact lt_irrefl _ hlt

private lemma pieceSet_subset_anchored {d m : ℕ}
    (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) :
    pieceSet (d := d) T hT ⊆ anchoredSet d m := by
  intro y ⟨hS, hlt⟩
  refine ⟨subCenter T hT y, ?_, ?_⟩
  · have h0 : ‖fullPts y 0 - subCenter T hT y‖ ≤ subRadius T hT y := by
      by_cases hmem : (0 : Fin (m + 1)) ∈ T
      · exact (subCenter_dist_eq T hT hS.1 hmem).le
      · exact (hlt 0 hmem).le
    have h0' : ‖subCenter T hT y‖ ≤ subRadius T hT y := by
      simpa [fullPts] using h0
    exact le_trans h0' hS.2.2.2
  · intro i
    have hi : ‖fullPts y i.succ - subCenter T hT y‖ ≤ subRadius T hT y := by
      by_cases hmem : i.succ ∈ T
      · exact (subCenter_dist_eq T hT hS.1 hmem).le
      · exact (hlt i.succ hmem).le
    have hi' : ‖y i - subCenter T hT y‖ ≤ circumRadius (relVecs T hT y) := by
      simpa [fullPts, subRadius] using hi
    exact le_trans hi' hS.2.2.2

private lemma anchored_mem_piece_or_bad {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m)
    {y : Fin m → Space d} (hy : y ∈ anchoredSet d m)
    (hAff : ∀ (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card), T.card ≤ d + 1 →
      y ∉ badAff T hT)
    (hSph : ∀ (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card), T.card ≤ d + 1 →
      ∀ j : Fin (m + 1), j ∉ T → y ∉ badSph T hT j) :
    ∃ (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card), T.card ≤ d + 1 ∧ y ∈ pieceSet T hT := by
  obtain ⟨c, hcmin, _⟩ := exists_unique_meb (fullPts y)
  let R := Finset.univ.sup' Finset.univ_nonempty (fun i => ‖fullPts y i - c‖)
  have hR_le_one : R ≤ 1 := by
    rcases hy with ⟨c₀, hc₀, hyc₀⟩
    have hle := hcmin c₀
    refine le_trans hle ?_
    rw [Finset.sup'_le_iff]
    intro i _
    refine Fin.cases ?_ ?_ i
    · simpa [fullPts] using hc₀
    · intro j; simpa [fullPts] using hyc₀ j
  let Bset : Set (Space d) := {p | ∃ i : Fin (m + 1), ‖fullPts y i - c‖ = R ∧ p = fullPts y i}
  have hc_conv : c ∈ convexHull ℝ Bset := meb_center_mem_convexHull (fullPts y) c hcmin
  let F : Finset (Space d) := Caratheodory.minCardFinsetOfMemConvexHull hc_conv
  have hF_sub : (F : Set (Space d)) ⊆ Bset :=
    Caratheodory.minCardFinsetOfMemConvexHull_subseteq hc_conv
  have hF_mem : c ∈ convexHull ℝ (F : Set (Space d)) :=
    Caratheodory.mem_minCardFinsetOfMemConvexHull hc_conv
  have hF_ne : F.Nonempty := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hc_conv
  have hF_ind : AffineIndependent ℝ ((↑) : F → Space d) :=
    Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hc_conv
  have hF_card_le : F.card ≤ d + 1 := by
    have h1 := hF_ind.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : F → Space d))) ≤ d := by
      have := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : F → Space d)))
      simpa [finrank_euclideanSpace_fin] using this
    omega
  have hex_idx : ∀ p : F, ∃ i : Fin (m + 1), ‖fullPts y i - c‖ = R ∧ fullPts y i = p.1 := by
    intro p
    rcases hF_sub p.2 with ⟨i, hiR, hpi⟩
    exact ⟨i, hiR, hpi.symm⟩
  choose idx hidxR hidxEq using hex_idx
  let T : Finset (Fin (m + 1)) := Finset.univ.image idx
  have hidx_inj : Function.Injective idx := by
    intro p₁ p₂ h
    ext
    rw [← hidxEq p₁, ← hidxEq p₂, h]
  have hT_card : T.card = F.card := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe]
  have hT_le : T.card ≤ d + 1 := hT_card ▸ hF_card_le
  have hT_ge2 : 2 ≤ T.card := by
    have hpos : 1 ≤ T.card := by rw [hT_card]; exact Finset.card_pos.mpr hF_ne
    by_contra hlt2
    have hcard1 : T.card = 1 := by omega
    rw [Finset.card_eq_one] at hcard1
    rcases hcard1 with ⟨i₀, hi₀⟩
    have hF1 : F = {fullPts y i₀} := by
      ext p
      constructor
      · intro hp
        have him : idx ⟨p, hp⟩ ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [hi₀, Finset.mem_singleton] at him
        rw [Finset.mem_singleton]
        change (⟨p, hp⟩ : F).1 = fullPts y i₀
        rw [← hidxEq ⟨p, hp⟩, him]
      · intro hp
        rw [Finset.mem_singleton] at hp
        have hi0T : i₀ ∈ T := by rw [hi₀]; exact Finset.mem_singleton_self _
        rcases Finset.mem_image.mp hi0T with ⟨q, _, hq⟩
        rw [hp, ← hq, hidxEq q]; exact q.2
    rw [hF1, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at hF_mem
    have hR0 : R = 0 := by
      have hi0T : i₀ ∈ T := by rw [hi₀]; exact Finset.mem_singleton_self _
      rcases Finset.mem_image.mp hi0T with ⟨q, _, hq⟩
      have := hidxR q
      rw [hq, hF_mem, sub_self, norm_zero] at this
      exact this.symm
    let T2 : Finset (Fin (m + 1)) := {0, ⟨1, by omega⟩}
    have hT2_card : T2.card = 2 := by
      rw [Finset.card_pair]
      intro h; have := congrArg Fin.val h; simp at this
    have haff2 := hAff T2 (by omega) (by omega)
    apply haff2
    simp only [badAff, mem_ofPred_eq]
    have hall_eq : ∀ j : Fin (m + 1), fullPts y j = c := by
      intro j
      have hle : ‖fullPts y j - c‖ ≤ R := Finset.le_sup' (fun k => ‖fullPts y k - c‖) (Finset.mem_univ j)
      rw [hR0] at hle
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    have hrel0 : relVecs T2 (by omega) y = 0 := by
      ext i k
      dsimp only [relVecs]
      rw [hall_eq, hall_eq, sub_self]
      rfl
    have hli : ¬ LinearIndependent ℝ (relVecs T2 (by omega) y) := by
      intro h
      exact h.ne_zero ⟨0, by omega⟩ (congrFun hrel0 _)
    exact not_not.mp (mt (gramMat_det_ne_zero_iff _).mp hli)
  have hdet : (gramMat (relVecs T hT_ge2 y)).det ≠ 0 := hAff T hT_ge2 hT_le
  let t₀ := T.min' (Finset.card_pos.mp (by omega))
  let S := T.erase t₀
  have hF_eq_img : (F : Set (Space d)) = fullPts y '' (T : Set (Fin (m + 1))) := by
    ext p
    constructor
    · intro hp
      exact ⟨idx ⟨p, hp⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hidxEq ⟨p, hp⟩⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hi with ⟨q, _, rfl⟩
      rw [hidxEq q]; exact q.2
  rw [hF_eq_img, mem_convexHull_iff_exists_fintype] at hF_mem
  rcases hF_mem with ⟨ι, _, w, p, hw0, hw1, hp, hsum⟩
  have hpk : ∀ k : ι, ∃ i ∈ T, fullPts y i = p k := fun k => hp k
  choose pk hpkT hpkEq using hpk
  let wt : Fin (m + 1) → ℝ := fun i => ∑ k ∈ Finset.univ.filter (fun k => pk k = i), w k
  have hwt_nn : ∀ i, 0 ≤ wt i := fun i => Finset.sum_nonneg (fun k _ => hw0 k)
  have hwt_sum : ∑ i ∈ T, wt i = 1 := by
    simp only [wt]
    rw [Finset.sum_fiberwise_of_maps_to (fun k _ => hpkT k) w]
    exact hw1
  have hwt_c : ∑ i ∈ T, wt i • fullPts y i = c := by
    rw [← hsum]
    simp only [wt, Finset.sum_smul]
    have hrew : ∀ i ∈ T, ∑ k ∈ Finset.univ.filter (fun k => pk k = i), w k • fullPts y i =
        ∑ k ∈ Finset.univ.filter (fun k => pk k = i), w k • p k := by
      intro i _
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [Finset.mem_filter] at hk
      rw [← hpkEq k, hk.2]
    rw [Finset.sum_congr rfl hrew, Finset.sum_fiberwise_of_maps_to (fun k _ => hpkT k) (fun k => w k • p k)]
  let a : Fin (T.card - 1) → ℝ := fun j => wt (relEquiv T hT_ge2 j).1
  have hc_eq_sum : c - fullPts y t₀ = ∑ j : Fin (T.card - 1), a j • relVecs T hT_ge2 y j := by
    have hsplit : ∑ i ∈ T, wt i • fullPts y i =
        wt t₀ • fullPts y t₀ + ∑ i ∈ S, wt i • fullPts y i :=
      (Finset.add_sum_erase T (fun i => wt i • fullPts y i) (Finset.min'_mem T _)).symm
    have hsum1 : wt t₀ + ∑ i ∈ S, wt i = 1 :=
      (Finset.add_sum_erase T wt (Finset.min'_mem T _)) ▸ hwt_sum
    have hS_sum : ∑ j : Fin (T.card - 1), a j • relVecs T hT_ge2 y j =
        (∑ i ∈ S, wt i • fullPts y i) - (∑ i ∈ S, wt i) • fullPts y t₀ := by
      dsimp only [a, relVecs]
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      congr 1
      · rw [Equiv.sum_comp (relEquiv T hT_ge2) (fun s : S => wt s.1 • fullPts y s.1)]
        exact Finset.sum_coe_sort S (fun i => wt i • fullPts y i)
      · congr 1
        rw [Equiv.sum_comp (relEquiv T hT_ge2) (fun s : S => wt s.1)]
        exact Finset.sum_coe_sort S wt
    rw [hS_sum, ← hwt_c, hsplit]
    have hwt0 : wt t₀ = 1 - ∑ i ∈ S, wt i := by linarith
    rw [hwt0, sub_smul, one_smul]
    abel
  have hT_dist : ∀ i ∈ T, ‖fullPts y i - c‖ = R := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨q, _, rfl⟩
    exact hidxR q
  have ha_eq : a = circumAlpha (relVecs T hT_ge2 y) := by
    refine circumCenter_unique hdet (fun j => ?_)
    rw [← hc_eq_sum]
    have h1 : relVecs T hT_ge2 y j - (c - fullPts y t₀) = fullPts y (relEquiv T hT_ge2 j).1 - c := by
      dsimp only [relVecs]; abel
    rw [h1, hT_dist (relEquiv T hT_ge2 j).1 (Finset.mem_of_mem_erase (relEquiv T hT_ge2 j).2),
      norm_sub_rev, hT_dist t₀ (Finset.min'_mem T _)]
  have hc_sub : subCenter T hT_ge2 y = c := by
    unfold subCenter circumCenter
    rw [← ha_eq, ← hc_eq_sum]
    abel
  have hR_sub : subRadius T hT_ge2 y = R := by
    unfold subRadius circumRadius circumCenter
    rw [← ha_eq, ← hc_eq_sum, norm_sub_rev]
    exact hT_dist t₀ (Finset.min'_mem T _)
  have ha0_eq : circumAlpha0 (relVecs T hT_ge2 y) = wt t₀ := by
    unfold circumAlpha0
    rw [← ha_eq]
    have hsum1 : wt t₀ + ∑ i ∈ S, wt i = 1 :=
      (Finset.add_sum_erase T wt (Finset.min'_mem T _)) ▸ hwt_sum
    have hS_a : ∑ j : Fin (T.card - 1), a j = ∑ i ∈ S, wt i := by
      dsimp only [a]
      rw [Equiv.sum_comp (relEquiv T hT_ge2) (fun s : S => wt s.1)]
      exact Finset.sum_coe_sort S wt
    linarith
  refine ⟨T, hT_ge2, hT_le, ⟨hdet, ?_, ?_, ?_⟩, ?_⟩
  · intro j; rw [← ha_eq]; exact hwt_nn _
  · rw [ha0_eq]; exact hwt_nn _
  · rw [show circumRadius (relVecs T hT_ge2 y) = R from hR_sub]; exact hR_le_one
  · intro j hjT
    have hle : ‖fullPts y j - subCenter T hT_ge2 y‖ ≤ subRadius T hT_ge2 y := by
      rw [hc_sub, hR_sub]
      exact Finset.le_sup' (fun k => ‖fullPts y k - c‖) (Finset.mem_univ j)
    refine lt_of_le_of_ne hle (fun heq => hSph T hT_ge2 hT_le j hjT ⟨hdet, heq⟩)

/-! ### Section 4: Measure-zero degeneracies, piece volumes, layer-cake integral, and limit -/

private lemma continuous_fullPts_apply {d m : ℕ} (j : Fin (m + 1)) :
    Continuous (fun y : Fin m → Space d => fullPts y j) := by
  refine Fin.cases ?_ ?_ j
  · exact continuous_const
  · intro i; exact continuous_apply i

private lemma continuous_relVecs {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) :
    Continuous (fun y : Fin m → Space d => relVecs T hT y) := by
  refine continuous_pi (fun i => ?_)
  exact (continuous_fullPts_apply _).sub (continuous_fullPts_apply _)

private lemma measurableSet_pieceSet {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) :
    MeasurableSet (pieceSet (d := d) T hT) := by
  let U : Set (Fin m → Space d) := {y | (gramMat (relVecs T hT y)).det ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage ((continuous_gramDet d _).comp (continuous_relVecs T hT))
  have hS : MeasurableSet ((relVecs T hT) ⁻¹' simplexSet d (T.card - 1)) :=
    (measurableSet_simplexSet d _).preimage (continuous_relVecs T hT).measurable
  have hc_sub : ContinuousOn (fun y : Fin m → Space d => subCenter T hT y) U :=
    (continuous_fullPts_apply _).continuousOn.add
      ((continuousOn_circumCenter d _).comp (continuous_relVecs T hT).continuousOn (fun _ hy => hy))
  have hr_sub : ContinuousOn (fun y : Fin m → Space d => subRadius T hT y) U :=
    (continuousOn_circumRadius d _).comp (continuous_relVecs T hT).continuousOn (fun _ hy => hy)
  have hlt : ∀ j : Fin (m + 1),
      MeasurableSet (U ∩ {y | ‖fullPts y j - subCenter T hT y‖ < subRadius T hT y}) := by
    intro j
    have hcont : ContinuousOn (fun y : Fin m → Space d =>
        subRadius T hT y - ‖fullPts y j - subCenter T hT y‖) U :=
      hr_sub.sub (continuous_norm.comp_continuousOn ((continuous_fullPts_apply j).continuousOn.sub hc_sub))
    have hopen : IsOpen {p : U | (0 : ℝ) < subRadius T hT p.1 - ‖fullPts p.1 j - subCenter T hT p.1‖} :=
      isOpen_lt continuous_const hcont.domRestrict
    have heq : U ∩ {y | ‖fullPts y j - subCenter T hT y‖ < subRadius T hT y} =
        Subtype.val '' {p : U | (0 : ℝ) < subRadius T hT p.1 - ‖fullPts p.1 j - subCenter T hT p.1‖} := by
      ext y
      simp only [mem_inter_iff, mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨hyU, hlt⟩ => ⟨hyU, sub_pos.mpr hlt⟩, fun ⟨hyU, hpos⟩ => ⟨hyU, sub_pos.mp hpos⟩⟩
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr
      hopen.measurableSet
  have hEq : pieceSet (d := d) T hT =
      ((relVecs T hT) ⁻¹' simplexSet d (T.card - 1)) ∩
        ⋂ j ∈ (Finset.univ.filter (fun j : Fin (m + 1) => j ∉ T)),
          (U ∩ {y | ‖fullPts y j - subCenter T hT y‖ < subRadius T hT y}) := by
    ext y
    simp only [pieceSet, U, mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨hmem, hall⟩; exact ⟨hmem, fun j hj => ⟨hmem.1, hall j hj⟩⟩
    · rintro ⟨hmem, hall⟩; exact ⟨hmem, fun j hj => (hall j hj).2⟩
  rw [hEq]
  exact hS.inter (Finset.measurableSet_biInter _ (fun j _ => hlt j))

private lemma measurePreserving_shearEquiv {d m : ℕ} (T : Finset (Fin (m + 1))) (i₀ : Fin m) :
    MeasurePreserving (shearEquiv (d := d) T i₀) (piVol d m) (piVol d m) := by
  refine ⟨(shearEquiv T i₀).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (shearEquiv T i₀).measurable hs]
  cases m with
  | zero => exact Fin.elim0 i₀
  | succ m' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Space d) i₀
    have hmp : MeasurePreserving e (piVol d (m' + 1)) ((volume : Measure (Space d)).prod (piVol d m')) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => (volume : Measure (Space d))) i₀
    have hs1 : MeasurableSet (e.symm ⁻¹' (shearEquiv T i₀ ⁻¹' s)) :=
      (hs.preimage (shearEquiv T i₀).measurable).preimage e.symm.measurable
    have hs2 : MeasurableSet (e.symm ⁻¹' s) := hs.preimage e.symm.measurable
    have h1 : piVol d (m' + 1) (shearEquiv T i₀ ⁻¹' s) =
        ((volume : Measure (Space d)).prod (piVol d m')) (e.symm ⁻¹' (shearEquiv T i₀ ⁻¹' s)) := by
      rw [← hmp.measure_preimage hs1.nullMeasurableSet]
      congr 1; ext u; simp
    have h2 : piVol d (m' + 1) s =
        ((volume : Measure (Space d)).prod (piVol d m')) (e.symm ⁻¹' s) := by
      rw [← hmp.measure_preimage hs2.nullMeasurableSet]
      congr 1; ext u; simp
    rw [h1, h2, Measure.prod_apply hs1, Measure.prod_apply hs2]
    refine lintegral_congr (fun u₀ => ?_)
    let c : Fin m' → Space d := fun j => if (i₀.succAbove j).succ ∈ T then u₀ else 0
    have hpre : Prod.mk u₀ ⁻¹' (e.symm ⁻¹' (shearEquiv T i₀ ⁻¹' s)) =
        (fun u' : Fin m' → Space d => u' + c) ⁻¹' (Prod.mk u₀ ⁻¹' (e.symm ⁻¹' s)) := by
      ext u'
      simp only [mem_preimage]
      have heq : shearEquiv T i₀ (e.symm (u₀, u')) = e.symm (u₀, u' + c) := by
        funext i
        change shearMap T i₀ (Fin.insertNth (α := fun _ => Space d) i₀ u₀ u') i =
          Fin.insertNth (α := fun _ => Space d) i₀ u₀ (u' + c) i
        refine Fin.succAboveCases i₀ ?_ ?_ i
        · simp [shearMap, Fin.insertNth_apply_same]
        · intro j
          have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
          simp only [shearMap, if_neg hne, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          split_ifs with hmem
          · simp [c, hmem]
          · simp [c, hmem]
      rw [heq]
    rw [hpre]
    exact measure_preimage_add_right (piVol d m') c _

private lemma measure_not_linearIndependent {d k : ℕ} (hk : k ≤ d) :
    piVol d k {u : Fin k → Space d | ¬ LinearIndependent ℝ u} = 0 := by
  induction k with
  | zero =>
    have hempty : {u : Fin 0 → Space d | ¬ LinearIndependent ℝ u} = ∅ := by
      ext u; simp
    rw [hempty, measure_empty]
  | succ k ih =>
    have hk_lt : k < d := by omega
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space d) (0 : Fin (k + 1))
    have hmp : MeasurePreserving e (piVol d (k + 1)) ((volume : Measure (Space d)).prod (piVol d k)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure (Space d))) 0
    let S : Set (Fin (k + 1) → Space d) := {u | ¬ LinearIndependent ℝ u}
    have hS_meas : MeasurableSet S := by
      have : S = {u | (gramMat u).det = 0} := by
        ext u; simp only [S, mem_ofPred_eq]; exact not_iff_comm.mp (gramMat_det_ne_zero_iff u)
      rw [this]
      exact (isClosed_eq (continuous_gramDet d (k + 1)) continuous_const).measurableSet
    have hpre_meas : MeasurableSet (e.symm ⁻¹' S) := hS_meas.preimage e.symm.measurable
    have heq : piVol d (k + 1) S =
        ((volume : Measure (Space d)).prod (piVol d k)) (e.symm ⁻¹' S) := by
      rw [← hmp.measure_preimage hpre_meas.nullMeasurableSet]
      congr 1; ext u; simp
    rw [heq, Measure.prod_apply_symm hpre_meas]
    have hzero : ∀ᵐ u' ∂(piVol d k), volume ((fun x : Space d => (x, u')) ⁻¹' (e.symm ⁻¹' S)) = 0 := by
      have hae : ∀ᵐ u' ∂(piVol d k), LinearIndependent ℝ u' := by
        rw [ae_iff]
        simpa [not_not] using ih (by omega)
      filter_upwards [hae] with u' hu'
      let W : Submodule ℝ (Space d) := Submodule.span ℝ (Set.range u')
      have hsub : (fun x : Space d => (x, u')) ⁻¹' (e.symm ⁻¹' S) ⊆ (W : Set (Space d)) := by
        intro x hx
        simp only [mem_preimage, S, mem_ofPred_eq] at hx
        by_contra hxW
        apply hx
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have hsum : a 0 • x + ∑ j : Fin k, a j.succ • u' j = 0 := by
          rw [Fin.sum_univ_succ] at ha
          have h0 : e.symm (x, u') 0 = x := Fin.insertNth_apply_same (α := fun _ => Space d) 0 x u'
          have hs : ∀ j : Fin k, e.symm (x, u') j.succ = u' j :=
            fun j => Fin.insertNth_apply_succAbove (α := fun _ => Space d) 0 x u' j
          simpa only [h0, hs] using ha
        have ha0 : a 0 = 0 := by
          by_contra hne
          have hxmem : x ∈ W := by
            have hx_eq : x = (-(a 0)⁻¹) • ∑ j : Fin k, a j.succ • u' j := by
              have h1 : a 0 • x = -(∑ j : Fin k, a j.succ • u' j) := eq_neg_of_add_eq_zero_left hsum
              calc x = (a 0)⁻¹ • (a 0 • x) := by rw [inv_smul_smul₀ hne]
                _ = (a 0)⁻¹ • (-(∑ j : Fin k, a j.succ • u' j)) := by rw [h1]
                _ = (-(a 0)⁻¹) • ∑ j : Fin k, a j.succ • u' j := by rw [smul_neg, neg_smul]
            rw [hx_eq]
            refine W.smul_mem _ (W.sum_mem (fun j _ => W.smul_mem _ ?_))
            exact Submodule.subset_span ⟨j, rfl⟩
          exact hxW hxmem
        have ha' : ∀ j : Fin k, a j.succ = 0 := by
          rw [ha0, zero_smul, zero_add] at hsum
          exact Fintype.linearIndependent_iff.mp hu' (fun j => a j.succ) hsum
        intro i
        exact Fin.cases ha0 ha' i
      have hW_ne : W ≠ ⊤ := by
        intro htop
        have hfin : Module.finrank ℝ (Space d) ≤ k := by
          have hW_eq : W = LinearMap.range (Fintype.linearCombination ℝ u') := by
            rw [Fintype.range_linearCombination]
          have h1 : Module.finrank ℝ W ≤ k := by
            rw [hW_eq]
            calc Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ u'))
                ≤ Module.finrank ℝ (Fin k → ℝ) := LinearMap.finrank_range_le _
              _ = k := by simp
          have h2 : Module.finrank ℝ W = Module.finrank ℝ (Space d) := by
            rw [htop, finrank_top]
          omega
        rw [finrank_euclideanSpace_fin] at hfin
        omega
      exact measure_mono_null hsub (Measure.addHaar_submodule volume W hW_ne)
    rw [lintegral_congr_ae hzero, lintegral_zero]

private lemma measure_preimage_proj_eq_zero {d m k : ℕ}
    (P : Fin m → Prop) [DecidablePred P] (e : Fin k ≃ {i : Fin m // P i})
    {A : Set (Fin k → Space d)} (hA : MeasurableSet A) (hA0 : piVol d k A = 0) :
    piVol d m {u : Fin m → Space d | (fun i : Fin k => u (e i).1) ∈ A} = 0 := by
  let eq1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => Space d) P
  have hmp1 : MeasurePreserving eq1 (piVol d m)
      ((Measure.pi fun _ : {i : Fin m // P i} => (volume : Measure (Space d))).prod
       (Measure.pi fun _ : {i : Fin m // ¬ P i} => (volume : Measure (Space d)))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => (volume : Measure (Space d))) P
  let eq2 := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Space d) e.symm
  have hmp2 : MeasurePreserving eq2
      (Measure.pi fun _ : {i : Fin m // P i} => (volume : Measure (Space d))) (piVol d k) :=
    measurePreserving_piCongrLeft (fun _ : Fin k => (volume : Measure (Space d))) e.symm
  have hA'_meas : MeasurableSet (eq2 ⁻¹' A) := hA.preimage eq2.measurable
  have hA'_zero : (Measure.pi fun _ : {i : Fin m // P i} => (volume : Measure (Space d)))
      (eq2 ⁻¹' A) = 0 := by
    rw [hmp2.measure_preimage hA.nullMeasurableSet, hA0]
  have hprod_zero :
      ((Measure.pi fun _ : {i : Fin m // P i} => (volume : Measure (Space d))).prod
       (Measure.pi fun _ : {i : Fin m // ¬ P i} => (volume : Measure (Space d))))
      ((eq2 ⁻¹' A) ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, hA'_zero, zero_mul]
  have hpre_eq : {u : Fin m → Space d | (fun i : Fin k => u (e i).1) ∈ A} =
      eq1 ⁻¹' ((eq2 ⁻¹' A) ×ˢ Set.univ) := by
    ext u
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, and_true]
    have hfun : eq2 (eq1 u).1 = (fun i : Fin k => u (e i).1) := by
      funext i
      change (Equiv.piCongrLeft (fun _ : Fin k => Space d) e.symm) (fun x : {i : Fin m // P i} => u x.1) i = u (e i).1
      rw [Equiv.piCongrLeft_apply_eq_cast]
      simp
    rw [hfun]
  rw [hpre_eq, hmp1.measure_preimage (hA'_meas.prod MeasurableSet.univ).nullMeasurableSet, hprod_zero]

private lemma measure_badAff_eq_zero {d m : ℕ}
    (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) (hTle : T.card ≤ d + 1) :
    piVol d m (badAff (d := d) T hT) = 0 := by
  let k := T.card - 1
  have hk_le : k ≤ d := by omega
  let A : Set (Fin k → Space d) := {u | (gramMat u).det = 0}
  have hA_meas : MeasurableSet A :=
    (isClosed_eq (continuous_gramDet d k) continuous_const).measurableSet
  have hA_zero : piVol d k A = 0 := by
    have : A = {u | ¬ LinearIndependent ℝ u} := by
      ext u; simp only [A, mem_ofPred_eq]; exact (not_iff_comm.mp (gramMat_det_ne_zero_iff u)).symm
    rw [this]; exact measure_not_linearIndependent hk_le
  let t₀ := T.min' (Finset.card_pos.mp (by omega))
  by_cases h0 : (0 : Fin (m + 1)) ∈ T
  · have ht0 : t₀ = 0 := Fin.le_zero_iff.mp (Finset.min'_le T 0 h0)
    let P : Fin m → Prop := fun i => i.succ ∈ T
    have he_mem : ∀ i : Fin k, (relEquiv T hT i).1 ≠ 0 := by
      intro i hzero
      have hne := (Finset.mem_erase.mp (relEquiv T hT i).2).1
      exact hne (hzero.trans ht0.symm)
    let e : Fin k ≃ {i : Fin m // P i} :=
      { toFun := fun i => ⟨(relEquiv T hT i).1.pred (he_mem i), by
          simp only [P, Fin.succ_pred]; exact Finset.mem_of_mem_erase (relEquiv T hT i).2⟩
        invFun := fun j => (relEquiv T hT).symm ⟨j.1.succ,
          Finset.mem_erase.mpr ⟨by change j.1.succ ≠ t₀; rw [ht0]; exact Fin.succ_ne_zero j.1, j.2⟩⟩
        left_inv := fun i => by
          apply (relEquiv T hT).injective; ext; simp
        right_inv := fun j => by ext; simp }
    have heq : badAff (d := d) T hT = {u : Fin m → Space d | (fun i : Fin k => u (e i).1) ∈ A} := by
      ext u
      simp only [badAff, A, mem_ofPred_eq]
      have hrel : relVecs T hT u = fun i : Fin k => u (e i).1 := by
        funext i
        dsimp only [relVecs]
        have h0' : fullPts u t₀ = 0 := by rw [ht0]; rfl
        have hs : fullPts u (relEquiv T hT i).1 = u ((relEquiv T hT i).1.pred (he_mem i)) := by
          have := Fin.succ_pred (relEquiv T hT i).1 (he_mem i)
          conv_lhs => rw [← this]
          rfl
        change fullPts u (relEquiv T hT i).1 - fullPts u t₀ = _
        rw [h0', sub_zero, hs]
        rfl
      rw [hrel]
    rw [heq]
    exact measure_preimage_proj_eq_zero P e hA_meas hA_zero
  · have ht0_ne : t₀ ≠ 0 := fun h => h0 (h ▸ Finset.min'_mem T _)
    let i₀ : Fin m := t₀.pred ht0_ne
    have hi0_succ : i₀.succ = t₀ := Fin.succ_pred t₀ ht0_ne
    have hbad_meas : MeasurableSet (badAff (d := d) T hT) :=
      (isClosed_eq ((continuous_gramDet d k).comp (continuous_relVecs T hT))
        continuous_const).measurableSet
    rw [← (measurePreserving_shearEquiv (d := d) T i₀).measure_preimage hbad_meas.nullMeasurableSet]
    let P : Fin m → Prop := fun i => i ≠ i₀ ∧ i.succ ∈ T
    have he_ne0 : ∀ i : Fin k, (relEquiv T hT i).1 ≠ 0 := fun i h =>
      h0 (h ▸ Finset.mem_of_mem_erase (relEquiv T hT i).2)
    let e : Fin k ≃ {i : Fin m // P i} :=
      { toFun := fun i => ⟨(relEquiv T hT i).1.pred (he_ne0 i), by
          refine ⟨fun h => ?_, ?_⟩
          · have hne : (relEquiv T hT i).1 ≠ t₀ := (Finset.mem_erase.mp (relEquiv T hT i).2).1
            apply hne
            rw [← hi0_succ, ← h, Fin.succ_pred]
          · simp only [Fin.succ_pred]; exact Finset.mem_of_mem_erase (relEquiv T hT i).2⟩
        invFun := fun j => (relEquiv T hT).symm ⟨j.1.succ,
          Finset.mem_erase.mpr ⟨fun h => j.2.1 (Fin.succ_inj.mp (h.trans hi0_succ.symm)), j.2.2⟩⟩
        left_inv := fun i => by apply (relEquiv T hT).injective; ext; simp
        right_inv := fun j => by ext; simp }
    have hpre : shearEquiv (d := d) T i₀ ⁻¹' badAff (d := d) T hT =
        {u : Fin m → Space d | (fun i : Fin k => u (e i).1) ∈ A} := by
      ext u
      simp only [mem_preimage, badAff, A, mem_ofPred_eq]
      have hrel : relVecs T hT (shearEquiv T i₀ u) = fun i : Fin k => u (e i).1 := by
        funext i
        dsimp only [relVecs]
        have hft0 : fullPts (shearEquiv T i₀ u) t₀ = u i₀ := by
          rw [← hi0_succ]; change shearMap T i₀ u i₀ = u i₀; simp [shearMap]
        have hfi : fullPts (shearEquiv T i₀ u) (relEquiv T hT i).1 =
            u ((relEquiv T hT i).1.pred (he_ne0 i)) + u i₀ := by
          have hsp := Fin.succ_pred (relEquiv T hT i).1 (he_ne0 i)
          conv_lhs => rw [← hsp]
          change shearMap T i₀ u ((relEquiv T hT i).1.pred (he_ne0 i)) = _
          have hne : (relEquiv T hT i).1.pred (he_ne0 i) ≠ i₀ := fun h =>
            (Finset.mem_erase.mp (relEquiv T hT i).2).1 (by rw [← hsp, h, hi0_succ])
          have hmem : ((relEquiv T hT i).1.pred (he_ne0 i)).succ ∈ T := by
            rw [hsp]; exact Finset.mem_of_mem_erase (relEquiv T hT i).2
          simp only [shearMap, if_neg hne, if_pos hmem]
        change fullPts (shearEquiv T i₀ u) (relEquiv T hT i).1 - fullPts (shearEquiv T i₀ u) t₀ = _
        rw [hft0, hfi, add_sub_cancel_right]
        rfl
      rw [hrel]
    rw [hpre]
    exact measure_preimage_proj_eq_zero P e hA_meas hA_zero

private lemma measurableSet_badSph {d m : ℕ} (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card)
    (j : Fin (m + 1)) : MeasurableSet (badSph (d := d) T hT j) := by
  let U : Set (Fin m → Space d) := {y | (gramMat (relVecs T hT y)).det ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage ((continuous_gramDet d _).comp (continuous_relVecs T hT))
  have hc_sub : ContinuousOn (fun y : Fin m → Space d => subCenter T hT y) U :=
    (continuous_fullPts_apply _).continuousOn.add
      ((continuousOn_circumCenter d _).comp (continuous_relVecs T hT).continuousOn (fun _ hy => hy))
  have hr_sub : ContinuousOn (fun y : Fin m → Space d => subRadius T hT y) U :=
    (continuousOn_circumRadius d _).comp (continuous_relVecs T hT).continuousOn (fun _ hy => hy)
  have h1 := measurableSet_inter_of_continuousOn_le hU
    (continuous_norm.comp_continuousOn ((continuous_fullPts_apply j).continuousOn.sub hc_sub)) hr_sub
  have h2 := measurableSet_inter_of_continuousOn_le hU hr_sub
    (continuous_norm.comp_continuousOn ((continuous_fullPts_apply j).continuousOn.sub hc_sub))
  have heq : badSph (d := d) T hT j =
      (U ∩ {y | ‖fullPts y j - subCenter T hT y‖ ≤ subRadius T hT y}) ∩
      (U ∩ {y | subRadius T hT y ≤ ‖fullPts y j - subCenter T hT y‖}) := by
    ext y
    simp only [badSph, U, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hd, heq⟩; exact ⟨⟨hd, heq.le⟩, ⟨hd, heq.ge⟩⟩
    · rintro ⟨⟨hd, hle⟩, ⟨_, hge⟩⟩; exact ⟨hd, le_antisymm hle hge⟩
  rw [heq]
  exact h1.inter h2

private lemma measure_badSph_eq_zero {d m : ℕ} (hd : 0 < d)
    (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) {j : Fin (m + 1)} (hj : j ∉ T) :
    piVol d m (badSph (d := d) T hT j) = 0 := by
  have : Nontrivial (Space d) := by
    refine ⟨⟨0, WithLp.toLp 2 (fun _ => 1), fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Space d => v.ofLp ⟨0, hd⟩) h
    norm_num at h0
  cases m with
  | zero =>
    have hcard : T.card ≤ 1 := by
      calc T.card ≤ (Finset.univ : Finset (Fin 1)).card := Finset.card_le_univ T
        _ = 1 := by simp
    omega
  | succ m' =>
    by_cases hj0 : j = 0
    · subst hj0
      let t₀ := T.min' (Finset.card_pos.mp (by omega))
      have ht0_ne : t₀ ≠ 0 := fun h => hj (h ▸ Finset.min'_mem T _)
      let i₀ : Fin (m' + 1) := t₀.pred ht0_ne
      have hi0_succ : i₀.succ = t₀ := Fin.succ_pred t₀ ht0_ne
      have hbm := measurableSet_badSph (d := d) T hT 0
      rw [← (measurePreserving_shearEquiv (d := d) T i₀).measure_preimage hbm.nullMeasurableSet]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Space d) i₀
      have hmp : MeasurePreserving e (piVol d (m' + 1))
          ((volume : Measure (Space d)).prod (piVol d m')) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => (volume : Measure (Space d))) i₀
      let S := e.symm ⁻¹' (shearEquiv T i₀ ⁻¹' badSph (d := d) T hT 0)
      have hS_meas : MeasurableSet S :=
        (hbm.preimage (shearEquiv T i₀).measurable).preimage e.symm.measurable
      have heq : piVol d (m' + 1) (shearEquiv T i₀ ⁻¹' badSph (d := d) T hT 0) =
          ((volume : Measure (Space d)).prod (piVol d m')) S := by
        rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
        congr 1; ext u; simp [S]
      rw [heq, Measure.prod_apply_symm hS_meas]
      have hzero : ∀ u' : Fin m' → Space d, volume ((fun x : Space d => (x, u')) ⁻¹' S) = 0 := fun u' => by
        let v₀ : Fin (T.card - 1) → Space d := relVecs T hT (shearEquiv T i₀ (e.symm (0, u')))
        have hrel_indep : ∀ x : Space d, relVecs T hT (shearEquiv T i₀ (e.symm (x, u'))) = v₀ := by
          intro x
          funext i
          dsimp only [v₀, relVecs]
          have he_ne0 : (relEquiv T hT i).1 ≠ 0 := fun h => hj (h ▸ Finset.mem_of_mem_erase (relEquiv T hT i).2)
          have hft0 : ∀ z : Space d, fullPts (shearEquiv T i₀ (e.symm (z, u'))) t₀ = z := fun z => by
            rw [← hi0_succ]
            change shearMap T i₀ (Fin.insertNth (α := fun _ => Space d) i₀ z u') i₀ = z
            simp [shearMap, Fin.insertNth_apply_same]
          have hfi : ∀ z : Space d, fullPts (shearEquiv T i₀ (e.symm (z, u'))) (relEquiv T hT i).1 =
              (Fin.insertNth (α := fun _ => Space d) i₀ (0 : Space d) u') ((relEquiv T hT i).1.pred he_ne0) + z := fun z => by
            have hsp := Fin.succ_pred (relEquiv T hT i).1 he_ne0
            conv_lhs => rw [← hsp]
            change shearMap T i₀ (Fin.insertNth (α := fun _ => Space d) i₀ z u') ((relEquiv T hT i).1.pred he_ne0) = _
            have hne : (relEquiv T hT i).1.pred he_ne0 ≠ i₀ := fun h =>
              (Finset.mem_erase.mp (relEquiv T hT i).2).1 (by rw [← hsp, h, hi0_succ])
            have hmem : ((relEquiv T hT i).1.pred he_ne0).succ ∈ T := by
              rw [hsp]; exact Finset.mem_of_mem_erase (relEquiv T hT i).2
            obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
            simp only [shearMap, if_neg hne, if_pos hmem, Fin.insertNth_apply_same]
            rw [← hq, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          rw [hft0, hfi, hft0, hfi, add_sub_cancel_right, add_sub_cancel_right]
        have hsub : (fun x : Space d => (x, u')) ⁻¹' S ⊆
            Metric.sphere (-circumCenter v₀) (circumRadius v₀) := by
          intro x hx
          simp only [mem_preimage, S, badSph, mem_ofPred_eq] at hx
          have hdist := hx.2
          have hsc : subCenter T hT (shearEquiv T i₀ (e.symm (x, u'))) = x + circumCenter v₀ := by
            unfold subCenter
            rw [hrel_indep x]
            have hft0 : fullPts (shearEquiv T i₀ (e.symm (x, u'))) t₀ = x := by
              rw [← hi0_succ]; change shearMap T i₀ (Fin.insertNth (α := fun _ => Space d) i₀ x u') i₀ = x
              simp [shearMap, Fin.insertNth_apply_same]
            exact congrArg (· + circumCenter v₀) hft0
          have hsr : subRadius T hT (shearEquiv T i₀ (e.symm (x, u'))) = circumRadius v₀ := by
            unfold subRadius; rw [hrel_indep x]
          rw [hsc, hsr] at hdist
          simp only [Metric.mem_sphere, dist_eq_norm, sub_neg_eq_add]
          rw [← norm_neg (x + circumCenter v₀)]
          simpa [fullPts] using hdist
        exact measure_mono_null hsub (Measure.addHaar_sphere volume _ _)
      simp_rw [hzero, lintegral_zero]
    · let j₀ : Fin (m' + 1) := j.pred hj0
      have hj0_succ : j₀.succ = j := Fin.succ_pred j hj0
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => Space d) j₀
      have hmp : MeasurePreserving e (piVol d (m' + 1))
          ((volume : Measure (Space d)).prod (piVol d m')) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) => (volume : Measure (Space d))) j₀
      have hbm := measurableSet_badSph (d := d) T hT j
      let S := e.symm ⁻¹' badSph (d := d) T hT j
      have hS_meas : MeasurableSet S := hbm.preimage e.symm.measurable
      have heq : piVol d (m' + 1) (badSph (d := d) T hT j) =
          ((volume : Measure (Space d)).prod (piVol d m')) S := by
        rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
        congr 1; ext u; simp [S]
      rw [heq, Measure.prod_apply_symm hS_meas]
      have hzero : ∀ y' : Fin m' → Space d, volume ((fun x : Space d => (x, y')) ⁻¹' S) = 0 := fun y' => by
        let c₀ : Space d := subCenter T hT (e.symm (0, y'))
        let r₀ : ℝ := subRadius T hT (e.symm (0, y'))
        have hpt_indep : ∀ (i : Fin (m' + 2)), i ∈ T → ∀ x : Space d,
            fullPts (e.symm (x, y')) i = fullPts (e.symm (0, y')) i := by
          intro i
          refine Fin.cases (fun _ _ => rfl) (fun k hk x => ?_) i
          have hne : k ≠ j₀ := fun h => hj (by rw [← hj0_succ, ← h]; exact hk)
          obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
          change Fin.insertNth (α := fun _ => Space d) j₀ x y' k = Fin.insertNth (α := fun _ => Space d) j₀ 0 y' k
          rw [← hq, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        have hrel_indep : ∀ x : Space d, relVecs T hT (e.symm (x, y')) = relVecs T hT (e.symm (0, y')) := by
          intro x; funext i
          dsimp only [relVecs]
          rw [hpt_indep _ (Finset.mem_of_mem_erase (relEquiv T hT i).2) x,
            hpt_indep _ (Finset.min'_mem T _) x]
        have hsub : (fun x : Space d => (x, y')) ⁻¹' S ⊆ Metric.sphere c₀ r₀ := by
          intro x hx
          simp only [mem_preimage, S, badSph, mem_ofPred_eq] at hx
          have hdist := hx.2
          have hsc : subCenter T hT (e.symm (x, y')) = c₀ := by
            unfold c₀ subCenter
            rw [hpt_indep _ (Finset.min'_mem T _) x, hrel_indep x]
          have hsr : subRadius T hT (e.symm (x, y')) = r₀ := by
            unfold r₀ subRadius; rw [hrel_indep x]
          have hfj : fullPts (e.symm (x, y')) j = x := by
            rw [← hj0_succ]
            change Fin.insertNth (α := fun _ => Space d) j₀ x y' j₀ = x
            exact Fin.insertNth_apply_same (α := fun _ => Space d) j₀ x y'
          rw [hsc, hsr, hfj] at hdist
          simpa [Metric.mem_sphere, dist_eq_norm] using hdist
        exact measure_mono_null hsub (Measure.addHaar_sphere volume c₀ r₀)
      simp_rw [hzero, lintegral_zero]

private lemma simplexSet_subset_box (d k : ℕ) :
    simplexSet d k ⊆ Set.univ.pi (fun _ : Fin k => closedBall (0 : Space d) 2) := by
  intro y hy i _
  rcases hy with ⟨hdet, _, _, hr⟩
  simp only [mem_closedBall_zero_iff]
  calc ‖y i‖ = ‖(y i - circumCenter y) + circumCenter y‖ := by abel_nf
    _ ≤ ‖y i - circumCenter y‖ + ‖circumCenter y‖ := norm_add_le _ _
    _ = circumRadius y + circumRadius y := by rw [norm_sub_circumCenter_eq hdet i]; rfl
    _ ≤ 1 + 1 := add_le_add hr hr
    _ = 2 := by norm_num

private lemma simplexSet_measure_lt_top (d k : ℕ) :
    piVol d k (simplexSet d k) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (simplexSet_subset_box d k)) ?_
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top (fun _ _ => measure_closedBall_lt_top)

open scoped Pointwise in
private lemma simplexSet_radial_scale {d k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    {y ∈ simplexSet d k | circumRadius y ≤ r} = r • simplexSet d k := by
  ext y
  constructor
  · rintro ⟨⟨hdet, ha, ha0, _⟩, hrr⟩
    refine ⟨r⁻¹ • y, ⟨?_, ?_, ?_, ?_⟩, smul_inv_smul₀ hr0.ne' y⟩
    · rw [gramMat_smul, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 (inv_ne_zero hr0.ne'))) hdet
    · intro i; rw [circumAlpha_smul (inv_ne_zero hr0.ne')]; exact ha i
    · rw [circumAlpha0_smul (inv_ne_zero hr0.ne')]; exact ha0
    · rw [circumRadius_smul (inv_pos.mpr hr0)]
      calc r⁻¹ * circumRadius y ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hrr (inv_nonneg.mpr hr0.le)
        _ = 1 := inv_mul_cancel₀ hr0.ne'
  · rintro ⟨z, ⟨hdet, ha, ha0, hrz⟩, rfl⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [gramMat_smul, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 2 hr0.ne')) hdet
    · intro i; rw [circumAlpha_smul hr0.ne']; exact ha i
    · rw [circumAlpha0_smul hr0.ne']; exact ha0
    · rw [circumRadius_smul hr0]
      calc r * circumRadius z ≤ r * 1 := mul_le_mul_of_nonneg_left hrz hr0.le
        _ = r := mul_one r
        _ ≤ 1 := hr1
    · rw [circumRadius_smul hr0]
      calc r * circumRadius z ≤ r * 1 := mul_le_mul_of_nonneg_left hrz hr0.le
        _ = r := mul_one r

open scoped Pointwise in
private lemma lintegral_circumRadius_pow {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (p : ℕ) :
    ∫⁻ y in simplexSet d k, ENNReal.ofReal (circumRadius y ^ p) ∂(piVol d k) =
      ENNReal.ofReal (((d * k : ℕ) : ℝ) / ((d * k + p : ℕ) : ℝ)) *
        piVol d k (simplexSet d k) := by
  by_cases hp : p = 0
  · subst hp
    have hdk : ((d * k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [add_zero, div_self hdk, ENNReal.ofReal_one, one_mul]
    simp
  · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
    let μ := (piVol d k).restrict (simplexSet d k)
    have hnn : 0 ≤ᵐ[μ] (fun y : Fin k → Space d => circumRadius y ^ p) :=
      Eventually.of_forall (fun y => pow_nonneg (norm_nonneg _) p)
    have haemeas : AEMeasurable (fun y : Fin k → Space d => circumRadius y ^ p) μ := by
      have hm : Measurable (fun y : Fin k → Space d =>
          (if (gramMat y).det ≠ 0 then circumRadius y else 0) ^ p) :=
        (measurable_circumRadius_indicator d k).pow_const p
      refine hm.aemeasurable.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_simplexSet d k)]
      exact Eventually.of_forall (fun y hy => by simp [hy.1])
    change ∫⁻ y, ENNReal.ofReal (circumRadius y ^ p) ∂μ = _
    rw [lintegral_eq_lintegral_meas_lt μ hnn haemeas]
    have hfinrank : Module.finrank ℝ (Fin k → Space d) = d * k := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, finrank_euclideanSpace_fin, mul_comm]
    have hmeas_lt : ∀ t : ℝ, 0 < t →
        μ {y | t < circumRadius y ^ p} =
          if t ≤ 1 then ENNReal.ofReal (1 - t ^ (((d * k : ℕ) : ℝ) / (p : ℝ))) *
            piVol d k (simplexSet d k) else 0 := by
      intro t ht
      split_ifs with ht1
      · let r : ℝ := t ^ ((1 : ℝ) / (p : ℝ))
        have hr0 : 0 < r := Real.rpow_pos_of_pos ht _
        have hr1 : r ≤ 1 := Real.rpow_le_one ht.le ht1 (by positivity)
        have hrp : r ^ p = t := by
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp), Real.rpow_one]
        have hset : {y | t < circumRadius y ^ p} ∩ simplexSet d k =
            simplexSet d k \ {y ∈ simplexSet d k | circumRadius y ≤ r} := by
          ext y
          simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]
          constructor
          · rintro ⟨hlt, hS⟩
            refine ⟨hS, fun hle => ?_⟩
            have : circumRadius y ^ p ≤ r ^ p := pow_le_pow_left₀ (norm_nonneg _) hle.2 p
            rw [hrp] at this
            exact not_lt.mpr this hlt
          · rintro ⟨hS, hnot⟩
            refine ⟨?_, hS⟩
            have hrgt : r < circumRadius y := by
              by_contra hle; exact hnot ⟨hS, not_lt.mp hle⟩
            have : r ^ p < circumRadius y ^ p := pow_lt_pow_left₀ hrgt hr0.le hp
            rwa [hrp] at this
        have hle_meas : MeasurableSet {y ∈ simplexSet d k | circumRadius y ≤ r} := by
          have heq : {y ∈ simplexSet d k | circumRadius y ≤ r} =
              simplexSet d k ∩
                ({y | (gramMat y).det ≠ 0} ∩ {y | circumRadius y ≤ r}) := by
            ext y; simp only [mem_inter_iff, mem_ofPred_eq]
            exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
          rw [heq]
          exact (measurableSet_simplexSet d k).inter
            (measurableSet_inter_of_continuousOn_le (isOpen_ne.preimage (continuous_gramDet d k))
              (continuousOn_circumRadius d k) continuousOn_const)
        have hvol_le : piVol d k {y ∈ simplexSet d k | circumRadius y ≤ r} =
            ENNReal.ofReal (t ^ (((d * k : ℕ) : ℝ) / (p : ℝ))) * piVol d k (simplexSet d k) := by
          rw [simplexSet_radial_scale hr0 hr1, Measure.addHaar_smul_of_nonneg _ hr0.le, hfinrank]
          congr 2
          dsimp only [r]
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, one_div_mul_eq_div]
        have hμeq : μ {y | t < circumRadius y ^ p} =
            piVol d k (simplexSet d k \ {y ∈ simplexSet d k | circumRadius y ≤ r}) := by
          rw [Measure.restrict_apply' (measurableSet_simplexSet d k), hset]
        rw [hμeq, measure_sdiff (fun _ h => h.1) hle_meas.nullMeasurableSet
          ((lt_of_le_of_lt (measure_mono (fun _ h => h.1)) (simplexSet_measure_lt_top d k)).ne),
          hvol_le]
        have htle1 : t ^ (((d * k : ℕ) : ℝ) / (p : ℝ)) ≤ 1 :=
          Real.rpow_le_one ht.le ht1 (by positivity)
        have htnn : 0 ≤ t ^ (((d * k : ℕ) : ℝ) / (p : ℝ)) := Real.rpow_nonneg ht.le _
        have hsub : ENNReal.ofReal (1 - t ^ (((d * k : ℕ) : ℝ) / (p : ℝ))) =
            1 - ENNReal.ofReal (t ^ (((d * k : ℕ) : ℝ) / (p : ℝ))) := by
          rw [ENNReal.ofReal_sub _ htnn, ENNReal.ofReal_one]
        rw [hsub, ENNReal.sub_mul (fun _ _ => (simplexSet_measure_lt_top d k).ne), one_mul]
      · have hempty : {y | t < circumRadius y ^ p} ∩ simplexSet d k = ∅ := by
          ext y
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨hlt, hS⟩
          have h1 : circumRadius y ^ p ≤ 1 := by
            calc circumRadius y ^ p ≤ 1 ^ p := pow_le_pow_left₀ (norm_nonneg _) hS.2.2.2 p
              _ = 1 := one_pow p
          linarith
        rw [Measure.restrict_apply' (measurableSet_simplexSet d k), hempty, measure_empty]
    have hcongr : ∫⁻ t in Ioi (0 : ℝ), μ {y | t < circumRadius y ^ p} =
        ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (1 - t ^ (((d * k : ℕ) : ℝ) / (p : ℝ))) * piVol d k (simplexSet d k) := by
      have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      rw [hsplit, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
      have h1 : ∫⁻ t in Ioc (0 : ℝ) 1, μ {y | t < circumRadius y ^ p} =
          ∫⁻ t in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (1 - t ^ (((d * k : ℕ) : ℝ) / (p : ℝ))) * piVol d k (simplexSet d k) := by
        refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
        rw [hmeas_lt t ht.1, if_pos ht.2]
      have h2 : ∫⁻ t in Ioi (1 : ℝ), μ {y | t < circumRadius y ^ p} = 0 := by
        have : ∀ t ∈ Ioi (1 : ℝ), μ {y | t < circumRadius y ^ p} = 0 := fun t ht => by
          rw [hmeas_lt t (lt_trans zero_lt_one ht), if_neg (not_le.mpr ht)]
        rw [setLIntegral_congr_fun measurableSet_Ioi this, lintegral_zero]
      rw [h1, h2, add_zero]
    rw [hcongr]
    have hmf : Measurable (fun t : ℝ => ENNReal.ofReal (1 - t ^ (((d * k : ℕ) : ℝ) / (p : ℝ)))) :=
      Measurable.ennreal_ofReal (measurable_const.sub (measurable_id.pow_const _))
    rw [lintegral_mul_const _ hmf]
    congr 1
    let α : ℝ := ((d * k : ℕ) : ℝ) / (p : ℝ)
    have hα_pos : 0 < α := by positivity
    have hcont : ContinuousOn (fun t : ℝ => 1 - t ^ α) (Set.Icc 0 1) :=
      continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr hα_pos.le))
    have hnn_int : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ 1 - t ^ α := fun t ht =>
      sub_nonneg.mpr (Real.rpow_le_one ht.1.le ht.2 hα_pos.le)
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hnn_int))]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_sub
      intervalIntegrable_const (intervalIntegral.intervalIntegrable_rpow' (by linarith)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    dsimp only [α]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hden_ne : ((d * k : ℕ) : ℝ) + (p : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma pieceSet_measure {d m : ℕ} (hd : 0 < d)
    (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card) :
    let k := T.card - 1
    piVol d m (pieceSet (d := d) T hT) =
      ENNReal.ofReal (((k : ℝ) / (m : ℝ)) * kappa d ^ (m - k)) *
        piVol d k (simplexSet d k) := by
  intro k
  have hk_pos : 0 < k := by omega
  have hT_le_m : T.card ≤ m + 1 := by
    calc T.card ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_le_univ T
      _ = m + 1 := by simp
  have hk_le_m : k ≤ m := by omega
  have hm_pos : 0 < m := by omega
  let t₀ := T.min' (Finset.card_pos.mp (by omega))
  have hfactor : ENNReal.ofReal (((k : ℝ) / (m : ℝ)) * kappa d ^ (m - k)) *
      piVol d k (simplexSet d k) =
      ENNReal.ofReal (kappa d ^ (m - k)) *
        ∫⁻ u in simplexSet d k, ENNReal.ofReal (circumRadius u ^ (d * (m - k))) ∂(piVol d k) := by
    rw [lintegral_circumRadius_pow hd hk_pos (d * (m - k)), ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg (kappa_pos hd).le _)]
    congr 2
    have hdk_eq : ((d * k + d * (m - k) : ℕ) : ℝ) = (d : ℝ) * (m : ℝ) := by
      have : d * k + d * (m - k) = d * m := by
        rw [← mul_add, Nat.add_sub_of_le hk_le_m]
      rw [this]; push_cast; ring
    rw [hdk_eq]
    push_cast
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp
  rw [hfactor]
  by_cases h0 : (0 : Fin (m + 1)) ∈ T
  · have ht0 : t₀ = 0 := Fin.le_zero_iff.mp (Finset.min'_le T 0 h0)
    let P : Fin m → Prop := fun i => i.succ ∈ T
    have he_mem : ∀ i : Fin k, (relEquiv T hT i).1 ≠ 0 := fun i hz =>
      (Finset.mem_erase.mp (relEquiv T hT i).2).1 (hz.trans ht0.symm)
    let e : Fin k ≃ {i : Fin m // P i} :=
      { toFun := fun i => ⟨(relEquiv T hT i).1.pred (he_mem i), by
          simp only [P, Fin.succ_pred]; exact Finset.mem_of_mem_erase (relEquiv T hT i).2⟩
        invFun := fun j => (relEquiv T hT).symm ⟨j.1.succ,
          Finset.mem_erase.mpr ⟨by change j.1.succ ≠ t₀; rw [ht0]; exact Fin.succ_ne_zero j.1, j.2⟩⟩
        left_inv := fun i => by apply (relEquiv T hT).injective; ext; simp
        right_inv := fun j => by ext; simp }
    have hcard_Pc : Fintype.card {i : Fin m // ¬ P i} = m - k := by
      have hsum := Fintype.card_subtype_compl P
      have hcardP : Fintype.card {i : Fin m // P i} = k := by
        rw [← Fintype.card_congr e, Fintype.card_fin]
      rw [Fintype.card_fin, hcardP] at hsum
      omega
    let eq1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => Space d) P
    let eq2 := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Space d) e.symm
    let eqProd : (Fin m → Space d) ≃ᵐ (Fin k → Space d) × ({i : Fin m // ¬ P i} → Space d) :=
      eq1.trans (eq2.prodCongr (MeasurableEquiv.refl _))
    have hmp1 : MeasurePreserving eq1 (piVol d m)
        ((Measure.pi fun _ : {i : Fin m // P i} => (volume : Measure (Space d))).prod
         (Measure.pi fun _ : {i : Fin m // ¬ P i} => (volume : Measure (Space d)))) :=
      measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => (volume : Measure (Space d))) P
    have hmp2 : MeasurePreserving eq2
        (Measure.pi fun _ : {i : Fin m // P i} => (volume : Measure (Space d))) (piVol d k) :=
      measurePreserving_piCongrLeft (fun _ : Fin k => (volume : Measure (Space d))) e.symm
    have hmp : MeasurePreserving eqProd (piVol d m)
        ((piVol d k).prod (Measure.pi fun _ : {i : Fin m // ¬ P i} => (volume : Measure (Space d)))) :=
      (hmp2.prod (MeasurePreserving.id _)).comp hmp1
    let S := eqProd.symm ⁻¹' pieceSet (d := d) T hT
    have hS_meas : MeasurableSet S := (measurableSet_pieceSet T hT).preimage eqProd.symm.measurable
    have hEq_meas : piVol d m (pieceSet (d := d) T hT) =
        ((piVol d k).prod (Measure.pi fun _ : {i : Fin m // ¬ P i} => (volume : Measure (Space d)))) S := by
      rw [← hmp.measure_preimage hS_meas.nullMeasurableSet]
      congr 1; ext y; simp [S]
    rw [hEq_meas, Measure.prod_apply hS_meas]
    have hcoord_P : ∀ u v (i : Fin k), eqProd.symm (u, v) (e i).1 = u i := by
      intro u v i
      set x := eqProd.symm (u, v)
      have h1 : eqProd x = (u, v) := eqProd.apply_symm_apply (u, v)
      have hfst : eq2 (eq1 x).1 = u := congrArg Prod.fst h1
      have h2 := congrFun hfst i
      have h3 : eq2 (eq1 x).1 i = x (e i).1 := by
        change (Equiv.piCongrLeft (fun _ : Fin k => Space d) e.symm) (fun z : {i : Fin m // P i} => x z.1) i = _
        rw [Equiv.piCongrLeft_apply_eq_cast]; simp
      exact h3.symm.trans h2
    have hcoord_Pc : ∀ u v (j : {i : Fin m // ¬ P i}), eqProd.symm (u, v) j.1 = v j := by
      intro u v j
      set x := eqProd.symm (u, v)
      have h1 : eqProd x = (u, v) := eqProd.apply_symm_apply (u, v)
      have hsnd : (eq1 x).2 = v := congrArg Prod.snd h1
      exact congrFun hsnd j
    have hrel_eq : ∀ u v, relVecs T hT (eqProd.symm (u, v)) = u := by
      intro u v
      funext i
      dsimp only [relVecs]
      have h0' : fullPts (eqProd.symm (u, v)) t₀ = 0 := by rw [ht0]; rfl
      have hs : fullPts (eqProd.symm (u, v)) (relEquiv T hT i).1 =
          eqProd.symm (u, v) (e i).1 := by
        have hsp := Fin.succ_pred (relEquiv T hT i).1 (he_mem i)
        conv_lhs => rw [← hsp]
        rfl
      change fullPts (eqProd.symm (u, v)) (relEquiv T hT i).1 - fullPts (eqProd.symm (u, v)) t₀ = _
      rw [h0', sub_zero, hs, hcoord_P]
    have hslice : ∀ u : Fin k → Space d,
        (Measure.pi fun _ : {i : Fin m // ¬ P i} => (volume : Measure (Space d)))
          (Prod.mk u ⁻¹' S) =
        (simplexSet d k).indicator
          (fun u => ENNReal.ofReal (kappa d ^ (m - k)) *
            ENNReal.ofReal (circumRadius u ^ (d * (m - k)))) u := by
      intro u
      by_cases hu : u ∈ simplexSet d k
      · rw [indicator_of_mem hu]
        have hbox : Prod.mk u ⁻¹' S =
            Set.univ.pi (fun _ : {i : Fin m // ¬ P i} => ball (circumCenter u) (circumRadius u)) := by
          ext v
          simp only [mem_preimage, S, pieceSet, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies,
            Metric.mem_ball, dist_eq_norm]
          rw [hrel_eq u v]
          have hsc : subCenter T hT (eqProd.symm (u, v)) = circumCenter u := by
            unfold subCenter
            change fullPts (eqProd.symm (u, v)) t₀ + circumCenter (relVecs T hT (eqProd.symm (u, v))) = _
            rw [hrel_eq u v, ht0]; simp [fullPts]
          have hsr : subRadius T hT (eqProd.symm (u, v)) = circumRadius u := by
            unfold subRadius; rw [hrel_eq u v]
          rw [hsc, hsr]
          constructor
          · rintro ⟨_, hall⟩ ⟨i, hi⟩
            have hi' := hcoord_Pc u v ⟨i, hi⟩
            simpa [fullPts, hi'] using hall i.succ hi
          · intro hv
            refine ⟨hu, fun j hj => ?_⟩
            revert hj
            refine Fin.cases (fun h0' => absurd h0 h0') (fun i hi => ?_) j
            have hi' := hcoord_Pc u v ⟨i, hi⟩
            simpa [fullPts, hi'] using hv ⟨i, hi⟩
        rw [hbox, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_Pc,
          volume_ball_eq hd _ (circumRadius u) (show 0 ≤ circumRadius u from norm_nonneg _),
          ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg (show 0 ≤ circumRadius u from norm_nonneg _) d)
            (kappa_pos hd).le), mul_pow, ← pow_mul,
          ← ENNReal.ofReal_mul (pow_nonneg (kappa_pos hd).le _), mul_comm]
      · rw [indicator_of_notMem hu]
        have hempty : Prod.mk u ⁻¹' S = ∅ := by
          ext v
          simp only [mem_preimage, S, pieceSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rw [hrel_eq u v]
          exact fun h => hu h.1
        rw [hempty, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator (measurableSet_simplexSet d k)]
    exact lintegral_const_mul'' _ (by
      have hm : Measurable (fun u : Fin k → Space d =>
          ENNReal.ofReal ((if (gramMat u).det ≠ 0 then circumRadius u else 0) ^ (d * (m - k)))) :=
        Measurable.ennreal_ofReal ((measurable_circumRadius_indicator d k).pow_const _)
      refine hm.aemeasurable.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_simplexSet d k)]
      exact Eventually.of_forall (fun u hu => by simp [hu.1]))
  · -- Case 0 ∉ T: apply shearEquiv T i₀ first
    have ht0_ne : t₀ ≠ 0 := fun h => h0 (h ▸ Finset.min'_mem T _)
    let i₀ : Fin m := t₀.pred ht0_ne
    have hi0_succ : i₀.succ = t₀ := Fin.succ_pred t₀ ht0_ne
    have hp_meas := measurableSet_pieceSet (d := d) T hT
    rw [← (measurePreserving_shearEquiv (d := d) T i₀).measure_preimage hp_meas.nullMeasurableSet]
    let P : Fin m → Prop := fun i => i ≠ i₀ ∧ i.succ ∈ T
    have he_ne0 : ∀ i : Fin k, (relEquiv T hT i).1 ≠ 0 := fun i h =>
      h0 (h ▸ Finset.mem_of_mem_erase (relEquiv T hT i).2)
    let e : Fin k ≃ {i : Fin m // P i} :=
      { toFun := fun i => ⟨(relEquiv T hT i).1.pred (he_ne0 i), by
          refine ⟨fun h => ?_, ?_⟩
          · have hne : (relEquiv T hT i).1 ≠ t₀ := (Finset.mem_erase.mp (relEquiv T hT i).2).1
            exact hne (by rw [← hi0_succ, ← h, Fin.succ_pred])
          · simp only [Fin.succ_pred]; exact Finset.mem_of_mem_erase (relEquiv T hT i).2⟩
        invFun := fun j => (relEquiv T hT).symm ⟨j.1.succ,
          Finset.mem_erase.mpr ⟨fun h => j.2.1 (Fin.succ_inj.mp (h.trans hi0_succ.symm)), j.2.2⟩⟩
        left_inv := fun i => by apply (relEquiv T hT).injective; ext; simp
        right_inv := fun j => by ext; simp }
    have hi0_notP : ¬ P i₀ := fun h => h.1 rfl
    have hcard_Pc : Fintype.card {i : Fin m // ¬ P i} = m - k := by
      have hsum := Fintype.card_subtype_compl P
      have hcardP : Fintype.card {i : Fin m // P i} = k := by
        rw [← Fintype.card_congr e, Fintype.card_fin]
      rw [Fintype.card_fin, hcardP] at hsum
      omega
    have hk_lt_m : k < m := by
      have hpos : 0 < Fintype.card {i : Fin m // ¬ P i} :=
        Fintype.card_pos_iff.mpr ⟨⟨i₀, hi0_notP⟩⟩
      omega
    let Q : {i : Fin m // ¬ P i} → Prop := fun x => x.1 = i₀
    let _ : Unique {x : {i : Fin m // ¬ P i} // Q x} :=
      { default := ⟨⟨i₀, hi0_notP⟩, rfl⟩
        uniq := fun ⟨⟨_, _⟩, hQ⟩ => Subtype.ext (Subtype.ext hQ) }
    let eq1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => Space d) P
    let eq2 := MeasurableEquiv.piCongrLeft (fun _ : Fin k => Space d) e.symm
    let eq3 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : {i : Fin m // ¬ P i} => Space d) Q
    let eqQ := MeasurableEquiv.funUnique {x : {i : Fin m // ¬ P i} // Q x} (Space d)
    have hmpQ : MeasurePreserving eqQ
        (Measure.pi fun _ : {x : {i : Fin m // ¬ P i} // Q x} => (volume : Measure (Space d)))
        (volume : Measure (Space d)) := by
      convert measurePreserving_funUnique (volume : Measure (Space d))
        {x : {i : Fin m // ¬ P i} // Q x}
      rfl
    let eqMid := eq3.trans (eqQ.prodCongr (MeasurableEquiv.refl _))
    let eqAll := eq1.trans (eq2.prodCongr eqMid)
    have hmpAll : MeasurePreserving eqAll (piVol d m)
        ((piVol d k).prod ((volume : Measure (Space d)).prod
          (Measure.pi fun _ : {x : {i : Fin m // ¬ P i} // ¬ Q x} => (volume : Measure (Space d))))) := by
      have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => (volume : Measure (Space d))) P
      have hmp2 := measurePreserving_piCongrLeft (fun _ : Fin k => (volume : Measure (Space d))) e.symm
      have hmp3 := measurePreserving_piEquivPiSubtypeProd
        (fun _ : {i : Fin m // ¬ P i} => (volume : Measure (Space d))) Q
      exact ((hmp2.prod ((hmpQ.prod (MeasurePreserving.id _)).comp hmp3)).comp hmp1)
    have hcard_rest : Fintype.card {x : {i : Fin m // ¬ P i} // ¬ Q x} = m - k - 1 := by
      have hsum := Fintype.card_subtype_compl Q
      have hcardQ : Fintype.card {x : {i : Fin m // ¬ P i} // Q x} = 1 := Fintype.card_unique
      rw [hcard_Pc, hcardQ] at hsum
      omega
    let S := eqAll.symm ⁻¹' (shearEquiv T i₀ ⁻¹' pieceSet (d := d) T hT)
    have hS_meas : MeasurableSet S :=
      (hp_meas.preimage (shearEquiv T i₀).measurable).preimage eqAll.symm.measurable
    have hEq_meas : piVol d m (shearEquiv T i₀ ⁻¹' pieceSet (d := d) T hT) =
        ((piVol d k).prod ((volume : Measure (Space d)).prod
          (Measure.pi fun _ : {x : {i : Fin m // ¬ P i} // ¬ Q x} => (volume : Measure (Space d))))) S := by
      rw [← hmpAll.measure_preimage hS_meas.nullMeasurableSet]
      congr 1; ext u; simp [S]
    rw [hEq_meas, Measure.prod_apply hS_meas]
    have hcoord_P : ∀ u x₀ v (i : Fin k), eqAll.symm (u, (x₀, v)) (e i).1 = u i := by
      intro u x₀ v i
      set x := eqAll.symm (u, (x₀, v))
      have h1 : eqAll x = (u, (x₀, v)) := eqAll.apply_symm_apply _
      have hfst : eq2 (eq1 x).1 = u := congrArg Prod.fst h1
      have h2 := congrFun hfst i
      have h3 : eq2 (eq1 x).1 i = x (e i).1 := by
        change (Equiv.piCongrLeft (fun _ : Fin k => Space d) e.symm) (fun z : {i : Fin m // P i} => x z.1) i = _
        rw [Equiv.piCongrLeft_apply_eq_cast]; simp
      exact h3.symm.trans h2
    have hcoord_i0 : ∀ u x₀ v, eqAll.symm (u, (x₀, v)) i₀ = x₀ := by
      intro u x₀ v
      set x := eqAll.symm (u, (x₀, v))
      have h1 : eqAll x = (u, (x₀, v)) := eqAll.apply_symm_apply _
      have h2 : eqQ (eq3 (eq1 x).2).1 = x₀ := congrArg (fun p => p.2.1) h1
      exact h2
    have hcoord_rest : ∀ u x₀ v (r : {x : {i : Fin m // ¬ P i} // ¬ Q x}),
        eqAll.symm (u, (x₀, v)) r.1.1 = v r := by
      intro u x₀ v r
      set x := eqAll.symm (u, (x₀, v))
      have h1 : eqAll x = (u, (x₀, v)) := eqAll.apply_symm_apply _
      have h2 : (eq3 (eq1 x).2).2 = v := congrArg (fun p => p.2.2) h1
      exact congrFun h2 r
    have hrel_eq : ∀ u x₀ v, relVecs T hT (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) = u := by
      intro u x₀ v
      funext i
      dsimp only [relVecs]
      have hft0 : fullPts (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) t₀ = x₀ := by
        rw [← hi0_succ]
        change shearMap T i₀ (eqAll.symm (u, (x₀, v))) i₀ = x₀
        simp [shearMap, hcoord_i0]
      have hfi : fullPts (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) (relEquiv T hT i).1 =
          u i + x₀ := by
        have hsp := Fin.succ_pred (relEquiv T hT i).1 (he_ne0 i)
        conv_lhs => rw [← hsp]
        change shearMap T i₀ (eqAll.symm (u, (x₀, v))) (e i).1 = u i + x₀
        have hne : (e i).1 ≠ i₀ := (e i).2.1
        have hmem : (e i).1.succ ∈ T := (e i).2.2
        simp [shearMap, hne, hmem, hcoord_P, hcoord_i0]
      change fullPts (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) (relEquiv T hT i).1 -
          fullPts (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) t₀ = _
      rw [hft0, hfi, add_sub_cancel_right]
    have hslice : ∀ u : Fin k → Space d,
        ((volume : Measure (Space d)).prod
          (Measure.pi fun _ : {x : {i : Fin m // ¬ P i} // ¬ Q x} => (volume : Measure (Space d))))
          (Prod.mk u ⁻¹' S) =
        (simplexSet d k).indicator
          (fun u => ENNReal.ofReal (kappa d ^ (m - k)) *
            ENNReal.ofReal (circumRadius u ^ (d * (m - k)))) u := by
      intro u
      have hu_meas : MeasurableSet (Prod.mk u ⁻¹' S) := hS_meas.preimage measurable_prodMk_left
      by_cases hu : u ∈ simplexSet d k
      · rw [indicator_of_mem hu, Measure.prod_apply hu_meas]
        have hinner : ∀ x₀ : Space d,
            (Measure.pi fun _ : {x : {i : Fin m // ¬ P i} // ¬ Q x} => (volume : Measure (Space d)))
              (Prod.mk x₀ ⁻¹' (Prod.mk u ⁻¹' S)) =
            (ball (-circumCenter u) (circumRadius u)).indicator
              (fun _ => ENNReal.ofReal (circumRadius u ^ d * kappa d) ^ (m - k - 1)) x₀ := by
          intro x₀
          have hsc : ∀ v, subCenter T hT (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) =
              x₀ + circumCenter u := fun v => by
            unfold subCenter
            change fullPts (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) t₀ +
              circumCenter (relVecs T hT (shearEquiv T i₀ (eqAll.symm (u, (x₀, v))))) = _
            rw [hrel_eq u x₀ v, ← hi0_succ]
            change shearMap T i₀ (eqAll.symm (u, (x₀, v))) i₀ + circumCenter u = _
            simp [shearMap, hcoord_i0]
          have hsr : ∀ v, subRadius T hT (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) =
              circumRadius u := fun v => by unfold subRadius; rw [hrel_eq u x₀ v]
          by_cases hx₀ : x₀ ∈ ball (-circumCenter u) (circumRadius u)
          · rw [indicator_of_mem hx₀]
            have hbox : Prod.mk x₀ ⁻¹' (Prod.mk u ⁻¹' S) =
                Set.univ.pi (fun _ : {x : {i : Fin m // ¬ P i} // ¬ Q x} =>
                  ball (x₀ + circumCenter u) (circumRadius u)) := by
              ext v
              simp only [mem_preimage, S, pieceSet, mem_ofPred_eq, Set.mem_pi, mem_univ,
                true_implies, Metric.mem_ball, dist_eq_norm]
              rw [hrel_eq u x₀ v, hsc v, hsr v]
              constructor
              · rintro ⟨_, hall⟩ r
                have hr_notT : r.1.1.succ ∉ T := fun hTmem => r.1.2 ⟨r.2, hTmem⟩
                have hr_ne : r.1.1 ≠ i₀ := r.2
                have hfv : fullPts (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) r.1.1.succ = v r := by
                  change shearMap T i₀ (eqAll.symm (u, (x₀, v))) r.1.1 = v r
                  simp only [shearMap, if_neg hr_ne, if_neg hr_notT, hcoord_rest]
                simpa [hfv] using hall r.1.1.succ hr_notT
              · intro hv
                refine ⟨hu, fun j hj => ?_⟩
                revert hj
                refine Fin.cases (fun _ => ?_) (fun i hi_notT => ?_) j
                · rw [show fullPts (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) 0 - (x₀ + circumCenter u) =
                      -(x₀ + circumCenter u) by simp [fullPts], norm_neg]
                  simpa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] using hx₀
                · have hi_notP : ¬ P i := fun hP => hi_notT hP.2
                  have hi_ne : i ≠ i₀ := fun heq => hi_notT (heq ▸ hi0_succ ▸ Finset.min'_mem T _)
                  let r : {x : {i : Fin m // ¬ P i} // ¬ Q x} := ⟨⟨i, hi_notP⟩, hi_ne⟩
                  have hfv : fullPts (shearEquiv T i₀ (eqAll.symm (u, (x₀, v)))) i.succ = v r := by
                    change shearMap T i₀ (eqAll.symm (u, (x₀, v))) i = v r
                    simp only [shearMap, if_neg hi_ne, if_neg hi_notT]
                    exact hcoord_rest u x₀ v r
                  simpa [hfv] using hv r
            rw [hbox, Measure.pi_pi, Finset.prod_const, Finset.card_univ, hcard_rest,
              volume_ball_eq hd _ (circumRadius u) (show 0 ≤ circumRadius u from norm_nonneg _)]
          · rw [indicator_of_notMem hx₀]
            have hempty : Prod.mk x₀ ⁻¹' (Prod.mk u ⁻¹' S) = ∅ := by
              ext v
              simp only [mem_preimage, S, pieceSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
              rintro ⟨_, hall⟩
              have h0lt := hall 0 h0
              rw [hsc v, hsr v] at h0lt
              apply hx₀
              simp only [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add]
              rw [← norm_neg (x₀ + circumCenter u)]
              simpa [fullPts] using h0lt
            rw [hempty, measure_empty]
        simp_rw [hinner]
        rw [lintegral_indicator measurableSet_ball, lintegral_const, Measure.restrict_apply_univ,
          volume_ball_eq hd _ (circumRadius u) (show 0 ≤ circumRadius u from norm_nonneg _),
          mul_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m - k),
          ← ENNReal.ofReal_pow (mul_nonneg (pow_nonneg (show 0 ≤ circumRadius u from norm_nonneg _) d)
            (kappa_pos hd).le), mul_pow, ← pow_mul,
          ← ENNReal.ofReal_mul (pow_nonneg (kappa_pos hd).le _), mul_comm]
      · rw [indicator_of_notMem hu]
        have hempty : Prod.mk u ⁻¹' S = ∅ := by
          ext ⟨x₀, v⟩
          simp only [mem_preimage, S, pieceSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rw [hrel_eq u x₀ v]
          exact fun h => hu h.1
        rw [hempty, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator (measurableSet_simplexSet d k)]
    exact lintegral_const_mul'' _ (by
      have hm : Measurable (fun u : Fin k → Space d =>
          ENNReal.ofReal ((if (gramMat u).det ≠ 0 then circumRadius u else 0) ^ (d * (m - k)))) :=
        Measurable.ennreal_ofReal ((measurable_circumRadius_indicator d k).pow_const _)
      refine hm.aemeasurable.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_simplexSet d k)]
      exact Eventually.of_forall (fun u hu => by simp [hu.1]))

private lemma Ival_exact {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    Ival d m = ∑ k ∈ Finset.Icc 1 d,
      ((Nat.choose (m + 1) (k + 1) : ℝ) * ((k : ℝ) / (m : ℝ)) * kappa d ^ (m - k)) * Mval d k := by
  have hm1 : 1 ≤ m := by omega
  let Ts : Finset (Finset (Fin (m + 1))) :=
    Finset.univ.filter (fun T => 2 ≤ T.card ∧ T.card ≤ d + 1)
  let Usub : Set (Fin m → Space d) :=
    ⋃ T : Ts, pieceSet (d := d) T.1 (Finset.mem_filter.mp T.2).2.1
  have hU_sub : Usub ⊆ anchoredSet d m := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨T, hT⟩
    exact pieceSet_subset_anchored T.1 _ hT
  have hdiff_zero : piVol d m (anchoredSet d m \ Usub) = 0 := by
    let Baff : Set (Fin m → Space d) :=
      ⋃ T : Ts, badAff (d := d) T.1 (Finset.mem_filter.mp T.2).2.1
    let Bsph : Set (Fin m → Space d) :=
      ⋃ T : Ts, ⋃ j : {j : Fin (m + 1) // j ∉ T.1},
        badSph (d := d) T.1 (Finset.mem_filter.mp T.2).2.1 j.1
    have hsub : anchoredSet d m \ Usub ⊆ Baff ∪ Bsph := by
      intro y ⟨hyA, hyU⟩
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have hAff : ∀ (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card), T.card ≤ d + 1 →
          y ∉ badAff T hT := by
        intro T hT hTle hbad
        apply hnot.1
        exact mem_iUnion.mpr ⟨⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hTle⟩⟩, hbad⟩
      have hSph : ∀ (T : Finset (Fin (m + 1))) (hT : 2 ≤ T.card), T.card ≤ d + 1 →
          ∀ j : Fin (m + 1), j ∉ T → y ∉ badSph T hT j := by
        intro T hT hTle j hj hbad
        apply hnot.2
        exact mem_iUnion.mpr ⟨⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hTle⟩⟩,
          mem_iUnion.mpr ⟨⟨j, hj⟩, hbad⟩⟩
      obtain ⟨T, hT, hTle, hyT⟩ := anchored_mem_piece_or_bad hd hm1 hyA hAff hSph
      exact hyU (mem_iUnion.mpr ⟨⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT, hTle⟩⟩, hyT⟩)
    have hBaff0 : piVol d m Baff = 0 := by
      refine measure_iUnion_null (fun T => ?_)
      exact measure_badAff_eq_zero T.1 (Finset.mem_filter.mp T.2).2.1 (Finset.mem_filter.mp T.2).2.2
    have hBsph0 : piVol d m Bsph = 0 := by
      refine measure_iUnion_null (fun T => measure_iUnion_null (fun j => ?_))
      exact measure_badSph_eq_zero hd T.1 (Finset.mem_filter.mp T.2).2.1 j.2
    exact measure_mono_null hsub (measure_union_null hBaff0 hBsph0)
  have hU_meas : MeasurableSet Usub :=
    MeasurableSet.iUnion (fun T => measurableSet_pieceSet T.1 (Finset.mem_filter.mp T.2).2.1)
  have hmeas_eq : piVol d m (anchoredSet d m) = piVol d m Usub := by
    have h1 : piVol d m (anchoredSet d m) ≤ piVol d m Usub := by
      calc piVol d m (anchoredSet d m)
          ≤ piVol d m (Usub ∪ (anchoredSet d m \ Usub)) :=
            measure_mono (fun y hy => by by_cases h : y ∈ Usub <;> simp [h, hy])
        _ ≤ piVol d m Usub + piVol d m (anchoredSet d m \ Usub) := measure_union_le _ _
        _ = piVol d m Usub := by rw [hdiff_zero, add_zero]
    exact le_antisymm h1 (measure_mono hU_sub)
  have hdisj : Pairwise (fun T₁ T₂ : Ts =>
      Disjoint (pieceSet (d := d) T₁.1 (Finset.mem_filter.mp T₁.2).2.1)
               (pieceSet (d := d) T₂.1 (Finset.mem_filter.mp T₂.2).2.1)) := by
    intro T₁ T₂ hne
    exact pieceSet_disjoint _ _ (fun h => hne (Subtype.ext h))
  have hsum_enn : piVol d m Usub =
      ∑ T : Ts, piVol d m (pieceSet (d := d) T.1 (Finset.mem_filter.mp T.2).2.1) := by
    rw [measure_iUnion hdisj (fun T => measurableSet_pieceSet T.1 (Finset.mem_filter.mp T.2).2.1),
      tsum_fintype]
  have hI_eq : Ival d m =
      ∑ T : Ts, (piVol d m (pieceSet (d := d) T.1 (Finset.mem_filter.mp T.2).2.1)).toReal := by
    unfold Ival
    rw [hmeas_eq, hsum_enn, ENNReal.toReal_sum]
    intro T _
    exact (lt_of_le_of_lt (measure_mono (pieceSet_subset_anchored T.1 _))
      (anchoredSet_measure_lt_top d m)).ne
  rw [hI_eq]
  have hterm : ∀ T : Ts,
      (piVol d m (pieceSet (d := d) T.1 (Finset.mem_filter.mp T.2).2.1)).toReal =
      (((T.1.card - 1 : ℕ) : ℝ) / (m : ℝ) * kappa d ^ (m - (T.1.card - 1))) *
        Mval d (T.1.card - 1) := by
    intro T
    rw [pieceSet_measure hd T.1 (Finset.mem_filter.mp T.2).2.1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (pow_nonneg (kappa_pos hd).le _))]
    rfl
  simp_rw [hterm]
  -- Group sum over Ts by k = T.card - 1 ∈ Icc 1 d
  rw [Finset.sum_coe_sort Ts (fun T =>
    (((T.card - 1 : ℕ) : ℝ) / (m : ℝ) * kappa d ^ (m - (T.card - 1))) * Mval d (T.card - 1))]
  have hmaps : ∀ T ∈ Ts, T.card - 1 ∈ Finset.Icc 1 d := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_range := Finset.mem_Icc.mp hk
  have hfilt : Ts.filter (fun T => T.card - 1 = k) = Finset.powersetCard (k + 1) Finset.univ := by
    ext T
    simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    omega
  rw [hfilt]
  have hconst : ∀ T ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (m + 1))),
      (((T.card - 1 : ℕ) : ℝ) / (m : ℝ) * kappa d ^ (m - (T.card - 1))) * Mval d (T.card - 1) =
      ((k : ℝ) / (m : ℝ) * kappa d ^ (m - k)) * Mval d k := by
    intro T hT
    have hc : T.card = k + 1 := (Finset.mem_powersetCard.mp hT).2
    simp [hc]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma tendsto_choose_div_pow (d k : ℕ) (hd : 0 < d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    Tendsto (fun m : ℕ =>
      (Nat.choose (m + 1) (k + 1) : ℝ) * ((k : ℝ) / (m : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ d)
      atTop (𝓝 (if k = d then (d : ℝ) / ((d + 1).factorial : ℝ) else 0)) := by
  by_cases hkd_eq : k = d
  · rcases hkd_eq.symm with rfl
    rw [if_pos rfl]
    -- For m ≥ d, C(m+1, d+1) * d / (m * (m+1)^d) = d / (d+1)! * prod_{j=0}^{d-1} ((m+1 - j') / (m+1))
    -- Specifically C(m+1, d+1) = (m+1) * m * (m-1) * ... * (m+1-d) / (d+1)!
    have hev : ∀ᶠ m : ℕ in atTop,
        (Nat.choose (m + 1) (d + 1) : ℝ) * ((d : ℝ) / (m : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ d =
        ((d : ℝ) / ((d + 1).factorial : ℝ)) *
          ((∏ j ∈ Finset.range (d - 1), (1 - ((j + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))) := by
      filter_upwards [Filter.eventually_ge_atTop (d + 1)] with m hm
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (m + 1) (d + 1)
      have hdesc_cast : ((m + 1).descFactorial (d + 1) : ℝ) =
          ((d + 1).factorial : ℝ) * (Nat.choose (m + 1) (d + 1) : ℝ) := by
        exact_mod_cast hdesc
      have hdesc_prod : ((m + 1).descFactorial (d + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m : ℝ) *
            ∏ j ∈ Finset.range (d - 1), (((m + 1 : ℕ) : ℝ) - ((j + 2 : ℕ) : ℝ)) := by
        have h1 : (m + 1).descFactorial (d + 1) =
            ∏ i ∈ Finset.range (d + 1), (m + 1 - i) := Nat.descFactorial_eq_prod_range (m + 1) (d + 1)
        rw [h1]
        have hd2 : d + 1 = (d - 1) + 2 := by omega
        rw [hd2, Finset.prod_range_succ', Finset.prod_range_succ']
        simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_prod]
        have hcongr : ∀ j ∈ Finset.range (d - 1),
            (((m + 1 - (j + 1 + 1) : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) - ((j + 2 : ℕ) : ℝ) := by
          intro j hj
          have hjlt : j < d - 1 := Finset.mem_range.mp hj
          have hle : j + 2 ≤ m + 1 := by omega
          rw [show j + 1 + 1 = j + 2 by omega, Nat.cast_sub hle]
        rw [Finset.prod_congr rfl hcongr]
        ring
      have hpow_split : ((m + 1 : ℕ) : ℝ) ^ d =
          ((m + 1 : ℕ) : ℝ) * ∏ _j ∈ Finset.range (d - 1), ((m + 1 : ℕ) : ℝ) := by
        rw [Finset.prod_const, Finset.card_range, ← pow_succ', Nat.sub_add_cancel hd]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hchoose : (Nat.choose (m + 1) (d + 1) : ℝ) =
          ((m + 1).descFactorial (d + 1) : ℝ) / ((d + 1).factorial : ℝ) := by
        rw [hdesc_cast]; field_simp
      rw [hchoose, hdesc_prod, hpow_split]
      have hprod_div : (∏ j ∈ Finset.range (d - 1), (((m + 1 : ℕ) : ℝ) - ((j + 2 : ℕ) : ℝ))) /
          (∏ _j ∈ Finset.range (d - 1), ((m + 1 : ℕ) : ℝ)) =
          ∏ j ∈ Finset.range (d - 1), (1 - ((j + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        field_simp
      rw [← hprod_div]
      have hprod_ne : (∏ _j ∈ Finset.range (d - 1), ((m + 1 : ℕ) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun _ _ => hm1_ne)
      field_simp
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hprod_lim : Tendsto (fun m : ℕ =>
        ∏ j ∈ Finset.range (d - 1), (1 - ((j + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)))
        atTop (𝓝 (∏ _j ∈ Finset.range (d - 1), (1 : ℝ))) := by
      refine tendsto_finsetProd _ (fun j _ => ?_)
      have hdiv : Tendsto (fun m : ℕ => ((j + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _ |>.comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.sub hdiv
    rw [Finset.prod_const_one] at hprod_lim
    simpa using tendsto_const_nhds.mul hprod_lim
  · rw [if_neg hkd_eq]
    have hk_lt : k < d := lt_of_le_of_ne hkd hkd_eq
    refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
    · exact Eventually.of_forall (fun m => by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hch : (Nat.choose (m + 1) (k + 1) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (k + 1) := by
        have h1 : Nat.choose (m + 1) (k + 1) ≤ (m + 1) ^ (k + 1) := by
          calc Nat.choose (m + 1) (k + 1)
              ≤ (m + 1).descFactorial (k + 1) := by
                rw [Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
            _ ≤ (m + 1) ^ (k + 1) := Nat.descFactorial_le_pow (m + 1) (k + 1)
        exact_mod_cast h1
      have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (k + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ d :=
        pow_le_pow_right₀ (by norm_cast; omega) (by omega)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ d := by positivity
      calc (Nat.choose (m + 1) (k + 1) : ℝ) * ((k : ℝ) / (m : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ d
          ≤ ((m + 1 : ℕ) : ℝ) ^ d * ((k : ℝ) / (m : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ d := by
            gcongr; exact le_trans hch hpow_le
        _ = (k : ℝ) / (m : ℝ) := by field_simp

private lemma tendsto_Ival_div {d : ℕ} (hd : 0 < d) :
    Tendsto (fun m : ℕ => Ival d m / (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d))
      atTop (𝓝 (Cval d)) := by
  have hev : ∀ᶠ m : ℕ in atTop,
      Ival d m / (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d) =
      ∑ k ∈ Finset.Icc 1 d,
        ((Nat.choose (m + 1) (k + 1) : ℝ) * ((k : ℝ) / (m : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ d) *
          (Mval d k / kappa d ^ k) := by
    filter_upwards [Filter.eventually_ge_atTop d] with m hm
    rw [Ival_exact hd hm, Finset.sum_div]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 hm
    have hk_pow : kappa d ^ m = kappa d ^ (m - k) * kappa d ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    have hkd : kappa d ^ (m - k) ≠ 0 := (pow_pos (kappa_pos hd) _).ne'
    have hkk : kappa d ^ k ≠ 0 := (pow_pos (kappa_pos hd) _).ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ^ d ≠ 0 := by positivity
    rw [hk_pow]
    field_simp
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hsum_lim : Tendsto (fun m : ℕ =>
      ∑ k ∈ Finset.Icc 1 d,
        ((Nat.choose (m + 1) (k + 1) : ℝ) * ((k : ℝ) / (m : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ d) *
          (Mval d k / kappa d ^ k))
      atTop (𝓝 (∑ k ∈ Finset.Icc 1 d,
        (if k = d then (d : ℝ) / ((d + 1).factorial : ℝ) else 0) * (Mval d k / kappa d ^ k))) := by
    refine tendsto_finsetSum _ (fun k hk => ?_)
    have hk' := Finset.mem_Icc.mp hk
    exact (tendsto_choose_div_pow d k hd hk'.1 hk'.2).mul tendsto_const_nhds
  have hsum_eq : (∑ k ∈ Finset.Icc 1 d,
      (if k = d then (d : ℝ) / ((d + 1).factorial : ℝ) else 0) * (Mval d k / kappa d ^ k)) =
      Cval d := by
    have hrew : ∀ k ∈ Finset.Icc 1 d,
        (if k = d then (d : ℝ) / ((d + 1).factorial : ℝ) else 0) * (Mval d k / kappa d ^ k) =
        if k = d then ((d : ℝ) / ((d + 1).factorial : ℝ)) * (Mval d d / kappa d ^ d) else 0 := by
      intro k _; split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq', if_pos (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)]
    simp [Cval, hd.ne']
  rwa [hsum_eq] at hsum_lim

private lemma tendsto_ratio {d : ℕ} (hd : 0 < d) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => ratio d n (r n)) atTop (𝓝 (Cval d)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hr1 : Tendsto (fun m => r (m + 1)) atTop atTop := hr.comp (tendsto_add_atTop_nat 1)
  have hI := tendsto_Ival_div hd
  have hlow_lim : Tendsto (fun m : ℕ =>
      (1 - 2 / r (m + 1)) ^ d * (Ival d m / (kappa d ^ m * ((m + 1 : ℕ) : ℝ) ^ d)))
      atTop (𝓝 (Cval d)) := by
    have h1m : Tendsto (fun m : ℕ => (1 - 2 / r (m + 1)) ^ d) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun m : ℕ => (2 : ℝ) / r (m + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hr1
      have hsub : Tendsto (fun m : ℕ => 1 - 2 / r (m + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hdiv
      simpa using hsub.pow d
    simpa using h1m.mul hI
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hI ?_ ?_
  · filter_upwards [hr1.eventually_gt_atTop 2] with m hm
    exact (ratio_bounds hd m hm).1
  · filter_upwards [hr1.eventually_gt_atTop 2] with m hm
    exact (ratio_bounds hd m hm).2

/-! ### Section 5: Positivity `0 < Cval d` via explicit simplex `starPt d` -/

private lemma starPt_linearIndependent {d : ℕ} (hd : 0 < d) :
    LinearIndependent ℝ (starPt d) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hcoord : ∀ j : Fin d, (1 / 2 : ℝ) * a j + (1 / (2 * Real.sqrt d)) * (∑ i : Fin d, a i) = 0 := by
    intro j
    have hj := congrArg (fun v : Space d => v.ofLp j) ha
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, starPt] at hj
    have hsplit : ∑ i : Fin d, a i * ((if j = i then (1 / 2 : ℝ) else 0) + 1 / (2 * Real.sqrt d)) =
        (1 / 2 : ℝ) * a j + (1 / (2 * Real.sqrt d)) * ∑ i : Fin d, a i := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro i _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · ring
    linarith
  have hsum : (1 / 2 + (d : ℝ) / (2 * Real.sqrt d)) * (∑ i : Fin d, a i) = 0 := by
    have htot := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hcoord j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at htot
    have hfac_eq : (1 / 2 + (d : ℝ) / (2 * Real.sqrt d)) * (∑ i : Fin d, a i) =
        1 / 2 * (∑ i : Fin d, a i) + 1 / (2 * Real.sqrt d) * ((d : ℝ) * ∑ i : Fin d, a i) := by ring
    linarith
  have hfac_pos : 0 < 1 / 2 + (d : ℝ) / (2 * Real.sqrt d) := by positivity
  have hsum0 : ∑ i : Fin d, a i = 0 := (mul_eq_zero.mp hsum).resolve_left hfac_pos.ne'
  intro j
  have := hcoord j
  rw [hsum0, mul_zero, add_zero] at this
  linarith

private lemma starPt_circum_props {d : ℕ} (hd : 0 < d) :
    (gramMat (starPt d)).det ≠ 0 ∧
    (∀ i : Fin d, 0 < circumAlpha (starPt d) i) ∧
    0 < circumAlpha0 (starPt d) ∧
    circumRadius (starPt d) < 1 := by
  have hdet : (gramMat (starPt d)).det ≠ 0 :=
    (gramMat_det_ne_zero_iff (starPt d)).mpr (starPt_linearIndependent hd)
  have hsqd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < (d : ℝ) + Real.sqrt d := by positivity
  let α : Fin d → ℝ := fun _ => 1 / ((d : ℝ) + Real.sqrt d)
  have hsum_α : ∑ i : Fin d, α i • starPt d i = -starV0 d := by
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_neg, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.neg_apply, starPt, starV0, α]
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, neg_neg]
      have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
      field_simp
      nlinarith
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hnorm_v0 : ‖-starV0 d‖ = 1 / 2 := by
    rw [norm_neg, EuclideanSpace.norm_eq]
    simp only [starV0, WithLp.ofLp_toLp, Real.norm_eq_abs, abs_neg, abs_div, abs_one,
      abs_of_pos (by positivity : 0 < 2 * Real.sqrt d), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsq : (1 / (2 * Real.sqrt d)) ^ 2 = 1 / (4 * (d : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    rw [hsq]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hprod : (d : ℝ) * (1 / (4 * (d : ℝ))) = (1 / 2 : ℝ) ^ 2 := by field_simp; ring
    rw [hprod, Real.sqrt_sq (by norm_num)]
  have hnorm_sub : ∀ i : Fin d, ‖starPt d i - (-starV0 d)‖ = 1 / 2 := by
    intro i
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ j : Fin d, ‖(starPt d i - (-starV0 d)).ofLp j‖ ^ 2 =
        if j = i then (1 / 2 : ℝ) ^ 2 else 0 := by
      intro j
      simp only [sub_neg_eq_add, WithLp.ofLp_add, Pi.add_apply, starPt, starV0]
      split_ifs with hji
      · simp only [Real.norm_eq_abs]
        have : (1 / 2 : ℝ) + 1 / (2 * Real.sqrt d) + -(1 / (2 * Real.sqrt d)) = 1 / 2 := by ring
        rw [this, abs_of_pos (by norm_num)]
      · simp only [Real.norm_eq_abs]
        have : (0 : ℝ) + 1 / (2 * Real.sqrt d) + -(1 / (2 * Real.sqrt d)) = 0 := by ring
        rw [this, abs_zero, zero_pow two_ne_zero]
    simp_rw [hcoord]
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), Real.sqrt_sq (by norm_num)]
  have hα_eq : α = circumAlpha (starPt d) := by
    refine circumCenter_unique hdet (fun i => ?_)
    rw [hsum_α, hnorm_sub i, hnorm_v0]
  have hc_eq : circumCenter (starPt d) = -starV0 d := by
    unfold circumCenter; rw [← hα_eq]; exact hsum_α
  refine ⟨hdet, ?_, ?_, ?_⟩
  · intro i; rw [← hα_eq]; dsimp only [α]; positivity
  · unfold circumAlpha0
    rw [← hα_eq]
    simp only [α, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub : 1 - (d : ℝ) * (1 / ((d : ℝ) + Real.sqrt d)) =
        Real.sqrt d / ((d : ℝ) + Real.sqrt d) := by field_simp; ring
    rw [hsub]; positivity
  · unfold circumRadius; rw [hc_eq, hnorm_v0]; norm_num

private lemma Mval_pos {d : ℕ} (hd : 0 < d) : 0 < Mval d d := by
  let U : Set (Fin d → Space d) := {y | (gramMat y).det ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (continuous_gramDet d d)
  let V : Set (Fin d → Space d) :=
    U ∩ ({y | 0 < circumAlpha0 y} ∩ {y | circumRadius y < 1} ∩ ⋂ i : Fin d, {y | 0 < circumAlpha y i})
  have hV_open : IsOpen V := by
    have h1 : IsOpen (U ∩ {y | 0 < circumAlpha0 y}) := by
      have hc0 : ContinuousOn (fun y : Fin d → Space d => circumAlpha0 y) U :=
        continuousOn_const.sub (continuousOn_finsetSum _ (fun i _ =>
          (continuous_apply i).comp_continuousOn (continuousOn_circumAlpha d d)))
      have ho : IsOpen {p : U | (0 : ℝ) < circumAlpha0 p.1} :=
        isOpen_lt continuous_const hc0.domRestrict
      have heq : U ∩ {y | 0 < circumAlpha0 y} = Subtype.val '' {p : U | (0 : ℝ) < circumAlpha0 p.1} := by
        ext y
        exact ⟨fun ⟨hU, h⟩ => ⟨⟨y, hU⟩, h, rfl⟩, fun ⟨⟨_, hU⟩, h, rfl⟩ => ⟨hU, h⟩⟩
      rw [heq]
      exact hU.isOpenMap_subtype_val _ ho
    have h2 : IsOpen (U ∩ {y | circumRadius y < 1}) := by
      have ho : IsOpen {p : U | circumRadius p.1 < 1} :=
        isOpen_lt (continuousOn_circumRadius d d).domRestrict continuous_const
      have heq : U ∩ {y | circumRadius y < 1} = Subtype.val '' {p : U | circumRadius p.1 < 1} := by
        ext y
        exact ⟨fun ⟨hU, h⟩ => ⟨⟨y, hU⟩, h, rfl⟩, fun ⟨⟨_, hU⟩, h, rfl⟩ => ⟨hU, h⟩⟩
      rw [heq]
      exact hU.isOpenMap_subtype_val _ ho
    have h3 : ∀ i : Fin d, IsOpen (U ∩ {y | 0 < circumAlpha y i}) := fun i => by
      have ho : IsOpen {p : U | (0 : ℝ) < circumAlpha p.1 i} :=
        isOpen_lt continuous_const
          (((continuous_apply i).comp_continuousOn (continuousOn_circumAlpha d d)).domRestrict)
      have heq : U ∩ {y | 0 < circumAlpha y i} = Subtype.val '' {p : U | (0 : ℝ) < circumAlpha p.1 i} := by
        ext y
        exact ⟨fun ⟨hU, h⟩ => ⟨⟨y, hU⟩, h, rfl⟩, fun ⟨⟨_, hU⟩, h, rfl⟩ => ⟨hU, h⟩⟩
      rw [heq]
      exact hU.isOpenMap_subtype_val _ ho
    have hEq : V = (U ∩ {y | 0 < circumAlpha0 y}) ∩ (U ∩ {y | circumRadius y < 1}) ∩
        ⋂ i : Fin d, (U ∩ {y | 0 < circumAlpha y i}) := by
      ext y
      simp only [V, mem_inter_iff, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨hU, ⟨h0, hr⟩, ha⟩; exact ⟨⟨⟨hU, h0⟩, ⟨hU, hr⟩⟩, fun i => ⟨hU, ha i⟩⟩
      · rintro ⟨⟨⟨hU, h0⟩, ⟨_, hr⟩⟩, ha⟩; exact ⟨hU, ⟨h0, hr⟩, fun i => (ha i).2⟩
    rw [hEq]
    exact (h1.inter h2).inter (isOpen_iInter_of_finite h3)
  have hV_sub : V ⊆ simplexSet d d := by
    intro y ⟨hU, ⟨h0, hr⟩, ha⟩
    simp only [mem_iInter, mem_ofPred_eq] at ha
    exact ⟨hU, fun i => (ha i).le, h0.le, hr.le⟩
  have hV_ne : V.Nonempty := by
    obtain ⟨hdet, ha, ha0, hr⟩ := starPt_circum_props hd
    exact ⟨starPt d, hdet, ⟨ha0, hr⟩, mem_iInter.mpr ha⟩
  have hV_pos : 0 < piVol d d V := hV_open.measure_pos (piVol d d) hV_ne
  have hS_pos : 0 < piVol d d (simplexSet d d) := lt_of_lt_of_le hV_pos (measure_mono hV_sub)
  exact ENNReal.toReal_pos hS_pos.ne' (simplexSet_measure_lt_top d d).ne

private lemma Cval_pos {d : ℕ} (hd : 0 < d) : 0 < Cval d := by
  unfold Cval
  rw [if_neg hd.ne']
  have hM := Mval_pos hd
  have hk := kappa_pos hd
  positivity

/-! ### Section 6: Flat-space change of variables, Hadamard/AM-GM bound, and `Cval d → 0` -/

private lemma norm_unitDir {d : ℕ} {x : Space d} (hx : x ≠ 0) :
    ‖unitDir x‖ = 1 := by
  unfold unitDir
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hx),
    inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']

private lemma inner_unitDir_self {d : ℕ} {x : Space d} (hx : x ≠ 0) :
    ⟪unitDir x, unitDir x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitDir hx, one_pow]

private lemma hasFDerivAt_norm_space {d : ℕ} {x : Space d} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space d => ‖y‖) (innerSL ℝ (unitDir x)) x := by
  have hsq : HasFDerivAt (fun y : Space d => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (id : Space d → Space d) (ContinuousLinearMap.id ℝ (Space d)) x :=
      hasFDerivAt_id x
    have h2 := h1.inner ℝ h1
    have hL : (fderivInnerCLM ℝ (id x, id x)).comp
        ((ContinuousLinearMap.id ℝ (Space d)).prod (ContinuousLinearMap.id ℝ (Space d))) =
        (2 : ℝ) • innerSL ℝ x := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_comm v x]
      ring
    rw [hL] at h2
    have hfun : (fun y : Space d => ⟪id y, id y⟫) = (fun y : Space d => ‖y‖ ^ 2) := by
      funext y; exact real_inner_self_eq_norm_sq y
    rwa [hfun] at h2
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖x‖)) (‖x‖ ^ 2) := by
    have hpos : ‖x‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
    simpa [Real.sqrt_sq (norm_nonneg x)] using Real.hasDerivAt_sqrt hpos
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have hfun : (Real.sqrt ∘ fun y : Space d => ‖y‖ ^ 2) = (fun y : Space d => ‖y‖) := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  have hL : (1 / (2 * ‖x‖)) • ((2 : ℝ) • innerSL ℝ x) = innerSL ℝ (unitDir x) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, innerSL_apply_apply, unitDir, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
    have hnx : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
    field_simp
  rwa [hfun, hL] at hcomp

private lemma hasFDerivAt_covMap {d : ℕ} {w : Fin (d + 1) → Space d}
    (hw : ∀ k : Fin (d + 1), w k ≠ 0) :
    HasFDerivAt (covMap d) (covDeriv d w) w := by
  unfold covMap covDeriv
  rw [hasFDerivAt_pi]
  intro k
  refine Fin.cases ?_ ?_ k
  · let eLp := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hinner : HasFDerivAt (fun x : Fin (d + 1) → Space d => fun i : Fin d => ‖x i.succ‖)
        (ContinuousLinearMap.pi (fun i : Fin d =>
          (innerSL ℝ (unitDir (w i.succ))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ))) w := by
      rw [hasFDerivAt_pi]
      intro i
      exact (hasFDerivAt_norm_space (hw i.succ)).comp w (hasFDerivAt_apply i.succ w)
    exact eLp.hasFDerivAt.comp w hinner
  · intro i
    have hni : ‖w i.succ‖ ≠ 0 := (norm_pos_iff.mpr (hw i.succ)).ne'
    have h0 : HasFDerivAt (fun x : Fin (d + 1) → Space d => ‖x 0‖)
        ((innerSL ℝ (unitDir (w 0))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) 0)) w :=
      (hasFDerivAt_norm_space (hw 0)).comp w (hasFDerivAt_apply 0 w)
    have hi : HasFDerivAt (fun x : Fin (d + 1) → Space d => ‖x i.succ‖)
        ((innerSL ℝ (unitDir (w i.succ))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ)) w :=
      (hasFDerivAt_norm_space (hw i.succ)).comp w (hasFDerivAt_apply i.succ w)
    have hinv : HasFDerivAt (fun x : Fin (d + 1) → Space d => ‖x i.succ‖⁻¹)
        ((-(‖w i.succ‖ ^ 2)⁻¹) • ((innerSL ℝ (unitDir (w i.succ))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ))) w :=
      (hasDerivAt_inv hni).comp_hasFDerivAt w hi
    have hdiv := h0.mul hinv
    have hsmul := hdiv.smul (hasFDerivAt_apply i.succ w)
    have hsub := hsmul.sub (hasFDerivAt_apply 0 w)
    have hfun : ((((fun x : Fin (d + 1) → Space d => ‖x 0‖) *
        fun x : Fin (d + 1) → Space d => ‖x i.succ‖⁻¹) •
        fun f : Fin (d + 1) → Space d => f i.succ) -
        fun f : Fin (d + 1) → Space d => f 0) =
        (fun x : Fin (d + 1) → Space d => (‖x 0‖ / ‖x i.succ‖) • x i.succ - x 0) := by
      funext x; simp [div_eq_mul_inv]
    rw [hfun] at hsub
    have hL :
        (((fun x : Fin (d + 1) → Space d => ‖x 0‖) *
            fun x : Fin (d + 1) → Space d => ‖x i.succ‖⁻¹) w •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ +
          (‖w 0‖ • (-(‖w i.succ‖ ^ 2)⁻¹ • ((innerSL ℝ (unitDir (w i.succ))).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ))) +
            ‖w i.succ‖⁻¹ • ((innerSL ℝ (unitDir (w 0))).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) 0))).smulRight
            (w i.succ)) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) 0 =
        ((‖w 0‖ / ‖w i.succ‖) •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ -
              ((innerSL ℝ (unitDir (w i.succ))).smulRight (unitDir (w i.succ))).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) i.succ)) +
          ((innerSL ℝ (unitDir (w 0))).smulRight (unitDir (w i.succ))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) 0) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) => Space d) 0) := by
      apply ContinuousLinearMap.ext
      intro h
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_eq_mul, Pi.mul_apply]
      have hwi : w i.succ = ‖w i.succ‖ • unitDir (w i.succ) := by
        unfold unitDir; rw [smul_smul, mul_inv_cancel₀ hni, one_smul]
      have hc1 : (‖w 0‖ * (-(‖w i.succ‖ ^ 2)⁻¹ * ⟪unitDir (w i.succ), h i.succ⟫) +
          ‖w i.succ‖⁻¹ * ⟪unitDir (w 0), h 0⟫) * ‖w i.succ‖ =
          ⟪unitDir (w 0), h 0⟫ - (‖w 0‖ * ‖w i.succ‖⁻¹) * ⟪unitDir (w i.succ), h i.succ⟫ := by
        field_simp
        ring
      have hterm : (‖w 0‖ * (-(‖w i.succ‖ ^ 2)⁻¹ * ⟪unitDir (w i.succ), h i.succ⟫) +
          ‖w i.succ‖⁻¹ * ⟪unitDir (w 0), h 0⟫) • w i.succ =
          (⟪unitDir (w 0), h 0⟫ - (‖w 0‖ * ‖w i.succ‖⁻¹) * ⟪unitDir (w i.succ), h i.succ⟫) •
            unitDir (w i.succ) := by
        calc (‖w 0‖ * (-(‖w i.succ‖ ^ 2)⁻¹ * ⟪unitDir (w i.succ), h i.succ⟫) +
              ‖w i.succ‖⁻¹ * ⟪unitDir (w 0), h 0⟫) • w i.succ
            = (‖w 0‖ * (-(‖w i.succ‖ ^ 2)⁻¹ * ⟪unitDir (w i.succ), h i.succ⟫) +
                ‖w i.succ‖⁻¹ * ⟪unitDir (w 0), h 0⟫) • (‖w i.succ‖ • unitDir (w i.succ)) :=
              congrArg (_ • ·) hwi
          _ = ((‖w 0‖ * (-(‖w i.succ‖ ^ 2)⁻¹ * ⟪unitDir (w i.succ), h i.succ⟫) +
                ‖w i.succ‖⁻¹ * ⟪unitDir (w 0), h 0⟫) * ‖w i.succ‖) • unitDir (w i.succ) :=
              smul_smul _ _ _
          _ = (⟪unitDir (w 0), h 0⟫ - (‖w 0‖ * ‖w i.succ‖⁻¹) * ⟪unitDir (w i.succ), h i.succ⟫) •
                unitDir (w i.succ) := by rw [hc1]
      rw [hterm, smul_sub, smul_smul, div_eq_mul_inv, sub_smul]
      abel
    simpa only [Fin.cases_succ, hL] using hsub

private lemma covDeriv_factor {d : ℕ} {w : Fin (d + 1) → Space d}
    (hw : ∀ k : Fin (d + 1), w k ≠ 0) :
    (covDeriv d w).toLinearMap = (covCore d w).comp ((covShearInv d w).comp (covDiag d w)) := by
  apply LinearMap.ext; intro h; funext k; ext j
  simp only [ContinuousLinearMap.coe_coe, LinearMap.comp_apply]
  refine Fin.cases ?_ ?_ k
  · simp only [covDeriv, covCore, covShearInv, covDiag, ContinuousLinearMap.pi_apply,
      LinearMap.pi_apply, Fin.cases_zero, ContinuousLinearMap.comp_apply, LinearMap.comp_apply]
    have hui : ⟪unitDir (w j.succ), unitDir (w j.succ)⟫ = 1 := inner_unitDir_self (hw j.succ)
    change ⟪unitDir (w j.succ), h j.succ⟫ =
      ⟪unitDir (w j.succ),
        (⟪unitDir (w j.succ), h j.succ⟫ • unitDir (w j.succ) +
          (‖w 0‖ / ‖w j.succ‖) • (h j.succ - ⟪unitDir (w j.succ), h j.succ⟫ • unitDir (w j.succ))) -
        (h 0 - ⟪unitDir (w j.succ), h 0⟫ • unitDir (w j.succ))⟫
    simp only [inner_sub_right, inner_add_right, inner_smul_right, hui, mul_one]
    ring
  · intro i
    simp only [covDeriv, covCore, covShearInv, covDiag, ContinuousLinearMap.pi_apply,
      LinearMap.pi_apply, Fin.cases_zero, Fin.cases_succ, ContinuousLinearMap.comp_apply,
      LinearMap.comp_apply, ContinuousLinearMap.proj_apply, LinearMap.proj_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hui : ⟪unitDir (w i.succ), unitDir (w i.succ)⟫ = 1 := inner_unitDir_self (hw i.succ)
    let v : Space d :=
      (⟪unitDir (w i.succ), h i.succ⟫ • unitDir (w i.succ) +
        (‖w 0‖ / ‖w i.succ‖) • (h i.succ - ⟪unitDir (w i.succ), h i.succ⟫ • unitDir (w i.succ))) -
      (h 0 - ⟪unitDir (w i.succ), h 0⟫ • unitDir (w i.succ))
    have hiv : ⟪unitDir (w i.succ), v⟫ = ⟪unitDir (w i.succ), h i.succ⟫ := by
      dsimp only [v]
      simp only [inner_sub_right, inner_add_right, inner_smul_right, hui, mul_one]
      ring
    have hv_eq : v - ⟪unitDir (w i.succ), v⟫ • unitDir (w i.succ) +
        ⟪unitDir (w 0) - unitDir (w i.succ), h 0⟫ • unitDir (w i.succ) =
        (‖w 0‖ / ‖w i.succ‖) • (h i.succ - ⟪unitDir (w i.succ), h i.succ⟫ • unitDir (w i.succ)) +
        ⟪unitDir (w 0), h 0⟫ • unitDir (w i.succ) - h 0 := by
      rw [hiv, inner_sub_left, sub_smul]
      dsimp only [v]
      abel
    exact congrArg (fun z : Space d => z.ofLp j) hv_eq.symm

private lemma covPerm_involutive {d : ℕ} {w : Fin (d + 1) → Space d}
    (hw : ∀ k : Fin (d + 1), w k ≠ 0) :
    (covPerm d w).comp (covPerm d w) = LinearMap.id := by
  apply LinearMap.ext; intro z; funext k; ext j
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  refine Fin.cases ?_ ?_ k
  · simp only [covPerm, LinearMap.pi_apply, Fin.cases_zero, LinearMap.comp_apply]
    have hui : ⟪unitDir (w j.succ), unitDir (w j.succ)⟫ = 1 := inner_unitDir_self (hw j.succ)
    change ⟪unitDir (w j.succ),
      (z 0).ofLp j • unitDir (w j.succ) + (z j.succ - ⟪unitDir (w j.succ), z j.succ⟫ • unitDir (w j.succ))⟫ =
      (z 0).ofLp j
    simp only [inner_add_right, inner_sub_right, inner_smul_right, hui, mul_one]
    ring
  · intro i
    simp only [covPerm, LinearMap.pi_apply, Fin.cases_zero, Fin.cases_succ, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    have hui : ⟪unitDir (w i.succ), unitDir (w i.succ)⟫ = 1 := inner_unitDir_self (hw i.succ)
    let v : Space d := (z 0).ofLp i • unitDir (w i.succ) +
      (z i.succ - ⟪unitDir (w i.succ), z i.succ⟫ • unitDir (w i.succ))
    have hiv : ⟪unitDir (w i.succ), v⟫ = (z 0).ofLp i := by
      dsimp only [v]
      simp only [inner_add_right, inner_sub_right, inner_smul_right, hui, mul_one]
      ring
    have heq : ⟪unitDir (w i.succ), z i.succ⟫ • unitDir (w i.succ) +
        (v - ⟪unitDir (w i.succ), v⟫ • unitDir (w i.succ)) = z i.succ := by
      rw [hiv]; dsimp only [v]; abel
    exact congrArg (fun q : Space d => q.ofLp j) heq

private lemma covPerm_comp_covCore {d : ℕ} {w : Fin (d + 1) → Space d}
    (hw : ∀ k : Fin (d + 1), w k ≠ 0) :
    (covPerm d w).comp (covCore d w) =
      LinearMap.pi (fun k =>
        Fin.cases ((covCoreA d w).comp (LinearMap.proj (R := ℝ) (0 : Fin (d + 1))))
          (fun i : Fin d => LinearMap.proj (R := ℝ) i.succ) k) := by
  apply LinearMap.ext; intro h; funext k; ext j
  simp only [LinearMap.comp_apply, LinearMap.pi_apply]
  refine Fin.cases ?_ ?_ k
  · simp only [covPerm, covCore, covCoreA, LinearMap.pi_apply, Fin.cases_zero,
      LinearMap.comp_apply, LinearMap.proj_apply]
    have hui : ⟪unitDir (w j.succ), unitDir (w j.succ)⟫ = 1 := inner_unitDir_self (hw j.succ)
    change ⟪unitDir (w j.succ),
      (h j.succ - ⟪unitDir (w j.succ), h j.succ⟫ • unitDir (w j.succ)) +
        ⟪unitDir (w 0) - unitDir (w j.succ), h 0⟫ • unitDir (w j.succ)⟫ =
      ⟪unitDir (w 0) - unitDir (w j.succ), h 0⟫
    simp only [inner_add_right, inner_sub_right, inner_smul_right, hui, mul_one]
    ring
  · intro i
    simp only [covPerm, covCore, LinearMap.pi_apply, Fin.cases_zero, Fin.cases_succ,
      LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
      innerSL_apply_apply]
    have hui : ⟪unitDir (w i.succ), unitDir (w i.succ)⟫ = 1 := inner_unitDir_self (hw i.succ)
    let v : Space d := (h i.succ - ⟪unitDir (w i.succ), h i.succ⟫ • unitDir (w i.succ)) +
      ⟪unitDir (w 0) - unitDir (w i.succ), h 0⟫ • unitDir (w i.succ)
    have hiv : ⟪unitDir (w i.succ), v⟫ = ⟪unitDir (w 0) - unitDir (w i.succ), h 0⟫ := by
      dsimp only [v]
      simp only [inner_add_right, inner_sub_right, inner_smul_right, hui, mul_one]
      ring
    have heq : ⟪unitDir (w i.succ), h i.succ⟫ • unitDir (w i.succ) +
        (v - ⟪unitDir (w i.succ), v⟫ • unitDir (w i.succ)) = h i.succ := by
      rw [hiv]; dsimp only [v]; abel
    exact congrArg (fun q : Space d => q.ofLp j) heq

private lemma piSpaceBasis_repr {d m : ℕ} (x : Fin m → Space d) (p : Fin m × Fin d) :
    (piSpaceBasis d m).repr x p = (x p.1).ofLp p.2 := rfl

private lemma piSpaceBasis_apply {d m : ℕ} (k₁ k₂ : Fin m) (j : Fin d) :
    piSpaceBasis d m (k₂, j) k₁ =
      if k₁ = k₂ then EuclideanSpace.single j (1 : ℝ) else 0 := by
  ext c
  simp only [piSpaceBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (Pi.single (M := fun _ : Fin m × Fin d => ℝ) (k₂, j) (1 : ℝ) (k₁, c)) = _
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [↓reduceIte, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply,
      Prod.mk.injEq, true_and]
  · have hne : (k₁, c) ≠ (k₂, j) := fun h => hk (congrArg Prod.fst h)
    simp only [hk, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, Pi.single_eq_of_ne hne]

private lemma det_pi_blockDiag {d m : ℕ} (f : Fin m → (Space d →ₗ[ℝ] Space d)) :
    LinearMap.det (LinearMap.pi (fun k : Fin m => (f k).comp (LinearMap.proj (R := ℝ) k))) =
      ∏ k : Fin m, LinearMap.det (f k) := by
  let b0 := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let B := piSpaceBasis d m
  rw [← LinearMap.det_toMatrix B]
  let M : Fin m → Matrix (Fin d) (Fin d) ℝ := fun k => LinearMap.toMatrix b0 b0 (f k)
  have hmat : LinearMap.toMatrix B B
      (LinearMap.pi (fun k : Fin m => (f k).comp (LinearMap.proj (R := ℝ) k))) =
      Matrix.of (fun p q : Fin m × Fin d => if p.1 = q.1 then M p.1 p.2 q.2 else 0) := by
    ext ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.of_apply, piSpaceBasis_repr]
    simp only [B, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, piSpaceBasis_apply]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte, M, LinearMap.toMatrix_apply, b0,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    · simp only [hk, ↓reduceIte, map_zero, WithLp.ofLp_zero, Pi.zero_apply]
  have hblk : (Matrix.of (fun p q : Fin m × Fin d => if p.1 = q.1 then M p.1 p.2 q.2 else 0)).det =
      ∏ k : Fin m, (M k).det := by
    let e := Equiv.prodComm (Fin m) (Fin d)
    rw [← Matrix.det_reindex_self e]
    have hEq : Matrix.reindex e e
        (Matrix.of (fun p q : Fin m × Fin d => if p.1 = q.1 then M p.1 p.2 q.2 else 0)) =
        Matrix.blockDiagonal M := by
      ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
      simp [Matrix.blockDiagonal, e]
    rw [hEq, Matrix.det_blockDiagonal]
  rw [hmat, hblk]
  refine Finset.prod_congr rfl (fun k _ => LinearMap.det_toMatrix b0 (f k))

private lemma det_rankOne_scale {d : ℕ} {u : Space d} (hu : ‖u‖ = 1) (sc : ℝ) :
    LinearMap.det ((innerSL ℝ u).toLinearMap.smulRight u +
      sc • (LinearMap.id - (innerSL ℝ u).toLinearMap.smulRight u)) = sc ^ (d - 1) := by
  by_cases hd : d = 0
  · subst hd
    have hu0 : u = 0 := Subsingleton.elim _ _
    rw [hu0, norm_zero] at hu; norm_num at hu
  · let L : Space d →ₗ[ℝ] Space d :=
      (innerSL ℝ u).toLinearMap.smulRight u +
        sc • (LinearMap.id - (innerSL ℝ u).toLinearMap.smulRight u)
    let U : Submodule ℝ (Space d) := Submodule.span ℝ {u}
    have hu_ne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
    have hU_fin : Module.finrank ℝ U = 1 := finrank_span_singleton hu_ne
    have hUperp_fin : Module.finrank ℝ Uᗮ = d - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal U
      rw [hU_fin, finrank_euclideanSpace_fin] at hsum
      omega
    let b1 : Module.Basis (Fin 1) ℝ U :=
      Module.Basis.singleton (Fin 1) ℝ |>.map
        ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ (Space d) u |>.codRestrict U
          (fun r => Submodule.smul_mem U r (Submodule.subset_span (Set.mem_singleton u))))
          ⟨fun a b h => by
            have h1 : a • u = b • u := congrArg Subtype.val h
            exact smul_left_injective ℝ hu_ne h1,
           fun ⟨v, hv⟩ => by
            rcases Submodule.mem_span_singleton.mp hv with ⟨r, rfl⟩
            exact ⟨r, rfl⟩⟩))
    let b2 : Module.Basis (Fin (d - 1)) ℝ Uᗮ :=
      (Module.finBasis ℝ Uᗮ).reindex (Fintype.equivFinOfCardEq (by simp [hUperp_fin]))
    have hcompl : IsCompl U Uᗮ := Submodule.isCompl_orthogonal U
    let eSum := Submodule.prodEquivOfIsCompl U Uᗮ hcompl
    let B : Module.Basis (Fin 1 ⊕ Fin (d - 1)) ℝ (Space d) := (b1.prod b2).map eSum
    rw [← LinearMap.det_toMatrix B]
    have hL_u : L u = u := by
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, real_inner_self_eq_norm_sq, hu, one_pow, one_smul, sub_self,
        smul_zero, add_zero]
    have hL_perp : ∀ v ∈ Uᗮ, L v = sc • v := by
      intro v hv
      have h0 : ⟪u, v⟫ = 0 := hv u (Submodule.subset_span (Set.mem_singleton u))
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply, h0, zero_smul, sub_zero, zero_add]
    have hdiag : LinearMap.toMatrix B B L =
        Matrix.diagonal (Sum.elim (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin (d - 1) => sc)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      cases j with
      | inl j1 =>
        have hBj : B (Sum.inl j1) = u := by
          simp [B, b1, eSum]
          exact one_smul ℝ u
        rw [hBj, hL_u, ← hBj, B.repr_self]
        cases i with
        | inl i1 =>
          have : i1 = j1 := Subsingleton.elim i1 j1
          subst this; simp
        | inr i2 => simp
      | inr j2 =>
        have hBj_mem : B (Sum.inr j2) ∈ Uᗮ := by
          simp [B, eSum, (b2 j2).2]
        rw [hL_perp _ hBj_mem, map_smul, B.repr_self, Finsupp.smul_apply, smul_eq_mul]
        cases i with
        | inl i1 => simp
        | inr i2 =>
          by_cases h : i2 = j2
          · subst h; simp
          · simp [h]
    rw [hdiag, Matrix.det_diagonal, Fintype.prod_sum_type]
    simp

private lemma det_covDiag {d : ℕ} {w : Fin (d + 1) → Space d}
    (hw : ∀ k : Fin (d + 1), w k ≠ 0) :
    LinearMap.det (covDiag d w) = ∏ i : Fin d, (‖w 0‖ / ‖w i.succ‖) ^ (d - 1) := by
  let f : Fin (d + 1) → (Space d →ₗ[ℝ] Space d) := fun k =>
    Fin.cases LinearMap.id
      (fun i : Fin d =>
        let ui := unitDir (w i.succ)
        let sc : ℝ := ‖w 0‖ / ‖w i.succ‖
        (innerSL ℝ ui).toLinearMap.smulRight ui +
          sc • (LinearMap.id - (innerSL ℝ ui).toLinearMap.smulRight ui)) k
  have hEq : covDiag d w = LinearMap.pi (fun k => (f k).comp (LinearMap.proj (R := ℝ) k)) := by
    apply LinearMap.ext; intro h; funext k
    refine Fin.cases ?_ ?_ k
    · simp [covDiag, f]
    · intro i; simp [covDiag, f]
  rw [hEq, det_pi_blockDiag, Fin.prod_univ_succ]
  simp only [f, Fin.cases_zero, Fin.cases_succ, LinearMap.det_id, one_mul]
  refine Finset.prod_congr rfl (fun i _ => det_rankOne_scale (norm_unitDir (hw i.succ)) _)

private lemma det_covShearInv {d : ℕ} (w : Fin (d + 1) → Space d) :
    LinearMap.det (covShearInv d w) = 1 := by
  let eSplit : Fin (d + 1) × Fin d ≃ Fin d ⊕ (Fin d × Fin d) :=
    { toFun := fun p => Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
      invFun := fun s => Sum.elim (fun j => (0, j)) (fun q => (q.1.succ, q.2)) s
      left_inv := fun ⟨k, j⟩ => Fin.cases rfl (fun _ => rfl) k
      right_inv := fun s => by cases s <;> rfl }
  let B : Module.Basis (Fin d ⊕ (Fin d × Fin d)) ℝ (Fin (d + 1) → Space d) :=
    (piSpaceBasis d (d + 1)).reindex eSplit
  have heInl : ∀ j : Fin d, eSplit.symm (Sum.inl j) = (0, j) := fun _ => rfl
  have heInr : ∀ i j : Fin d, eSplit.symm (Sum.inr (i, j)) = (i.succ, j) := fun _ _ => rfl
  have hrepr_inl : ∀ (x : Fin (d + 1) → Space d) (j : Fin d), B.repr x (Sum.inl j) = (x 0).ofLp j := by
    intro x j
    simp [B, Module.Basis.repr_reindex, heInl, piSpaceBasis_repr]
  have hrepr_inr : ∀ (x : Fin (d + 1) → Space d) (i j : Fin d),
      B.repr x (Sum.inr (i, j)) = (x i.succ).ofLp j := by
    intro x i j
    simp [B, Module.Basis.repr_reindex, heInr, piSpaceBasis_repr]
  have hB_inl : ∀ (k : Fin (d + 1)) (j : Fin d),
      B (Sum.inl j) k = if k = 0 then EuclideanSpace.single j (1 : ℝ) else 0 := by
    intro k j
    simp [B, heInl, piSpaceBasis_apply]
  have hB_inr : ∀ (k : Fin (d + 1)) (i j : Fin d),
      B (Sum.inr (i, j)) k = if k = i.succ then EuclideanSpace.single j (1 : ℝ) else 0 := by
    intro k i j
    simp [B, heInr, piSpaceBasis_apply]
  rw [← LinearMap.det_toMatrix B]
  let M := LinearMap.toMatrix B B (covShearInv d w)
  have h11 : Matrix.toBlocks₁₁ M = 1 := by
    ext j₁ j₂
    dsimp only [M]
    rw [Matrix.toBlocks₁₁, Matrix.of_apply, LinearMap.toMatrix_apply, Matrix.one_apply, hrepr_inl]
    have h0 : (covShearInv d w (B (Sum.inl j₂))) 0 = B (Sum.inl j₂) 0 := rfl
    rw [h0, hB_inl, if_pos rfl, EuclideanSpace.single, PiLp.single_apply]
  have h12 : Matrix.toBlocks₁₂ M = 0 := by
    ext j₁ ⟨i₂, j₂⟩
    dsimp only [M]
    rw [Matrix.toBlocks₁₂, Matrix.of_apply, LinearMap.toMatrix_apply, Matrix.zero_apply, hrepr_inl]
    have h0 : (covShearInv d w (B (Sum.inr (i₂, j₂)))) 0 = B (Sum.inr (i₂, j₂)) 0 := rfl
    rw [h0, hB_inr, if_neg (Fin.succ_ne_zero i₂).symm]
    simp
  have h22 : Matrix.toBlocks₂₂ M = 1 := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    dsimp only [M]
    rw [Matrix.toBlocks₂₂, Matrix.of_apply, LinearMap.toMatrix_apply, Matrix.one_apply, hrepr_inr]
    have hB0 : B (Sum.inr (i₂, j₂)) 0 = 0 := by rw [hB_inr, if_neg (Fin.succ_ne_zero i₂).symm]
    have hs : (covShearInv d w (B (Sum.inr (i₂, j₂)))) i₁.succ = B (Sum.inr (i₂, j₂)) i₁.succ := by
      simp [covShearInv, hB0]
    rw [hs, hB_inr]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [↓reduceIte, EuclideanSpace.single, PiLp.single_apply, Prod.mk.injEq, true_and]
    · have hne : i₁.succ ≠ i₂.succ := fun h => hi (Fin.succ_inj.mp h)
      simp [hi, hne]
  change M.det = 1
  rw [← Matrix.fromBlocks_toBlocks M, h11, h12, h22, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, Matrix.det_one, mul_one]

private lemma abs_det_covCoreA_le {d : ℕ} (hd : 0 < d) {w : Fin (d + 1) → Space d}
    (hw : ∀ k : Fin (d + 1), w k ≠ 0) :
    |LinearMap.det (covCoreA d w)| ≤ 2 ^ d := by
  let b0 := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hmat : LinearMap.toMatrix b0 b0 (covCoreA d w) = covCoreMat d w := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [b0, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change ⟪unitDir (w 0) - unitDir (w i.succ), EuclideanSpace.single j (1 : ℝ)⟫ =
      (unitDir (w 0) - unitDir (w i.succ)).ofLp j
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← LinearMap.det_toMatrix b0, hmat]
  let B := covCoreMat d w
  let M := B * B.transpose
  have hpsd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  have hHerm : M.IsHermitian := hpsd.isHermitian
  have hdet_sq : B.det ^ 2 = ∏ i : Fin d, hHerm.eigenvalues i := by
    have h1 : M.det = B.det ^ 2 := by
      simp [M, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← h1, hHerm.det_eq_prod_eigenvalues]
    simp
  have htr : ∑ i : Fin d, hHerm.eigenvalues i ≤ 4 * (d : ℝ) := by
    have h1 : M.trace = ∑ i : Fin d, hHerm.eigenvalues i := by
      simpa using hHerm.trace_eq_sum_eigenvalues
    rw [← h1]
    simp only [Matrix.trace, Matrix.diag, M, Matrix.mul_apply, Matrix.transpose_apply, B,
      covCoreMat, Matrix.of_apply]
    have hrow : ∀ i : Fin d,
        ∑ j : Fin d, (unitDir (w 0) - unitDir (w i.succ)).ofLp j *
          (unitDir (w 0) - unitDir (w i.succ)).ofLp j ≤ 4 := by
      intro i
      have hsq : ∑ j : Fin d, (unitDir (w 0) - unitDir (w i.succ)).ofLp j *
          (unitDir (w 0) - unitDir (w i.succ)).ofLp j =
          ‖unitDir (w 0) - unitDir (w i.succ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [sq]
      rw [hsq]
      have hle : ‖unitDir (w 0) - unitDir (w i.succ)‖ ≤ 2 := by
        calc ‖unitDir (w 0) - unitDir (w i.succ)‖
            ≤ ‖unitDir (w 0)‖ + ‖unitDir (w i.succ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_unitDir (hw 0), norm_unitDir (hw i.succ)]
          _ = 2 := by norm_num
      nlinarith [norm_nonneg (unitDir (w 0) - unitDir (w i.succ))]
    calc ∑ i : Fin d, ∑ j : Fin d,
          (unitDir (w 0) - unitDir (w i.succ)).ofLp j *
            (unitDir (w 0) - unitDir (w i.succ)).ofLp j
        ≤ ∑ _i : Fin d, (4 : ℝ) := Finset.sum_le_sum (fun i _ => hrow i)
      _ = 4 * (d : ℝ) := by simp [mul_comm]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d => (1 : ℝ) / (d : ℝ)) (fun i : Fin d => hHerm.eigenvalues i)
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, hd.ne'])
    (fun i _ => hpsd.eigenvalues_nonneg i)
  have hprod_le : (∏ i : Fin d, hHerm.eigenvalues i) ^ ((1 : ℝ) / (d : ℝ)) ≤ 4 := by
    rw [← Real.finsetProd_rpow Finset.univ (fun i => hHerm.eigenvalues i)
      (fun i _ => hpsd.eigenvalues_nonneg i)]
    calc ∏ i : Fin d, hHerm.eigenvalues i ^ ((1 : ℝ) / (d : ℝ))
        ≤ ∑ i : Fin d, ((1 : ℝ) / (d : ℝ)) * hHerm.eigenvalues i := hamgm
      _ = ((1 : ℝ) / (d : ℝ)) * ∑ i : Fin d, hHerm.eigenvalues i := by rw [← Finset.mul_sum]
      _ ≤ ((1 : ℝ) / (d : ℝ)) * (4 * (d : ℝ)) := by gcongr
      _ = 4 := by field_simp
  have hdet_sq_le : B.det ^ 2 ≤ (2 ^ d : ℝ) ^ 2 := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ =>
      hpsd.eigenvalues_nonneg i)) _) hprod_le (Nat.cast_nonneg d)
    rw [← Real.rpow_mul (Finset.prod_nonneg (fun i _ => hpsd.eigenvalues_nonneg i)),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one, Real.rpow_natCast] at hpow
    rw [hdet_sq]
    calc ∏ i : Fin d, hHerm.eigenvalues i ≤ 4 ^ d := hpow
      _ = (2 ^ d : ℝ) ^ 2 := by rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
  have hpos2 : (0 : ℝ) ≤ 2 ^ d := by positivity
  rw [← sq_abs] at hdet_sq_le
  nlinarith [abs_nonneg B.det]

private lemma abs_det_covDeriv_le {d : ℕ} (hd : 0 < d) {w : Fin (d + 1) → Space d}
    (hw : w ∈ covDom d) :
    |LinearMap.det (covDeriv d w).toLinearMap| ≤
      2 ^ d * ∏ i : Fin d, (‖w i.succ‖ ^ (d - 1))⁻¹ := by
  have hw_ne : ∀ k : Fin (d + 1), w k ≠ 0 := fun k => norm_pos_iff.mp (hw.1 k).1
  rw [covDeriv_factor hw_ne, LinearMap.det_comp, LinearMap.det_comp, det_covShearInv, det_covDiag hw_ne]
  have hP_abs : |LinearMap.det (covPerm d w)| = 1 := by
    have hsq : (LinearMap.det (covPerm d w)) ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp, covPerm_involutive hw_ne, LinearMap.det_id]
    have h1 : |LinearMap.det (covPerm d w)| ^ 2 = 1 ^ 2 := by rw [sq_abs, hsq, one_pow]
    nlinarith [abs_nonneg (LinearMap.det (covPerm d w))]
  have hK_det : |LinearMap.det (covCore d w)| = |LinearMap.det (covCoreA d w)| := by
    have h1 : |LinearMap.det ((covPerm d w).comp (covCore d w))| = |LinearMap.det (covCore d w)| := by
      rw [LinearMap.det_comp, abs_mul, hP_abs, one_mul]
    rw [← h1, covPerm_comp_covCore hw_ne]
    let f : Fin (d + 1) → (Space d →ₗ[ℝ] Space d) := fun k =>
      Fin.cases (covCoreA d w) (fun _ : Fin d => LinearMap.id) k
    have hEq : LinearMap.pi (fun k =>
        Fin.cases ((covCoreA d w).comp (LinearMap.proj (R := ℝ) (0 : Fin (d + 1))))
          (fun i : Fin d => LinearMap.proj (R := ℝ) i.succ) k) =
        LinearMap.pi (fun k => (f k).comp (LinearMap.proj (R := ℝ) k)) := by
      apply LinearMap.ext; intro h; funext k; refine Fin.cases ?_ ?_ k <;> simp [f]
    rw [hEq, det_pi_blockDiag, Fin.prod_univ_succ]
    simp [f]
  have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin d, (‖w 0‖ / ‖w i.succ‖) ^ (d - 1) :=
    Finset.prod_nonneg (fun i _ => by positivity)
  rw [one_mul, abs_mul, hK_det, abs_of_nonneg hprod_nn]
  have hprod_le : ∏ i : Fin d, (‖w 0‖ / ‖w i.succ‖) ^ (d - 1) ≤
      ∏ i : Fin d, (‖w i.succ‖ ^ (d - 1))⁻¹ := by
    refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
    rw [div_pow, div_eq_mul_inv]
    have hw0_le : ‖w 0‖ ^ (d - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hw.1 0).2.le
    calc ‖w 0‖ ^ (d - 1) * (‖w i.succ‖ ^ (d - 1))⁻¹
        ≤ 1 * (‖w i.succ‖ ^ (d - 1))⁻¹ := by gcongr
      _ = (‖w i.succ‖ ^ (d - 1))⁻¹ := one_mul _
  exact mul_le_mul (abs_det_covCoreA_le hd hw_ne) hprod_le
    (Finset.prod_nonneg (fun i _ => by positivity)) (by positivity)

private lemma lintegral_inv_norm_pow {d : ℕ} (hd : 2 ≤ d) :
    ∫⁻ x in ball (0 : Space d) 1,
      ENNReal.ofReal (if x = 0 then 0 else (‖x‖ ^ (d - 1))⁻¹) ∂volume =
      ENNReal.ofReal ((d : ℝ) * kappa d) := by
  have hd0 : 0 < d := by omega
  have hd1 : 0 < d - 1 := by omega
  have : Nontrivial (Space d) := by
    refine ⟨⟨0, WithLp.toLp 2 (fun _ => 1), fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Space d => v.ofLp ⟨0, hd0⟩) h
    norm_num at h0
  let f : Space d → ℝ := fun x => if x = 0 then 0 else (‖x‖ ^ (d - 1))⁻¹
  let μ := (volume : Measure (Space d)).restrict (ball (0 : Space d) 1)
  have hf_meas : Measurable f := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact (continuous_norm.measurable.pow_const (d - 1)).inv
  have hf_nn : 0 ≤ᵐ[μ] f := Eventually.of_forall (fun x => by
    dsimp only [f]; split_ifs <;> positivity)
  change ∫⁻ x, ENNReal.ofReal (f x) ∂μ = _
  rw [lintegral_eq_lintegral_meas_lt μ hf_nn hf_meas.aemeasurable]
  have h0_zero : volume ({(0 : Space d)} : Set (Space d)) = 0 := measure_singleton 0
  have hmeas_lt : ∀ t : ℝ, 0 < t →
      μ {x | t < f x} =
        if t ≤ 1 then ENNReal.ofReal (kappa d)
        else ENNReal.ofReal (t ^ (-(d : ℝ) / ((d - 1 : ℕ) : ℝ)) * kappa d) := by
    intro t ht
    rw [Measure.restrict_apply' measurableSet_ball]
    split_ifs with ht1
    · have hset : {x | t < f x} ∩ ball (0 : Space d) 1 = ball (0 : Space d) 1 \ {0} := by
        ext x
        simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq, Metric.mem_ball,
          dist_zero_right]
        by_cases hx0 : x = 0
        · subst hx0; simp [f, not_lt.mpr ht.le]
        · simp only [f, if_neg hx0, hx0, not_false_eq_true, and_true]
          constructor
          · exact fun h => h.2
          · intro hlt
            refine ⟨?_, hlt⟩
            have hpow : ‖x‖ ^ (d - 1) < 1 := pow_lt_one₀ (norm_nonneg x) hlt hd1.ne'
            have hpow_pos : 0 < ‖x‖ ^ (d - 1) := pow_pos (norm_pos_iff.mpr hx0) _
            have h1lt : 1 < (‖x‖ ^ (d - 1))⁻¹ := (one_lt_inv₀ hpow_pos).mpr hpow
            linarith
      rw [hset, measure_sdiff (fun x hx => by
          rw [mem_singleton_iff] at hx; subst hx; simp [Metric.mem_ball])
        (measurableSet_singleton 0).nullMeasurableSet (by simp), h0_zero, tsub_zero,
        volume_ball_eq hd0 0 1 zero_le_one, one_pow, one_mul]
    · have ht_gt1 : 1 < t := lt_of_not_ge ht1
      let r : ℝ := t ^ (-(1 : ℝ) / ((d - 1 : ℕ) : ℝ))
      have hr0 : 0 < r := Real.rpow_pos_of_pos ht _
      have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg ht_gt1 (by
        have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by positivity
        exact div_neg_of_neg_of_pos (by norm_num) this)
      have hrpow : r ^ (d - 1) = t⁻¹ := by
        dsimp only [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, neg_div, neg_mul,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hd1.ne'), Real.rpow_neg_one]
      have hset : {x | t < f x} ∩ ball (0 : Space d) 1 = ball (0 : Space d) r \ {0} := by
        ext x
        simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq, Metric.mem_ball,
          dist_zero_right]
        by_cases hx0 : x = 0
        · subst hx0; simp [f, not_lt.mpr ht.le]
        · simp only [f, if_neg hx0, hx0, not_false_eq_true, and_true]
          have hpow_pos : 0 < ‖x‖ ^ (d - 1) := pow_pos (norm_pos_iff.mpr hx0) _
          constructor
          · rintro ⟨hlt, _⟩
            have hinv : ‖x‖ ^ (d - 1) < t⁻¹ := (lt_inv_comm₀ ht hpow_pos).mp hlt
            rw [← hrpow] at hinv
            by_contra hge
            have := pow_le_pow_left₀ hr0.le (not_lt.mp hge) (d - 1)
            linarith
          · intro hlt
            refine ⟨?_, lt_trans hlt hr1⟩
            have hpow_lt : ‖x‖ ^ (d - 1) < t⁻¹ := by
              rw [← hrpow]; exact pow_lt_pow_left₀ hlt (norm_nonneg x) hd1.ne'
            exact (lt_inv_comm₀ ht hpow_pos).mpr hpow_lt
      rw [hset, measure_sdiff (fun x hx => by
          rw [mem_singleton_iff] at hx; subst hx; simp [Metric.mem_ball, hr0])
        (measurableSet_singleton 0).nullMeasurableSet (by simp), h0_zero, tsub_zero,
        volume_ball_eq hd0 0 r hr0.le]
      congr 2
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, neg_div, neg_mul, one_div_mul_eq_div, ← neg_div]
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl)]
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t < f x} = ENNReal.ofReal (kappa d) := by
    have hc : ∀ t ∈ Ioc (0 : ℝ) 1, μ {x | t < f x} = ENNReal.ofReal (kappa d) := fun t ht => by
      rw [hmeas_lt t ht.1, if_pos ht.2]
    rw [setLIntegral_congr_fun measurableSet_Ioc hc, setLIntegral_const, Real.volume_Ioc,
      sub_zero, ENNReal.ofReal_one, mul_one]
  have hd1_eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
  have hpart2 : ∫⁻ t in Ioi (1 : ℝ), μ {x | t < f x} =
      ENNReal.ofReal (((d - 1 : ℕ) : ℝ) * kappa d) := by
    let p : ℝ := -(d : ℝ) / ((d - 1 : ℕ) : ℝ)
    have hp_lt : p < -1 := by
      dsimp only [p]
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hd1_pos]
      linarith
    have hc : ∀ t ∈ Ioi (1 : ℝ), μ {x | t < f x} = ENNReal.ofReal (t ^ p * kappa d) := fun t ht => by
      rw [hmeas_lt t (lt_trans zero_lt_one ht), if_neg (not_le.mpr ht)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hc]
    have hint : IntegrableOn (fun t : ℝ => t ^ p * kappa d) (Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt hp_lt zero_lt_one).mul_const (kappa d)
    have hnn : ∀ t ∈ Ioi (1 : ℝ), 0 ≤ t ^ p * kappa d := fun t ht =>
      mul_nonneg (Real.rpow_nonneg (lt_trans zero_lt_one ht).le p) (kappa_pos hd0).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hnn))]
    congr 1
    rw [integral_mul_const, integral_Ioi_rpow_of_lt hp_lt zero_lt_one, Real.one_rpow]
    have hp1 : p + 1 = -1 / ((d - 1 : ℕ) : ℝ) := by
      dsimp only [p]
      have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
      field_simp
      linarith
    rw [hp1]
    have hd1_ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
    field_simp
  rw [hpart1, hpart2, ← ENNReal.ofReal_add (kappa_pos hd0).le
    (mul_nonneg (Nat.cast_nonneg _) (kappa_pos hd0).le)]
  congr 1
  rw [hd1_eq]; ring

private lemma lintegral_pi_prod_ball {d k : ℕ} (g : Space d → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in Set.univ.pi (fun _ : Fin k => ball (0 : Space d) 1), (∏ i : Fin k, g (x i)) ∂(piVol d k) =
      (∫⁻ y in ball (0 : Space d) 1, g y ∂volume) ^ k := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, setLIntegral_one]
    rw [Measure.pi_pi]
    simp
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Space d) (0 : Fin (k + 1))
    have hmp : MeasurePreserving e (piVol d (k + 1)) ((volume : Measure (Space d)).prod (piVol d k)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure (Space d))) 0
    let B : Set (Fin (k + 1) → Space d) := Set.univ.pi (fun _ => ball (0 : Space d) 1)
    let B1 : Set (Space d) := ball (0 : Space d) 1
    let Bk : Set (Fin k → Space d) := Set.univ.pi (fun _ => ball (0 : Space d) 1)
    have hB_eq : B = e ⁻¹' (B1 ×ˢ Bk) := by
      ext x
      simp only [B, B1, Bk, Set.mem_pi, mem_univ, true_implies, mem_preimage, mem_prod, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun ⟨h0, hs⟩ i => Fin.cases h0 hs i⟩
    have hprod_eq : ∀ x : Fin (k + 1) → Space d,
        B.indicator (fun x => ∏ i : Fin (k + 1), g (x i)) x =
        (B1.indicator g (e x).1) * (Bk.indicator (fun y => ∏ i : Fin k, g (y i)) (e x).2) := by
      intro x
      rw [hB_eq]
      by_cases hx : e x ∈ B1 ×ˢ Bk
      · rcases hx with ⟨h1, hk⟩
        rw [indicator_of_mem (show x ∈ e ⁻¹' (B1 ×ˢ Bk) from ⟨h1, hk⟩),
          indicator_of_mem h1, indicator_of_mem hk, Fin.prod_univ_succ]
        rfl
      · rw [indicator_of_notMem (show x ∉ e ⁻¹' (B1 ×ˢ Bk) from hx)]
        rw [mem_prod, not_and_or] at hx
        rcases hx with h1 | hk
        · rw [indicator_of_notMem h1, zero_mul]
        · rw [indicator_of_notMem hk, mul_zero]
    have hB_meas : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_ball)
    change ∫⁻ x in B, (∏ i : Fin (k + 1), g (x i)) ∂(piVol d (k + 1)) = _
    rw [← lintegral_indicator hB_meas]
    simp_rw [hprod_eq]
    have h1 : Measurable (B1.indicator g) := hg.indicator measurableSet_ball
    have h2 : Measurable (Bk.indicator (fun y : Fin k → Space d => ∏ i : Fin k, g (y i))) :=
      (Finset.measurable_prod Finset.univ (fun i _ => hg.comp (measurable_pi_apply i))).indicator
        (MeasurableSet.univ_pi (fun _ => measurableSet_ball))
    rw [hmp.lintegral_comp_emb e.measurableEmbedding (fun p => B1.indicator g p.1 *
      Bk.indicator (fun y => ∏ i : Fin k, g (y i)) p.2)]
    rw [lintegral_prod_mul h1.aemeasurable h2.aemeasurable,
      lintegral_indicator measurableSet_ball,
      lintegral_indicator (MeasurableSet.univ_pi (fun _ => measurableSet_ball)), ih, pow_succ']

private lemma volume_unitCubeOpen (d : ℕ) :
    volume (unitCubeOpen d) = 1 := by
  have hmeas : MeasurableSet (Set.univ.pi (fun _ : Fin d => Ioo (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  have hpre' : unitCubeOpen d = (WithLp.ofLp) ⁻¹' (Set.univ.pi (fun _ : Fin d => Ioo (0 : ℝ) 1)) := by
    ext v; simp [unitCubeOpen, Set.mem_pi, Ioo]
  rw [hpre', hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp [Real.volume_Ioo]

private lemma Mval_le_bound {d : ℕ} (hd : 2 ≤ d) :
    Mval d d ≤ 2 ^ d * (d : ℝ) ^ d * kappa d ^ (d + 1) := by
  have hd0 : 0 < d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd0⟩⟩
  let Slt : Set (Fin d → Space d) := {y ∈ simplexSet d d | circumRadius y < 1}
  have hSlt_eq : piVol d d Slt = piVol d d (simplexSet d d) := by
    refine le_antisymm (measure_mono (fun _ h => h.1)) ?_
    have hfinrank : Module.finrank ℝ (Fin d → Space d) = d * d := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, finrank_euclideanSpace_fin]
    have hle_r : ∀ r : ℝ, 0 < r → r < 1 →
        ENNReal.ofReal (r ^ (d * d)) * piVol d d (simplexSet d d) ≤ piVol d d Slt := by
      intro r hr0 hr1
      open scoped Pointwise in
      have hsub : r • simplexSet d d ⊆ Slt := by
        rintro y ⟨z, hz, rfl⟩
        refine ⟨?_, ?_⟩
        · have hmem := simplexSet_radial_scale (d := d) (k := d) hr0 hr1.le
          have : r • z ∈ {y ∈ simplexSet d d | circumRadius y ≤ r} := hmem ▸ ⟨z, hz, rfl⟩
          exact this.1
        · rw [circumRadius_smul hr0]
          calc r * circumRadius z ≤ r * 1 := mul_le_mul_of_nonneg_left hz.2.2.2 hr0.le
            _ = r := mul_one r
            _ < 1 := hr1
      open scoped Pointwise in
      have hscale : piVol d d (r • simplexSet d d) =
          ENNReal.ofReal (r ^ (d * d)) * piVol d d (simplexSet d d) := by
        rw [Measure.addHaar_smul_of_nonneg _ hr0.le, hfinrank]
      rw [← hscale]
      exact measure_mono hsub
    have hlim : Tendsto (fun n : ℕ =>
        ENNReal.ofReal ((1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (d * d)) * piVol d d (simplexSet d d))
        atTop (𝓝 (1 * piVol d d (simplexSet d d))) := by
      have hdiv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat 1 |>.comp (tendsto_add_atTop_nat 2)
      have h1 : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ (d * d))
          atTop (𝓝 ((1 - 0) ^ (d * d))) :=
        (tendsto_const_nhds.sub hdiv).pow (d * d)
      rw [sub_zero, one_pow] at h1
      have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n + 2 : ℕ) : ℝ)) ^ (d * d)))
          atTop (𝓝 1) := by
        have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
        simpa [Function.comp_def, ENNReal.ofReal_one] using hc
      exact ENNReal.Tendsto.mul_const h2 (Or.inr (simplexSet_measure_lt_top d d).ne)
    rw [one_mul] at hlim
    refine le_of_tendsto hlim (Eventually.of_forall (fun n => ?_))
    have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hdiv_pos : (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) := by positivity
    have hdiv_lt : 1 / ((n + 2 : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact hle_r _ (by linarith) (by linarith)
  let Box : Set (Fin (d + 1) → Space d) := {z | z 0 ∈ unitCubeOpen d ∧ (fun i : Fin d => z i.succ) ∈ Slt}
  have hBox_vol : piVol d (d + 1) Box = piVol d d (simplexSet d d) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Space d) (0 : Fin (d + 1))
    have hmp : MeasurePreserving e (piVol d (d + 1)) ((volume : Measure (Space d)).prod (piVol d d)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure (Space d))) 0
    have hSlt_meas : MeasurableSet Slt := by
      have hU : IsOpen {y : Fin d → Space d | (gramMat y).det ≠ 0} :=
        isOpen_ne.preimage (continuous_gramDet d d)
      have ho : IsOpen {p : {y : Fin d → Space d | (gramMat y).det ≠ 0} | circumRadius p.1 < 1} :=
        isOpen_lt (continuousOn_circumRadius d d).domRestrict continuous_const
      have hlt_meas : MeasurableSet ({y : Fin d → Space d | (gramMat y).det ≠ 0} ∩ {y | circumRadius y < 1}) := by
        have heq : {y : Fin d → Space d | (gramMat y).det ≠ 0} ∩ {y | circumRadius y < 1} =
            Subtype.val '' {p : {y : Fin d → Space d | (gramMat y).det ≠ 0} | circumRadius p.1 < 1} := by
          ext y
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨y, h1⟩, h2, rfl⟩, fun ⟨⟨_, h1⟩, h2, rfl⟩ => ⟨h1, h2⟩⟩
        rw [heq]
        exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr ho.measurableSet
      have hEq : Slt = simplexSet d d ∩ ({y | (gramMat y).det ≠ 0} ∩ {y | circumRadius y < 1}) := by
        ext y; simp only [Slt, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun ⟨hS, hr⟩ => ⟨hS, hS.1, hr⟩, fun ⟨hS, _, hr⟩ => ⟨hS, hr⟩⟩
      rw [hEq]
      exact (measurableSet_simplexSet d d).inter hlt_meas
    have hcube_meas : MeasurableSet (unitCubeOpen d) := by
      have hpre' : unitCubeOpen d = (WithLp.ofLp) ⁻¹' (Set.univ.pi (fun _ : Fin d => Ioo (0 : ℝ) 1)) := by
        ext v; simp [unitCubeOpen, Set.mem_pi, Ioo]
      rw [hpre']
      exact (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).preimage
        (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)).measurable
    have hpre : Box = e ⁻¹' (unitCubeOpen d ×ˢ Slt) := by
      ext z
      simp only [Box, mem_ofPred_eq, mem_preimage, mem_prod, e, MeasurableEquiv.piFinSuccAbove_apply]
      rfl
    rw [hpre, hmp.measure_preimage (hcube_meas.prod hSlt_meas).nullMeasurableSet,
      Measure.prod_prod, volume_unitCubeOpen d, one_mul, hSlt_eq]
  have hcov : Box ⊆ covMap d '' covDom d := by
    intro z ⟨hz0, hzy⟩
    let s : Fin d → ℝ := fun i => (z 0).ofLp i
    let y : Fin d → Space d := fun i => z i.succ
    have hdet : (gramMat y).det ≠ 0 := hzy.1.1
    have hR_pos : 0 < circumRadius y := circumRadius_pos_of_det hd0 hdet
    have hR_lt1 : circumRadius y < 1 := hzy.2
    let c : Space d := circumCenter y
    let w : Fin (d + 1) → Space d :=
      Fin.cases (-c) (fun i : Fin d => (s i / circumRadius y) • (y i - c))
    have hw0_norm : ‖w 0‖ = circumRadius y := by simp [w, c, circumRadius]
    have hwi_norm : ∀ i : Fin d, ‖w i.succ‖ = s i := by
      intro i
      have hsi : 0 < s i := (hz0 i).1
      simp only [w, Fin.cases_succ, norm_smul, Real.norm_of_nonneg (div_nonneg hsi.le hR_pos.le)]
      rw [norm_sub_circumCenter_eq hdet i, div_mul_cancel₀ _ hR_pos.ne']
    have hmap_eq : covMap d w = z := by
      funext k
      refine Fin.cases ?_ ?_ k
      · ext i
        simp only [covMap, Fin.cases_zero, WithLp.ofLp_toLp, hwi_norm i, s]
      · intro i
        simp only [covMap, Fin.cases_succ, hw0_norm, hwi_norm i]
        have hsi : s i ≠ 0 := (hz0 i).1.ne'
        dsimp only [w, c]
        simp only [Fin.cases_zero, Fin.cases_succ, smul_smul, sub_neg_eq_add]
        have hc1 : circumRadius y / s i * (s i / circumRadius y) = 1 := by
          have hRne : circumRadius y ≠ 0 := hR_pos.ne'
          field_simp
        rw [hc1, one_smul, sub_add_cancel]
    refine ⟨w, ⟨?_, ?_⟩, hmap_eq⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · rw [hw0_norm]; exact ⟨hR_pos, hR_lt1⟩
      · intro i; rw [hwi_norm i]; exact hz0 i
    · have hy_eq : (fun i : Fin d => (‖w 0‖ / ‖w i.succ‖) • w i.succ - w 0) = y := by
        funext i
        have := congrFun hmap_eq i.succ
        simpa [covMap, y] using this
      rw [hy_eq]; exact hdet
  have hinj : InjOn (covMap d) (covDom d) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hw1_ne : ∀ k, w₁ k ≠ 0 := fun k => norm_pos_iff.mp (hw₁.1 k).1
    have hw2_ne : ∀ k, w₂ k ≠ 0 := fun k => norm_pos_iff.mp (hw₂.1 k).1
    let y : Fin d → Space d := fun i => (covMap d w₁) i.succ
    have hy2 : ∀ i : Fin d, (covMap d w₂) i.succ = y i := fun i => by
      dsimp only [y]; rw [hEq]
    have hli : LinearIndependent ℝ y := (gramMat_det_ne_zero_iff y).mp hw₁.2
    have hspan : Submodule.span ℝ (Set.range y) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
    have hdist1 : ∀ i : Fin d, ‖y i - (-w₁ 0)‖ = ‖-w₁ 0‖ := by
      intro i
      dsimp only [y, covMap]
      simp only [Fin.cases_succ, sub_neg_eq_add, sub_add_cancel, norm_smul, norm_neg,
        Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_pos_iff.mpr (hw1_ne i.succ)).ne']
    have hdist2 : ∀ i : Fin d, ‖y i - (-w₂ 0)‖ = ‖-w₂ 0‖ := by
      intro i
      rw [← hy2 i]
      dsimp only [covMap]
      simp only [Fin.cases_succ, sub_neg_eq_add, sub_add_cancel, norm_smul, norm_neg,
        Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_pos_iff.mpr (hw2_ne i.succ)).ne']
    have horth : ∀ i : Fin d, ⟪y i, w₂ 0 - w₁ 0⟫ = 0 := by
      intro i
      have h1 := congrArg (fun t : ℝ => t ^ 2) (hdist1 i)
      have h2 := congrArg (fun t : ℝ => t ^ 2) (hdist2 i)
      rw [norm_sub_sq_real, norm_neg, inner_neg_right] at h1 h2
      rw [inner_sub_right]
      linarith
    have hw0_eq : w₁ 0 = w₂ 0 := by
      have hall : ∀ x ∈ Submodule.span ℝ (Set.range y), ⟪x, w₂ 0 - w₁ 0⟫ = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩; exact horth i
        · exact inner_zero_left _
        · intro x₁ x₂ _ _ hx₁ hx₂; rw [inner_add_left, hx₁, hx₂, add_zero]
        · intro a x _ hx; rw [inner_smul_left, hx, mul_zero]
      have hself : ⟪w₂ 0 - w₁ 0, w₂ 0 - w₁ 0⟫ = 0 := hall _ (by rw [hspan]; trivial)
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((real_inner_self_eq_norm_sq _).symm.trans hself)))).symm
    have hnorm_eq : ∀ i : Fin d, ‖w₁ i.succ‖ = ‖w₂ i.succ‖ := by
      intro i
      have h0 := congrArg (fun v : Space d => v.ofLp i) (congrFun hEq 0)
      simpa [covMap] using h0
    funext k
    refine Fin.cases hw0_eq (fun i => ?_) k
    have hi := congrFun hEq i.succ
    simp only [covMap, Fin.cases_succ, hw0_eq, hnorm_eq i] at hi
    have hsc_ne : ‖w₂ 0‖ / ‖w₂ i.succ‖ ≠ 0 :=
      div_ne_zero (norm_pos_iff.mpr (hw2_ne 0)).ne' (norm_pos_iff.mpr (hw2_ne i.succ)).ne'
    have hsub_eq : (‖w₂ 0‖ / ‖w₂ i.succ‖) • w₁ i.succ = (‖w₂ 0‖ / ‖w₂ i.succ‖) • w₂ i.succ :=
      sub_left_injective hi
    exact smul_right_injective (Space d) hsc_ne hsub_eq
  have hcovDom_open : IsOpen (covDom d) := by
    let U0 : Set (Fin (d + 1) → Space d) :=
      ⋂ k : Fin (d + 1), ({w | 0 < ‖w k‖} ∩ {w | ‖w k‖ < 1})
    have hU0 : IsOpen U0 := isOpen_iInter_of_finite (fun k =>
      (isOpen_lt continuous_const (continuous_norm.comp (continuous_apply k))).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply k)) continuous_const))
    have hcont_y : ContinuousOn (fun w : Fin (d + 1) → Space d =>
        fun i : Fin d => (‖w 0‖ / ‖w i.succ‖) • w i.succ - w 0) U0 := by
      refine continuousOn_pi.mpr (fun i => ?_)
      have h0 : ContinuousOn (fun w : Fin (d + 1) → Space d => ‖w 0‖) U0 :=
        (continuous_norm.comp (continuous_apply 0)).continuousOn
      have hi : ContinuousOn (fun w : Fin (d + 1) → Space d => ‖w i.succ‖) U0 :=
        (continuous_norm.comp (continuous_apply i.succ)).continuousOn
      have hne : ∀ w ∈ U0, ‖w i.succ‖ ≠ 0 := fun w hw => by
        have := (mem_iInter.mp hw i.succ).1; exact this.ne'
      exact ((h0.div hi hne).smul (continuous_apply i.succ).continuousOn).sub
        (continuous_apply 0).continuousOn
    have hdet_cont : ContinuousOn (fun w : Fin (d + 1) → Space d =>
        (gramMat (fun i : Fin d => (‖w 0‖ / ‖w i.succ‖) • w i.succ - w 0)).det) U0 :=
      (continuous_gramDet d d).comp_continuousOn hcont_y
    have ho : IsOpen {p : U0 | (gramMat (fun i : Fin d =>
        (‖p.1 0‖ / ‖p.1 i.succ‖) • p.1 i.succ - p.1 0)).det ≠ 0} :=
      isOpen_ne.preimage hdet_cont.domRestrict
    have hEq : covDom d = Subtype.val '' {p : U0 | (gramMat (fun i : Fin d =>
        (‖p.1 0‖ / ‖p.1 i.succ‖) • p.1 i.succ - p.1 0)).det ≠ 0} := by
      ext w
      simp only [covDom, U0, mem_image, mem_iInter, mem_inter_iff, mem_ofPred_eq, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
    rw [hEq]
    exact hU0.isOpenMap_subtype_val _ ho
  have hcov_vol : piVol d d (simplexSet d d) ≤
      ∫⁻ w in covDom d, ENNReal.ofReal |(covDeriv d w).det| ∂(piVol d (d + 1)) := by
    rw [← hBox_vol]
    have h1 := measure_mono (μ := piVol d (d + 1)) hcov
    have h2 : piVol d (d + 1) (covMap d '' covDom d) =
        ∫⁻ w in covDom d, ENNReal.ofReal |(covDeriv d w).det| ∂(piVol d (d + 1)) := by
      have hch := lintegral_image_eq_lintegral_abs_det_fderiv_mul (piVol d (d + 1))
        hcovDom_open.measurableSet
        (fun w hw => (hasFDerivAt_covMap (fun k => norm_pos_iff.mp (hw.1 k).1)).hasFDerivWithinAt)
        hinj (fun _ => 1)
      simpa [setLIntegral_one] using hch
    exact h1.trans_eq h2
  let g : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (if x = 0 then 0 else (‖x‖ ^ (d - 1))⁻¹)
  have hg_meas : Measurable g :=
    Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
      ((continuous_norm.measurable.pow_const (d - 1)).inv))
  let BallProd : Set (Fin (d + 1) → Space d) := Set.univ.pi (fun _ => ball (0 : Space d) 1)
  have hsub_ball : covDom d ⊆ BallProd := by
    intro w hw k _
    simpa [Metric.mem_ball, dist_zero_right] using (hw.1 k).2
  have hbound_enn : piVol d d (simplexSet d d) ≤
      ENNReal.ofReal (2 ^ d * (d : ℝ) ^ d * kappa d ^ (d + 1)) := by
    calc piVol d d (simplexSet d d)
        ≤ ∫⁻ w in covDom d, ENNReal.ofReal |(covDeriv d w).det| ∂(piVol d (d + 1)) := hcov_vol
      _ ≤ ∫⁻ w in covDom d, ENNReal.ofReal (2 ^ d) * ∏ i : Fin d, g (w i.succ) ∂(piVol d (d + 1)) := by
          refine setLIntegral_mono' hcovDom_open.measurableSet (fun w hw => ?_)
          have hdet_le : |(covDeriv d w).det| ≤ 2 ^ d * ∏ i : Fin d, (‖w i.succ‖ ^ (d - 1))⁻¹ :=
            abs_det_covDeriv_le hd0 hw
          have hprod_eq : ∏ i : Fin d, g (w i.succ) =
              ENNReal.ofReal (∏ i : Fin d, (‖w i.succ‖ ^ (d - 1))⁻¹) := by
            rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
            refine Finset.prod_congr rfl (fun i _ => ?_)
            have hne : w i.succ ≠ 0 := norm_pos_iff.mp (hw.1 i.succ).1
            simp [g, hne]
          rw [hprod_eq, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal hdet_le
      _ ≤ ∫⁻ w in BallProd, ENNReal.ofReal (2 ^ d) * ∏ i : Fin d, g (w i.succ) ∂(piVol d (d + 1)) :=
          lintegral_mono_set hsub_ball
      _ = ENNReal.ofReal (2 ^ d) *
            ∫⁻ w in BallProd, (∏ i : Fin d, g (w i.succ)) ∂(piVol d (d + 1)) :=
          lintegral_const_mul _ (Finset.measurable_prod Finset.univ
            (fun i _ => hg_meas.comp (measurable_pi_apply i.succ)))
      _ = ENNReal.ofReal (2 ^ d) *
            (volume (ball (0 : Space d) 1) * (∫⁻ x in ball (0 : Space d) 1, g x ∂volume) ^ d) := by
          congr 1
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => Space d) (0 : Fin (d + 1))
          have hmp : MeasurePreserving e (piVol d (d + 1))
              ((volume : Measure (Space d)).prod (piVol d d)) :=
            measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure (Space d))) 0
          let B1 : Set (Space d) := ball (0 : Space d) 1
          let Bd : Set (Fin d → Space d) := Set.univ.pi (fun _ => ball (0 : Space d) 1)
          have hB_eq : BallProd = e ⁻¹' (B1 ×ˢ Bd) := by
            ext w
            simp only [BallProd, B1, Bd, Set.mem_pi, mem_univ, true_implies, mem_preimage,
              mem_prod, e, MeasurableEquiv.piFinSuccAbove_apply]
            exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun ⟨h0, hs⟩ k => Fin.cases h0 hs k⟩
          have hprod_ind : ∀ w : Fin (d + 1) → Space d,
              BallProd.indicator (fun w => ∏ i : Fin d, g (w i.succ)) w =
              (B1.indicator (fun _ => (1 : ℝ≥0∞)) (e w).1) *
              (Bd.indicator (fun u => ∏ i : Fin d, g (u i)) (e w).2) := by
            intro w
            rw [hB_eq]
            by_cases hw : e w ∈ B1 ×ˢ Bd
            · rcases hw with ⟨h1, h2⟩
              rw [indicator_of_mem (show w ∈ e ⁻¹' (B1 ×ˢ Bd) from ⟨h1, h2⟩),
                indicator_of_mem h1, indicator_of_mem h2, one_mul]
              rfl
            · rw [indicator_of_notMem (show w ∉ e ⁻¹' (B1 ×ˢ Bd) from hw)]
              rw [mem_prod, not_and_or] at hw
              rcases hw with h1 | h2
              · rw [indicator_of_notMem h1, zero_mul]
              · rw [indicator_of_notMem h2, mul_zero]
          have hBP_meas : MeasurableSet BallProd :=
            MeasurableSet.univ_pi (fun _ => measurableSet_ball)
          rw [← lintegral_indicator hBP_meas]
          simp_rw [hprod_ind]
          have h1 : Measurable (B1.indicator (fun _ : Space d => (1 : ℝ≥0∞))) :=
            measurable_const.indicator measurableSet_ball
          have h2 : Measurable (Bd.indicator (fun u : Fin d → Space d => ∏ i : Fin d, g (u i))) :=
            (Finset.measurable_prod Finset.univ (fun i _ => hg_meas.comp (measurable_pi_apply i))).indicator
              (MeasurableSet.univ_pi (fun _ => measurableSet_ball))
          rw [hmp.lintegral_comp_emb e.measurableEmbedding (fun p =>
            B1.indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
            Bd.indicator (fun u => ∏ i : Fin d, g (u i)) p.2),
            lintegral_prod_mul h1.aemeasurable h2.aemeasurable,
            lintegral_indicator measurableSet_ball, setLIntegral_one,
            lintegral_indicator (MeasurableSet.univ_pi (fun _ => measurableSet_ball)),
            lintegral_pi_prod_ball g hg_meas]
      _ = ENNReal.ofReal (2 ^ d * (d : ℝ) ^ d * kappa d ^ (d + 1)) := by
          rw [volume_ball_eq hd0 0 1 zero_le_one, one_pow, one_mul,
            lintegral_inv_norm_pow hd,
            ← ENNReal.ofReal_pow (mul_nonneg (Nat.cast_nonneg d) (kappa_pos hd0).le),
            ← ENNReal.ofReal_mul (kappa_pos hd0).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  unfold Mval
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity) (by positivity))
    (pow_nonneg (kappa_pos hd0).le (d + 1)))] at hreal
  exact hreal

private lemma Cval_le_bound {d : ℕ} (hd : 2 ≤ d) :
    Cval d ≤ (2 * Real.exp 1) ^ d * kappa d := by
  have hd0 : 0 < d := by omega
  unfold Cval
  rw [if_neg hd0.ne']
  have hM := Mval_le_bound hd
  have hk_pos : 0 < kappa d := kappa_pos hd0
  have hfac_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
  have hpow_le_exp : ((d : ℝ) ^ d) / (d.factorial : ℝ) ≤ Real.exp 1 ^ d := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (d : ℝ) by positivity) (d + 1)
    have hterm : ((d : ℝ) ^ d) / (d.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (d + 1), ((d : ℝ) ^ i) / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => ((d : ℝ) ^ i) / (i.factorial : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self d))
    have hexp : Real.exp (d : ℝ) = Real.exp 1 ^ d := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  have hfac_eq : ((d + 1).factorial : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ d
  have hd_le : (d : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_succ d
  calc ((d : ℝ) / ((d + 1).factorial : ℝ)) * (Mval d d / kappa d ^ d)
      ≤ ((d : ℝ) / ((d + 1).factorial : ℝ)) *
          ((2 ^ d * (d : ℝ) ^ d * kappa d ^ (d + 1)) / kappa d ^ d) := by gcongr
    _ = ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) * (2 ^ d * (((d : ℝ) ^ d) / (d.factorial : ℝ)) * kappa d) := by
        rw [hfac_eq, pow_succ]
        have hk_ne : kappa d ^ d ≠ 0 := (pow_pos hk_pos d).ne'
        have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hfd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
        field_simp
    _ ≤ 1 * (2 ^ d * Real.exp 1 ^ d * kappa d) := by gcongr
    _ = (2 * Real.exp 1) ^ d * kappa d := by rw [one_mul, mul_pow]

private lemma gamma_half_ge_half_factorial (d : ℕ) :
    (1 / 2 : ℝ) * ((d / 2).factorial : ℝ) ≤ Real.Gamma ((d : ℝ) / 2 + 1) := by
  rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
  · have hdiv : (2 * m) / 2 = m := by omega
    have hcast : ((2 * m : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 1 := by push_cast; ring
    rw [hdiv, hcast, Real.Gamma_nat_eq_factorial]
    have hpos : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
    linarith
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hcast : ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 3 / 2 := by push_cast; ring
    rw [hdiv, hcast]
    clear hdiv hcast
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one]
      have h32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
      rw [h32]
      have h1pi : (1 : ℝ) ≤ √Real.pi := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
      linarith
    | succ m ih =>
      have hstep : Real.Gamma (((m + 1 : ℕ) : ℝ) + 3 / 2) =
          ((m : ℝ) + 3 / 2) * Real.Gamma ((m : ℝ) + 3 / 2) := by
        rw [show ((m + 1 : ℕ) : ℝ) + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
      rw [hstep, Nat.factorial_succ, Nat.cast_mul]
      have hle : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 3 / 2 := by push_cast; linarith
      calc (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))
          = ((m + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (m.factorial : ℝ)) := by ring
        _ ≤ ((m : ℝ) + 3 / 2) * Real.Gamma ((m : ℝ) + 3 / 2) :=
            mul_le_mul hle ih (by positivity) (by positivity)

private lemma tendsto_Cval_zero : Tendsto Cval atTop (𝓝 0) := by
  let A : ℝ := (2 * Real.exp 1 * √Real.pi) ^ 2
  have hA_ge1 : 1 ≤ 2 * Real.exp 1 * √Real.pi := by
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hpi : 1 ≤ √Real.pi := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
    nlinarith
  have hlim_fac : Tendsto (fun m : ℕ => (2 * A) * (A ^ m / (m.factorial : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.summable_pow_div_factorial A).tendsto_atTop_zero
    simpa using tendsto_const_nhds.mul h0
  have hdiv2 : Tendsto (fun d : ℕ => d / 2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun d hd => by omega⟩
  have hlim_upper : Tendsto (fun d : ℕ => (2 * A) * (A ^ (d / 2) / ((d / 2).factorial : ℝ)))
      atTop (𝓝 0) := hlim_fac.comp hdiv2
  refine squeeze_zero' ?_ ?_ hlim_upper
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    exact (Cval_pos (by omega)).le
  · filter_upwards [Filter.eventually_ge_atTop 2] with d hd
    have hd0 : 0 < d := by omega
    have hC := Cval_le_bound hd
    rw [kappa_eq hd0] at hC
    have hG := gamma_half_ge_half_factorial d
    have hnum_le : (2 * Real.exp 1 * √Real.pi) ^ d ≤ A * A ^ (d / 2) := by
      have hd_le : d ≤ 2 * (d / 2) + 2 := by omega
      calc (2 * Real.exp 1 * √Real.pi) ^ d
          ≤ (2 * Real.exp 1 * √Real.pi) ^ (2 * (d / 2) + 2) :=
            pow_le_pow_right₀ hA_ge1 hd_le
        _ = (2 * Real.exp 1 * √Real.pi) ^ 2 * ((2 * Real.exp 1 * √Real.pi) ^ 2) ^ (d / 2) := by
            rw [pow_add, pow_mul]; ring
        _ = A * A ^ (d / 2) := rfl
    have hfac_pos : (0 : ℝ) < ((d / 2).factorial : ℝ) := by positivity
    have hG_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    calc Cval d ≤ (2 * Real.exp 1) ^ d * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := hC
      _ = (2 * Real.exp 1 * √Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
          rw [← mul_div_assoc, ← mul_pow]
      _ ≤ (A * A ^ (d / 2)) / ((1 / 2 : ℝ) * ((d / 2).factorial : ℝ)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hG
      _ = (2 * A) * (A ^ (d / 2) / ((d / 2).factorial : ℝ)) := by field_simp

end MO235288

theorem OMA.solution : type_of% @OMA.S_mo_235288.main := by
  refine ⟨MO235288.Cval, fun d hd => ⟨MO235288.Cval_pos hd, fun r hr => MO235288.tendsto_ratio hd r hr⟩,
    MO235288.tendsto_Cval_zero⟩
