import OMAStatements.S_mo_166247

-- Reduction mo-166247.R1 of Simultaneous analytic continuation of Dirichlet eigenfunctions
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of MO 166247 via harmonic lifting and compact-boundary real-analytic gluing

For each Dirichlet eigenfunction `phi_j` on `D subset R^d` with eigenvalue `lambda_j > 0`,
the lifted function `psi_j(x, t) = phi_j(x) * cosh(sqrt(lambda_j) * t)` is harmonic on the
fixed cylinder `D x (-1, 1) subset R^(d+1)`, continuous on `(closure D) x (-1, 1)`, and
vanishes on `(frontier D) x (-1, 1)`. Thus both the elliptic operator (the `(d+1)`-dimensional
Laplacian) and the real-analytic boundary hypersurface become completely independent of `j`
and `lambda_j`.

This splits `OMA.S_mo_166247.main` into two orthogonal steps:
* `H1`: interior real-analyticity of harmonic functions on open subsets of `AmbientSpace n`.
* `H2`: uniform local boundary real-analytic extension across `(frontier D) x (-1, 1)` for
  harmonic functions on `D x (-1, 1)` continuous up to and vanishing on `(frontier D) x (-1, 1)`.

In this file we prove the harmonic lifting identity, restriction to `t = 0`, and global
real-analytic gluing on `Metric.thickening eps D` via a finite ball cover of the compact
boundary `frontier D` and the real-analytic identity theorem on convex ball intersections.
-/

namespace OMA.R_mo_166247_R1

open MeasureTheory Set Filter Topology OMA.S_mo_166247

/-- Interior real-analyticity of harmonic functions on open subsets of `AmbientSpace n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (U : Set (AmbientSpace n)) (_ : IsOpen U) (u : AmbientSpace n → ℝ),
    InnerProductSpace.HarmonicOnNhd u U → AnalyticOnNhd ℝ u U

/-- Uniform local boundary real-analytic extension of harmonic functions on `D x (-1, 1)`
continuous up to and vanishing on `(frontier D) x (-1, 1)`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (D : Set (AmbientSpace d))
    (_ : IsOpen D) (_ : IsConnected D) (_ : Bornology.IsBounded D)
    (_ : RealAnalyticBoundary D) (x₀ : AmbientSpace d) (_ : x₀ ∈ frontier D),
    ∃ r : ℝ, 0 < r ∧
      ∀ (u : AmbientSpace (d + 1) → ℝ),
        ContinuousOn u {p : AmbientSpace (d + 1) |
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ closure D ∧ |p (Fin.last d)| < 1} →
        InnerProductSpace.HarmonicOnNhd u {p : AmbientSpace (d + 1) |
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1} →
        (∀ p : AmbientSpace (d + 1),
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ frontier D →
          |p (Fin.last d)| < 1 → u p = 0) →
        ∃ G : AmbientSpace (d + 1) → ℝ,
          AnalyticOnNhd ℝ G
            (Metric.ball
              (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => x₀ i) (0 : ℝ))) r) ∧
          Set.EqOn G u
            (Metric.ball
              (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => x₀ i) (0 : ℝ))) r ∩
              {p : AmbientSpace (d + 1) |
                WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1})

section

private lemma dir_second_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v : E} (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 = iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hcont : Continuous (fun t : ℝ => x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h1 : (fun t : ℝ => deriv (fun s : ℝ => f (x + s • v)) t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => fderiv ℝ f (x + t • v) v) := by
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (x + t • v) := by
      have h0 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
      have h0' : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v), ContDiffAt ℝ 2 f y := by simpa using h0
      exact hcont.continuousAt.eventually h0'
    filter_upwards [hmem] with t ht
    have hdiff : DifferentiableAt ℝ f (x + t • v) := ht.differentiableAt (by simp)
    have hg : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t hg).deriv
  have h2 : iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (x + t • v) v) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h1.deriv_eq
  rw [h2]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      hf.fderiv_right (m := 1) (by norm_num)
    exact hf1.differentiableAt (by simp)
  have hg : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfd0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
    simpa using hfd.hasFDerivAt
  have hcomp := hfd0.comp_hasDerivAt 0 hg
  have hev := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hfun : (fun t : ℝ => fderiv ℝ f (x + t • v) v) =
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ ((fderiv ℝ f) ∘ (fun s : ℝ => x + s • v)) := rfl
  rw [hfun, hev.deriv]
  simp [iteratedFDeriv_two_apply]

private lemma proj_continuous (d : ℕ) :
    Continuous (fun p : AmbientSpace (d + 1) =>
      WithLp.toLp 2 (fun i : Fin d => p i.castSucc)) := by
  have h1 : Continuous (fun p : AmbientSpace (d + 1) => fun i : Fin d => p i.castSucc) :=
    continuous_pi (fun i => (EuclideanSpace.proj i.castSucc).continuous)
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h1

private lemma proj_contDiff (d : ℕ) :
    ContDiff ℝ 2 (fun p : AmbientSpace (d + 1) =>
      WithLp.toLp 2 (fun i : Fin d => p i.castSucc)) := by
  let L : AmbientSpace (d + 1) →L[ℝ] AmbientSpace d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun i : Fin d => EuclideanSpace.proj i.castSucc))
  exact L.contDiff

private lemma embed_analytic (d : ℕ) (x : AmbientSpace d) :
    AnalyticAt ℝ (fun y : AmbientSpace d =>
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) (0 : ℝ))) x := by
  let L : AmbientSpace d →L[ℝ] AmbientSpace (d + 1) :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (fun j : Fin (d + 1) =>
        Fin.lastCases (0 : AmbientSpace d →L[ℝ] ℝ) (fun i : Fin d => EuclideanSpace.proj i) j))
  have hEq : (fun y : AmbientSpace d =>
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) (0 : ℝ))) = fun y => L y := by
    funext y
    apply PiLp.ext
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [L, EuclideanSpace.equiv]
    · simp [L, EuclideanSpace.equiv, EuclideanSpace.proj]
  rw [hEq]
  exact L.analyticAt x

private lemma embed_dist (d : ℕ) (x y : AmbientSpace d) :
    dist (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => x i) (0 : ℝ)))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) (0 : ℝ))) = dist x y := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp

private lemma proj_embed (d : ℕ) (y : AmbientSpace d) :
    (WithLp.toLp 2 (fun i : Fin d =>
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => y k) (0 : ℝ))) i.castSucc) :
      AmbientSpace d) = y := by
  apply PiLp.ext
  intro i
  simp

private lemma proj_add_smul_basis_castSucc (d : ℕ) (p : AmbientSpace (d + 1))
    (i : Fin d) (t : ℝ) :
    WithLp.toLp 2 (fun j : Fin d =>
      (p + t • EuclideanSpace.basisFun (Fin (d + 1)) ℝ i.castSucc) j.castSucc) =
    WithLp.toLp 2 (fun j : Fin d => p j.castSucc) +
      t • EuclideanSpace.basisFun (Fin d) ℝ i := by
  apply PiLp.ext
  intro j
  simp [EuclideanSpace.basisFun_apply]

private lemma last_add_smul_basis_castSucc (d : ℕ) (p : AmbientSpace (d + 1))
    (i : Fin d) (t : ℝ) :
    (p + t • EuclideanSpace.basisFun (Fin (d + 1)) ℝ i.castSucc) (Fin.last d) =
      p (Fin.last d) := by
  have hne : Fin.last d ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
  simp [EuclideanSpace.basisFun_apply, hne]

private lemma proj_add_smul_basis_last (d : ℕ) (p : AmbientSpace (d + 1)) (t : ℝ) :
    WithLp.toLp 2 (fun j : Fin d =>
      (p + t • EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d)) j.castSucc) =
    WithLp.toLp 2 (fun j : Fin d => p j.castSucc) := by
  apply PiLp.ext
  intro j
  have hne : j.castSucc ≠ Fin.last d := (Fin.castSucc_lt_last j).ne
  simp [EuclideanSpace.basisFun_apply, hne]

private lemma last_add_smul_basis_last (d : ℕ) (p : AmbientSpace (d + 1)) (t : ℝ) :
    (p + t • EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d)) (Fin.last d) =
      p (Fin.last d) + t := by
  simp [EuclideanSpace.basisFun_apply]

private lemma iteratedDeriv_two_cosh_linear (μ a : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.cosh (μ * (a + t))) 0 = μ ^ 2 * Real.cosh (μ * a) := by
  have h1 : ∀ t : ℝ, deriv (fun s : ℝ => Real.cosh (μ * (a + s))) t =
      Real.sinh (μ * (a + t)) * μ := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => μ * (a + s)) μ t := by
      have h0 : HasDerivAt (fun s : ℝ => a + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add a
      simpa using h0.const_mul μ
    exact (Real.hasDerivAt_cosh (μ * (a + t))).comp t hlin |>.deriv
  have h2 : deriv (fun t : ℝ => Real.sinh (μ * (a + t)) * μ) 0 =
      Real.cosh (μ * (a + 0)) * μ * μ := by
    have hlin : HasDerivAt (fun s : ℝ => μ * (a + s)) μ 0 := by
      have h0 : HasDerivAt (fun s : ℝ => a + s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add a
      simpa using h0.const_mul μ
    exact ((Real.hasDerivAt_sinh (μ * (a + 0))).comp 0 hlin).mul_const μ |>.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv (fun s : ℝ => Real.cosh (μ * (a + s))) =
      fun t : ℝ => Real.sinh (μ * (a + t)) * μ := funext h1
  rw [hfun, h2]
  simp only [add_zero]
  ring

private lemma harmonicOnNhd_lift {d : ℕ} {D : Set (AmbientSpace d)} (hD_open : IsOpen D)
    {φ : AmbientSpace d → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hφ_diff : ContDiffOn ℝ 2 φ D)
    (hφ_eq : ∀ x ∈ D, Laplacian.laplacian φ x = -lam * φ x) :
    InnerProductSpace.HarmonicOnNhd
      (fun p : AmbientSpace (d + 1) =>
        φ (WithLp.toLp 2 (fun i : Fin d => p i.castSucc)) *
          Real.cosh (Real.sqrt lam * p (Fin.last d)))
      {p : AmbientSpace (d + 1) |
        WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1} := by
  let Ω : Set (AmbientSpace (d + 1)) :=
    {p : AmbientSpace (d + 1) |
      WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1}
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {p : AmbientSpace (d + 1) |
        WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D} :=
      hD_open.preimage (proj_continuous d)
    have h2 : IsOpen {p : AmbientSpace (d + 1) | |p (Fin.last d)| < 1} :=
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (Fin.last d)).continuous) continuous_const
    exact h1.inter h2
  have hψ_diff : ∀ p ∈ Ω, ContDiffAt ℝ 2
      (fun q : AmbientSpace (d + 1) =>
        φ (WithLp.toLp 2 (fun i : Fin d => q i.castSucc)) *
          Real.cosh (Real.sqrt lam * q (Fin.last d))) p := by
    intro p hp
    have hφ_at : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (fun i : Fin d => p i.castSucc)) :=
      hφ_diff.contDiffAt (hD_open.mem_nhds hp.1)
    have hcomp1 : ContDiffAt ℝ 2
        (fun q : AmbientSpace (d + 1) => φ (WithLp.toLp 2 (fun i : Fin d => q i.castSucc))) p :=
      hφ_at.comp p (proj_contDiff d).contDiffAt
    have hlast : ContDiffAt ℝ 2 (fun q : AmbientSpace (d + 1) => q (Fin.last d)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last d)).contDiff.contDiffAt
    have hcomp2 : ContDiffAt ℝ 2
        (fun q : AmbientSpace (d + 1) => Real.cosh (Real.sqrt lam * q (Fin.last d))) p :=
      (Real.contDiff_cosh.contDiffAt).comp p (contDiffAt_const.mul hlast)
    exact hcomp1.mul hcomp2
  have hψ_lap : ∀ p ∈ Ω, Laplacian.laplacian
      (fun q : AmbientSpace (d + 1) =>
        φ (WithLp.toLp 2 (fun i : Fin d => q i.castSucc)) *
          Real.cosh (Real.sqrt lam * q (Fin.last d))) p = 0 := by
    intro p hp
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)]
    dsimp only
    rw [Fin.sum_univ_castSucc]
    have hφ_at : ContDiffAt ℝ 2 φ (WithLp.toLp 2 (fun i : Fin d => p i.castSucc)) :=
      hφ_diff.contDiffAt (hD_open.mem_nhds hp.1)
    have hsum : ∑ i : Fin d, iteratedFDeriv ℝ 2
        (fun q : AmbientSpace (d + 1) =>
          φ (WithLp.toLp 2 (fun j : Fin d => q j.castSucc)) *
            Real.cosh (Real.sqrt lam * q (Fin.last d))) p
        ![EuclideanSpace.basisFun (Fin (d + 1)) ℝ i.castSucc,
          EuclideanSpace.basisFun (Fin (d + 1)) ℝ i.castSucc] =
        Laplacian.laplacian φ (WithLp.toLp 2 (fun j : Fin d => p j.castSucc)) *
          Real.cosh (Real.sqrt lam * p (Fin.last d)) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
        (EuclideanSpace.basisFun (Fin d) ℝ)]
      dsimp only
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← dir_second_deriv (hψ_diff p hp), ← dir_second_deriv hφ_at]
      have hfun : (fun t : ℝ =>
          φ (WithLp.toLp 2 (fun j : Fin d =>
            (p + t • EuclideanSpace.basisFun (Fin (d + 1)) ℝ i.castSucc) j.castSucc)) *
            Real.cosh (Real.sqrt lam *
              (p + t • EuclideanSpace.basisFun (Fin (d + 1)) ℝ i.castSucc) (Fin.last d))) =
          (fun t : ℝ =>
            Real.cosh (Real.sqrt lam * p (Fin.last d)) *
              φ (WithLp.toLp 2 (fun j : Fin d => p j.castSucc) +
                t • EuclideanSpace.basisFun (Fin d) ℝ i)) := by
        funext t
        rw [proj_add_smul_basis_castSucc, last_add_smul_basis_castSucc, mul_comm]
      have hcd_line : ContDiffAt ℝ 2
          (fun t : ℝ => φ (WithLp.toLp 2 (fun j : Fin d => p j.castSucc) +
            t • EuclideanSpace.basisFun (Fin d) ℝ i)) 0 := by
        have hlin : ContDiff ℝ 2 (fun t : ℝ =>
            WithLp.toLp 2 (fun j : Fin d => p j.castSucc) +
              t • EuclideanSpace.basisFun (Fin d) ℝ i) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hφ_at0 : ContDiffAt ℝ 2 φ
            (WithLp.toLp 2 (fun j : Fin d => p j.castSucc) +
              (0 : ℝ) • EuclideanSpace.basisFun (Fin d) ℝ i) := by
          simpa using hφ_at
        exact hφ_at0.comp 0 hlin.contDiffAt
      rw [hfun, iteratedDeriv_const_mul (hf := hcd_line), mul_comm]
    have hlast_term : iteratedFDeriv ℝ 2
        (fun q : AmbientSpace (d + 1) =>
          φ (WithLp.toLp 2 (fun j : Fin d => q j.castSucc)) *
            Real.cosh (Real.sqrt lam * q (Fin.last d))) p
        ![EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d),
          EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d)] =
        φ (WithLp.toLp 2 (fun j : Fin d => p j.castSucc)) *
          (lam * Real.cosh (Real.sqrt lam * p (Fin.last d))) := by
      rw [← dir_second_deriv (hψ_diff p hp)]
      have hfun : (fun t : ℝ =>
          φ (WithLp.toLp 2 (fun j : Fin d =>
            (p + t • EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d)) j.castSucc)) *
            Real.cosh (Real.sqrt lam *
              (p + t • EuclideanSpace.basisFun (Fin (d + 1)) ℝ (Fin.last d)) (Fin.last d))) =
          (fun t : ℝ =>
            φ (WithLp.toLp 2 (fun j : Fin d => p j.castSucc)) *
              Real.cosh (Real.sqrt lam * (p (Fin.last d) + t))) := by
        funext t
        rw [proj_add_smul_basis_last, last_add_smul_basis_last]
      have hcd_cosh : ContDiffAt ℝ 2
          (fun t : ℝ => Real.cosh (Real.sqrt lam * (p (Fin.last d) + t))) 0 :=
        (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.add contDiff_id))).contDiffAt
      rw [hfun, iteratedDeriv_const_mul (hf := hcd_cosh), iteratedDeriv_two_cosh_linear,
        Real.sq_sqrt hlam.le]
    rw [hsum, hlast_term, hφ_eq _ hp.1]
    ring
  intro p hp
  refine ⟨hψ_diff p hp, ?_⟩
  filter_upwards [hΩ_open.mem_nhds hp] with q hq
  exact hψ_lap q hq

private lemma segment_meets_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD_open : IsOpen D) {z y : E} (hz : z ∈ D) (hy : y ∉ D) :
    ∃ w ∈ frontier D, dist y w ≤ dist y z := by
  let γ : ℝ → E := fun t => (1 - t) • z + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  by_contra hno
  push Not at hno
  have hsub : γ '' Icc (0 : ℝ) 1 ⊆ D ∪ (closure D)ᶜ := by
    rintro w ⟨t, ht, rfl⟩
    by_cases hw : γ t ∈ D
    · exact Or.inl hw
    · right
      intro hcl
      have hfr : γ t ∈ frontier D := ⟨hcl, by rwa [hD_open.interior_eq]⟩
      have hdist : dist y (γ t) ≤ dist y z := by
        have hdiff : y - γ t = (1 - t) • (y - z) := by
          simp only [γ]
          module
        rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
      exact (hno (γ t) hfr).not_ge hdist
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    (isConnected_Icc (show (0 : ℝ) ≤ 1 by norm_num)).isPreconnected.image γ hγ_cont.continuousOn
  have hne : ((γ '' Icc (0 : ℝ) 1) ∩ D).Nonempty :=
    ⟨z, ⟨0, ⟨le_rfl, by norm_num⟩, by simp [γ]⟩, hz⟩
  have hdisj : Disjoint D (closure D)ᶜ :=
    Set.disjoint_left.mpr (fun x hx hxc => hxc (subset_closure hx))
  have hle : γ '' Icc (0 : ℝ) 1 ⊆ D :=
    hconn.subset_left_of_subset_union hD_open isClosed_closure.isOpen_compl hdisj hsub hne
  exact hy (hle ⟨1, ⟨by norm_num, le_rfl⟩, by simp [γ]⟩)

private lemma glue_real_analytic {d : ℕ} {D : Set (AmbientSpace d)}
    (hD_open : IsOpen D) (hD_conn : IsConnected D) (hD_bdd : Bornology.IsBounded D)
    (r : AmbientSpace d → ℝ) (hr : ∀ x ∈ frontier D, 0 < r x) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ f : AmbientSpace d → ℝ,
        AnalyticOnNhd ℝ f D →
        (∀ x ∈ frontier D, ∃ g : AmbientSpace d → ℝ,
          AnalyticOnNhd ℝ g (Metric.ball x (r x)) ∧ Set.EqOn g f (Metric.ball x (r x) ∩ D)) →
        ∃ F : AmbientSpace d → ℝ,
          AnalyticOnNhd ℝ F (Metric.thickening ε D) ∧ Set.EqOn F f D := by
  open scoped Classical in
  by_cases hfr_empty : frontier D = ∅
  · refine ⟨1, by norm_num, fun f hf _ => ?_⟩
    have hcl : IsClosed D := by
      rw [← frontier_subset_iff_isClosed, hfr_empty]
      exact empty_subset D
    have hD_univ : D = Set.univ :=
      isClopen_iff.mp ⟨hcl, hD_open⟩ |>.resolve_left hD_conn.nonempty.ne_empty
    refine ⟨f, ?_, Set.eqOn_refl f D⟩
    intro y _
    exact hf y (hD_univ ▸ Set.mem_univ y)
  · have hfr_compact : IsCompact (frontier D) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_frontier
        (hD_bdd.closure.subset frontier_subset_closure)
    have hcover : frontier D ⊆ ⋃ x ∈ frontier D, Metric.ball x (r x / 4) := by
      intro x hx
      exact Set.mem_biUnion hx (Metric.mem_ball_self (by linarith [hr x hx]))
    obtain ⟨S0, hS0_sub, hS0_fin, hS0_cov⟩ :=
      hfr_compact.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball) hcover
    let S : Finset (AmbientSpace d) := hS0_fin.toFinset
    have hS_sub : ∀ x ∈ S, x ∈ frontier D := fun x hx =>
      hS0_sub ((Set.Finite.mem_toFinset hS0_fin).mp hx)
    have hS_cov : frontier D ⊆ ⋃ x ∈ S, Metric.ball x (r x / 4) := by
      intro x hx
      obtain ⟨y, hyS0, hxy⟩ := Set.mem_iUnion₂.mp (hS0_cov hx)
      exact Set.mem_biUnion ((Set.Finite.mem_toFinset hS0_fin).mpr hyS0) hxy
    have hS_ne : S.Nonempty := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hfr_empty
      obtain ⟨y, hyS, _⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
      exact ⟨y, hyS⟩
    let δ : ℝ := S.inf' hS_ne (fun x => r x / 4)
    have hδ_pos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      linarith [hr x (hS_sub x hx)]
    have hδ_le : ∀ x ∈ S, δ ≤ r x / 4 := fun x hx => Finset.inf'_le (fun z => r z / 4) hx
    refine ⟨δ, hδ_pos, fun f hf hloc => ?_⟩
    choose g hg_an hg_eq using fun x : S => hloc x.1 (hS_sub x.1 x.2)
    have hcov_thick : ∀ y ∈ Metric.thickening δ D, y ∉ D →
        ∃ x : S, y ∈ Metric.ball x.1 (r x.1 / 2) := by
      intro y hy hyD
      obtain ⟨z, hzD, hzy⟩ := Metric.mem_thickening_iff.mp hy
      obtain ⟨w, hwfr, hdw⟩ := segment_meets_frontier hD_open hzD hyD
      obtain ⟨x, hxS, hwx⟩ := Set.mem_iUnion₂.mp (hS_cov hwfr)
      refine ⟨⟨x, hxS⟩, ?_⟩
      rw [Metric.mem_ball] at hwx ⊢
      have hle : δ ≤ r x / 4 := hδ_le x hxS
      calc dist y x ≤ dist y w + dist w x := dist_triangle y w x
        _ < δ + r x / 4 := add_lt_add (lt_of_le_of_lt hdw hzy) hwx
        _ ≤ r x / 4 + r x / 4 := by linarith
        _ = r x / 2 := by ring
    let F : AmbientSpace d → ℝ := fun y =>
      if y ∈ D then f y
      else if h : ∃ x : S, y ∈ Metric.ball x.1 (r x.1 / 2) then g (Classical.choose h) y
      else 0
    have hagree : ∀ (x₁ x₂ : S) (w : AmbientSpace d),
        w ∈ Metric.thickening δ D →
        w ∈ Metric.ball x₁.1 (r x₁.1 / 2) →
        w ∈ Metric.ball x₂.1 (r x₂.1 / 2) →
        g x₁ w = g x₂ w := by
      intro x₁ x₂ w hw hw1 hw2
      obtain ⟨z, hzD, hwz⟩ := Metric.mem_thickening_iff.mp hw
      have hz1 : z ∈ Metric.ball x₁.1 (r x₁.1) := by
        rw [Metric.mem_ball] at hw1 ⊢
        calc dist z x₁.1 ≤ dist z w + dist w x₁.1 := dist_triangle z w x₁.1
          _ = dist w z + dist w x₁.1 := by rw [dist_comm]
          _ < δ + r x₁.1 / 2 := add_lt_add hwz hw1
          _ ≤ r x₁.1 / 4 + r x₁.1 / 2 := by linarith [hδ_le x₁.1 x₁.2]
          _ < r x₁.1 := by linarith [hr x₁.1 (hS_sub x₁.1 x₁.2)]
      have hz2 : z ∈ Metric.ball x₂.1 (r x₂.1) := by
        rw [Metric.mem_ball] at hw2 ⊢
        calc dist z x₂.1 ≤ dist z w + dist w x₂.1 := dist_triangle z w x₂.1
          _ = dist w z + dist w x₂.1 := by rw [dist_comm]
          _ < δ + r x₂.1 / 2 := add_lt_add hwz hw2
          _ ≤ r x₂.1 / 4 + r x₂.1 / 2 := by linarith [hδ_le x₂.1 x₂.2]
          _ < r x₂.1 := by linarith [hr x₂.1 (hS_sub x₂.1 x₂.2)]
      let U₁₂ : Set (AmbientSpace d) := Metric.ball x₁.1 (r x₁.1) ∩ Metric.ball x₂.1 (r x₂.1)
      have hU_conn : IsPreconnected U₁₂ :=
        ((convex_ball x₁.1 (r x₁.1)).inter (convex_ball x₂.1 (r x₂.1))).isPreconnected
      have hU_open : IsOpen (U₁₂ ∩ D) :=
        (Metric.isOpen_ball.inter Metric.isOpen_ball).inter hD_open
      have hev : g x₁ =ᶠ[𝓝 z] g x₂ := by
        filter_upwards [hU_open.mem_nhds ⟨⟨hz1, hz2⟩, hzD⟩] with u hu
        rw [hg_eq x₁ ⟨hu.1.1, hu.2⟩, hg_eq x₂ ⟨hu.1.2, hu.2⟩]
      have hwU : w ∈ U₁₂ := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball] at hw1 ⊢; linarith [hr x₁.1 (hS_sub x₁.1 x₁.2)]
        · rw [Metric.mem_ball] at hw2 ⊢; linarith [hr x₂.1 (hS_sub x₂.1 x₂.2)]
      exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        ((hg_an x₁).mono inter_subset_left) ((hg_an x₂).mono inter_subset_right)
        hU_conn ⟨hz1, hz2⟩ hev hwU
    refine ⟨F, ?_, fun y hy => by simp [F, hy]⟩
    intro y hy
    by_cases hyD : y ∈ D
    · refine (hf y hyD).congr ?_
      filter_upwards [hD_open.mem_nhds hyD] with w hw
      simp [F, hw]
    · obtain ⟨x₁, hx₁⟩ := hcov_thick y hy hyD
      have hV_open : IsOpen (Metric.ball x₁.1 (r x₁.1 / 2) ∩ Metric.thickening δ D) :=
        Metric.isOpen_ball.inter Metric.isOpen_thickening
      have hy_ball : y ∈ Metric.ball x₁.1 (r x₁.1) := by
        rw [Metric.mem_ball] at hx₁ ⊢; linarith [hr x₁.1 (hS_sub x₁.1 x₁.2)]
      refine (hg_an x₁ y hy_ball).congr ?_
      filter_upwards [hV_open.mem_nhds ⟨hx₁, hy⟩] with w ⟨hw1, hwth⟩
      by_cases hwD : w ∈ D
      · have hw1' : w ∈ Metric.ball x₁.1 (r x₁.1) := by
          rw [Metric.mem_ball] at hw1 ⊢; linarith [hr x₁.1 (hS_sub x₁.1 x₁.2)]
        simp only [F, hwD, ↓reduceIte]
        exact hg_eq x₁ ⟨hw1', hwD⟩
      · have hex : ∃ x : S, w ∈ Metric.ball x.1 (r x.1 / 2) := ⟨x₁, hw1⟩
        simp only [F, hwD, ↓reduceIte, hex, ↓reduceDIte]
        exact hagree x₁ (Classical.choose hex) w hwth hw1 (Classical.choose_spec hex)

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_166247.main := by
  intro hH1 hH2 d hd D hD_open hD_conn hD_bdd _hD_reg hD_an φ eigenvalues hbasis
  open scoped Classical in
  have hr_ex : ∀ x₀ : AmbientSpace d, x₀ ∈ frontier D → ∃ r : ℝ, 0 < r ∧
      ∀ (u : AmbientSpace (d + 1) → ℝ),
        ContinuousOn u {p : AmbientSpace (d + 1) |
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ closure D ∧ |p (Fin.last d)| < 1} →
        InnerProductSpace.HarmonicOnNhd u {p : AmbientSpace (d + 1) |
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1} →
        (∀ p : AmbientSpace (d + 1),
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ frontier D →
          |p (Fin.last d)| < 1 → u p = 0) →
        ∃ G : AmbientSpace (d + 1) → ℝ,
          AnalyticOnNhd ℝ G
            (Metric.ball
              (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => x₀ i) (0 : ℝ))) r) ∧
          Set.EqOn G u
            (Metric.ball
              (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => x₀ i) (0 : ℝ))) r ∩
              {p : AmbientSpace (d + 1) |
                WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1}) :=
    fun x₀ hx₀ => hH2 d hd D hD_open hD_conn hD_bdd hD_an x₀ hx₀
  let r : AmbientSpace d → ℝ := fun x₀ =>
    if hx : x₀ ∈ frontier D then Classical.choose (hr_ex x₀ hx) else 1
  have hr_pos : ∀ x₀ ∈ frontier D, 0 < r x₀ := by
    intro x₀ hx₀
    simp only [r, hx₀, ↓reduceDIte]
    exact (Classical.choose_spec (hr_ex x₀ hx₀)).1
  obtain ⟨ε, hε_pos, hglue⟩ := glue_real_analytic hD_open hD_conn hD_bdd r hr_pos
  refine ⟨ε, hε_pos, fun j => ?_⟩
  rcases hbasis with ⟨hlam0, _, hmono, heig, _⟩
  rcases heig j with ⟨hφ_cont, hφ_diff, hφ_lap, hφ_zero⟩
  have hlamj : 0 < eigenvalues j := lt_of_lt_of_le hlam0 (hmono (Nat.zero_le j))
  let ψ : AmbientSpace (d + 1) → ℝ := fun p =>
    φ j (WithLp.toLp 2 (fun i : Fin d => p i.castSucc)) *
      Real.cosh (Real.sqrt (eigenvalues j) * p (Fin.last d))
  have hψ_harm : InnerProductSpace.HarmonicOnNhd ψ
      {p : AmbientSpace (d + 1) |
        WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1} :=
    harmonicOnNhd_lift hD_open hlamj hφ_diff hφ_lap
  have hΩ_open : IsOpen {p : AmbientSpace (d + 1) |
      WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1} :=
    (hD_open.preimage (proj_continuous d)).inter
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (Fin.last d)).continuous) continuous_const)
  have hψ_an : AnalyticOnNhd ℝ ψ
      {p : AmbientSpace (d + 1) |
        WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1} :=
    hH1 (d + 1) _ hΩ_open ψ hψ_harm
  have hφ_an : AnalyticOnNhd ℝ (φ j) D := by
    intro y hy
    have hy_in : WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) (0 : ℝ)) ∈
        {p : AmbientSpace (d + 1) |
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1} := by
      refine ⟨?_, by simp⟩
      simpa [proj_embed d y] using hy
    have hcomp : AnalyticAt ℝ
        (ψ ∘ fun z : AmbientSpace d =>
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => z i) (0 : ℝ))) y :=
      AnalyticAt.comp
        (f := fun z : AmbientSpace d =>
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => z i) (0 : ℝ)))
        (hψ_an _ hy_in) (embed_analytic d y)
    have hEq : (ψ ∘ fun z : AmbientSpace d =>
        WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => z i) (0 : ℝ))) = φ j := by
      funext z
      change φ j (WithLp.toLp 2 (fun i : Fin d =>
          (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => z k) (0 : ℝ))) i.castSucc)) *
        Real.cosh (Real.sqrt (eigenvalues j) *
          (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun k : Fin d => z k) (0 : ℝ))) (Fin.last d)) =
        φ j z
      rw [proj_embed d z]
      simp
    rwa [hEq] at hcomp
  have hψ_cont : ContinuousOn ψ
      {p : AmbientSpace (d + 1) |
        WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ closure D ∧ |p (Fin.last d)| < 1} := by
    have h1 : ContinuousOn (fun p : AmbientSpace (d + 1) =>
        φ j (WithLp.toLp 2 (fun i : Fin d => p i.castSucc)))
        {p : AmbientSpace (d + 1) |
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ closure D ∧ |p (Fin.last d)| < 1} :=
      hφ_cont.comp (proj_continuous d).continuousOn (fun p hp => hp.1)
    have h2 : ContinuousOn (fun p : AmbientSpace (d + 1) =>
        Real.cosh (Real.sqrt (eigenvalues j) * p (Fin.last d)))
        {p : AmbientSpace (d + 1) |
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ closure D ∧ |p (Fin.last d)| < 1} :=
      (Real.continuous_cosh.comp
        (continuous_const.mul (EuclideanSpace.proj (Fin.last d)).continuous)).continuousOn
    exact h1.mul h2
  have hψ_zero : ∀ p : AmbientSpace (d + 1),
      WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ frontier D →
      |p (Fin.last d)| < 1 → ψ p = 0 := by
    intro p hp _
    simp [ψ, hφ_zero hp]
  refine hglue (φ j) hφ_an (fun x₀ hx₀ => ?_)
  have hspec := (Classical.choose_spec (hr_ex x₀ hx₀)).2 ψ hψ_cont hψ_harm hψ_zero
  obtain ⟨G, hG_an, hG_eq⟩ := hspec
  refine ⟨fun z => G (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => z i) (0 : ℝ))),
    ?_, ?_⟩
  · intro y hy
    simp only [r, hx₀, ↓reduceDIte] at hy
    have hy' : WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) (0 : ℝ)) ∈
        Metric.ball
          (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => x₀ i) (0 : ℝ)))
          (Classical.choose (hr_ex x₀ hx₀)) := by
      rw [Metric.mem_ball, embed_dist]
      exact Metric.mem_ball.mp hy
    exact AnalyticAt.comp
      (f := fun z : AmbientSpace d =>
        WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => z i) (0 : ℝ)))
      (hG_an _ hy') (embed_analytic d y)
  · intro y ⟨hyB, hyD⟩
    simp only [r, hx₀, ↓reduceDIte] at hyB
    have hy' : WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => y i) (0 : ℝ)) ∈
        Metric.ball
          (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin d => x₀ i) (0 : ℝ)))
          (Classical.choose (hr_ex x₀ hx₀)) ∩
        {p : AmbientSpace (d + 1) |
          WithLp.toLp 2 (fun i : Fin d => p i.castSucc) ∈ D ∧ |p (Fin.last d)| < 1} := by
      refine ⟨?_, ?_, by simp⟩
      · rw [Metric.mem_ball, embed_dist]
        exact Metric.mem_ball.mp hyB
      · simpa [proj_embed d y] using hyD
    have hval := hG_eq hy'
    dsimp only [ψ] at hval
    rw [proj_embed d y] at hval
    simpa using hval

end OMA.R_mo_166247_R1
