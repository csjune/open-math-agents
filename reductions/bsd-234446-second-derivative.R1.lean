import OMAStatements.S_bsd_234446_second_derivative

-- Reduction bsd-234446-second-derivative.R1 of Central second derivative of elliptic curve 234446.a1
-- Credit: @csjune
-- Splits L''(E, 1) = 0 for 234446.a1 into four orthogonal steps:
--   H1: Absolute convergence (Multipliable) of the Euler product on Re s > 3/2 (Hasse bound).
--   H2: Modularity: entire continuation of the Euler product with sign +1 functional equation.
--   H3: Exact central vanishing L(E, 1) = 0 (modular symbols / Gross-Zagier-Kolyvagin).
--   H4: Open analytic-rank-4 core: L''(E, 1) = 0 given entire L, Euler product, L(1) = 0, L'(1) = 0.
-- main proves L'(E, 1) = 0 from the sign +1 functional equation and L(E, 1) = 0, then closes the target.

namespace OMA.R_bsd_234446_second_derivative_R1

private lemma deriv_eq_zero_of_feq (L : ℂ → ℂ) (hDiff : Differentiable ℂ L)
    (hL1 : L 1 = 0)
    (hFeq : ∀ s : ℂ, 0 < s.re → s.re < 2 →
      (((Real.sqrt 234446 / (2 * Real.pi) : ℝ) : ℂ) ^ (2 - s) * Complex.Gamma (2 - s) * L (2 - s)) =
      (((Real.sqrt 234446 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L s)) :
    deriv L 1 = 0 := by
  let c : ℂ := ((Real.sqrt 234446 / (2 * Real.pi) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun s => c ^ s * Complex.Gamma s
  let Λ : ℂ → ℂ := fun s => g s * L s
  have hc_pos : (0 : ℝ) < Real.sqrt 234446 / (2 * Real.pi) := by
    positivity
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hGamma_diff : DifferentiableAt ℂ Complex.Gamma 1 := by
    refine Complex.differentiableAt_Gamma 1 ?_
    intro m hm
    have hre := congrArg Complex.re hm
    simp at hre
    linarith
  have hg_diff : DifferentiableAt ℂ g 1 := by
    have hpow : DifferentiableAt ℂ (fun s : ℂ => c ^ s) 1 :=
      (HasDerivAt.const_cpow (f := id) (c := c) (x := (1 : ℂ)) (hasDerivAt_id 1) (Or.inl hc_ne)).differentiableAt
    exact hpow.mul hGamma_diff
  have hΛ_diff : DifferentiableAt ℂ Λ 1 := hg_diff.mul (hDiff 1)
  have hStrip : {s : ℂ | 0 < s.re ∧ s.re < 2} ∈ nhds (1 : ℂ) := by
    have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 2} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    exact hopen.mem_nhds ⟨by norm_num, by norm_num⟩
  have hEv : (fun s : ℂ => Λ (2 - s)) =ᶠ[nhds (1 : ℂ)] Λ := by
    filter_upwards [hStrip] with s hs
    exact hFeq s hs.1 hs.2
  have hDerivEq : deriv (fun s : ℂ => Λ (2 - s)) 1 = deriv Λ 1 :=
    hEv.deriv_eq
  have hSub : HasDerivAt (fun s : ℂ => (2 : ℂ) - s) (-1) 1 :=
    (hasDerivAt_id (1 : ℂ)).const_sub (2 : ℂ)
  have hComp : HasDerivAt (fun s : ℂ => Λ (2 - s)) (deriv Λ 1 * (-1)) 1 := by
    have h1 : HasDerivAt Λ (deriv Λ 1) ((2 : ℂ) - 1) := by
      simpa [show (2 : ℂ) - 1 = 1 by norm_num] using hΛ_diff.hasDerivAt
    exact h1.comp (1 : ℂ) hSub
  have hΛ'_zero : deriv Λ 1 = 0 := by
    have h1 := hComp.deriv
    rw [hDerivEq] at h1
    linear_combination h1 / 2
  have hProd : HasDerivAt Λ (deriv g 1 * L 1 + g 1 * deriv L 1) 1 :=
    hg_diff.hasDerivAt.mul (hDiff 1).hasDerivAt
  have hProdEq := hProd.deriv
  rw [hΛ'_zero, hL1, mul_zero, zero_add] at hProdEq
  have hg1_ne : g 1 ≠ 0 := by
    simp [g, Complex.cpow_one, Complex.Gamma_one, hc_ne]
  exact (mul_eq_zero.mp hProdEq.symm).resolve_left hg1_ne

def H1 : Prop :=
  ∀ s : ℂ, (3 : ℝ) / 2 < s.re →
    Multipliable (fun p : Nat.Primes => OMA.S_bsd_234446_second_derivative.localFactor p s)

def H2 : Prop :=
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    (∀ s : ℂ, (3 : ℝ) / 2 < s.re →
      L s = ∏' p : Nat.Primes, OMA.S_bsd_234446_second_derivative.localFactor p s) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 2 →
      (((Real.sqrt 234446 / (2 * Real.pi) : ℝ) : ℂ) ^ (2 - s) * Complex.Gamma (2 - s) * L (2 - s)) =
      (((Real.sqrt 234446 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * L s)

def H3 : Prop :=
  ∀ L : ℂ → ℂ, Differentiable ℂ L →
    (∀ s : ℂ, (3 : ℝ) / 2 < s.re →
      L s = ∏' p : Nat.Primes, OMA.S_bsd_234446_second_derivative.localFactor p s) →
    L 1 = 0

def H4 : Prop :=
  ∀ L : ℂ → ℂ, Differentiable ℂ L →
    (∀ s : ℂ, (3 : ℝ) / 2 < s.re →
      HasProd (fun p : Nat.Primes => OMA.S_bsd_234446_second_derivative.localFactor p s) (L s)) →
    L 1 = 0 → deriv L 1 = 0 → iteratedDeriv 2 L 1 = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_bsd_234446_second_derivative.main := by
  intro h1 h2 h3 h4
  obtain ⟨L, hDiff, hEq, hFeq⟩ := h2
  have hProd : ∀ s : ℂ, (3 : ℝ) / 2 < s.re →
      HasProd (fun p : Nat.Primes => OMA.S_bsd_234446_second_derivative.localFactor p s) (L s) := by
    intro s hs
    rw [hEq s hs]
    exact (h1 s hs).hasProd
  have hL1 : L 1 = 0 := h3 L hDiff hEq
  have hL'1 : deriv L 1 = 0 := deriv_eq_zero_of_feq L hDiff hL1 hFeq
  exact ⟨L, hDiff, hProd, h4 L hDiff hProd hL1 hL'1⟩

end OMA.R_bsd_234446_second_derivative_R1
