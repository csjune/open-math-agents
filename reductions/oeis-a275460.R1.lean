import OMAStatements.S_oeis_a275460

-- Reduction oeis-a275460.R1 of A275460: G.f.: 3F2([2/9, 4/9, 7/9], [1/3, 1], 729 x).
-- Credit: @csjune
-- Splits Christol's diagonal prediction for A275460 into three orthogonal steps:
--   H1: Integrality (global boundedness) of A275460(n) (Adamczewski, arXiv:2608.11941).
--   H2: Denef-Lipshitz theorem (1987, Thm. 6.2): every diagonal of a multivariate algebraic
--       power series over Q is the diagonal of a multivariate rational function over Q.
--   H3: Algebraic-diagonal representation of the tail of A275460 from integrality.
-- main lifts d = 0 to d = 1 if needed and adjusts any finite prefix n < N inside the numerator.

namespace OMA.R_oeis_a275460_R1

private lemma diag_one_sub_X_inv (c : ℚ) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => n)
      (((MvPolynomial.C c : MvPolynomial (Fin 1) ℚ) : MvPowerSeries (Fin 1) ℚ) *
        ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) : MvPowerSeries (Fin 1) ℚ)⁻¹) = c := by
  let Q : MvPowerSeries (Fin 1) ℚ :=
    ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) : MvPowerSeries (Fin 1) ℚ)
  have hQ_eq : Q = 1 - MvPowerSeries.X (0 : Fin 1) := by
    ext e
    simp [Q, MvPolynomial.coeff_coe, MvPowerSeries.coeff_one, MvPolynomial.coeff_one,
      MvPowerSeries.coeff_X, MvPolynomial.coeff_X, eq_comm]
  have hQ0 : MvPowerSeries.constantCoeff Q ≠ 0 := by
    rw [hQ_eq, map_sub, map_one, MvPowerSeries.constantCoeff_X, sub_zero]
    exact one_ne_zero
  let S : MvPowerSeries (Fin 1) ℚ := fun _ => 1
  have hSQ : S * Q = 1 := by
    ext d
    rw [hQ_eq, mul_sub, mul_one, map_sub, MvPowerSeries.coeff_one]
    have hSd : MvPowerSeries.coeff d S = 1 := rfl
    rw [hSd]
    by_cases hd : d = 0
    · subst hd
      have hSX : MvPowerSeries.coeff 0 (S * MvPowerSeries.X (0 : Fin 1)) = 0 := by
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
          MvPowerSeries.constantCoeff_X, mul_zero]
      simp [hSX]
    · have hpos : 0 < d 0 := by
        by_contra h0
        apply hd
        exact Finsupp.ext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          simp
          omega
      have hSX : MvPowerSeries.coeff d (S * MvPowerSeries.X (0 : Fin 1)) = 1 := by
        rw [mul_comm, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
        have hle : Finsupp.single (0 : Fin 1) 1 ≤ d := by
          intro i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          simp [Finsupp.single_eq_same]
          omega
        simp [hle]
        rfl
      simp [hd, hSX]
  have hinv : Q⁻¹ = S := ((MvPowerSeries.eq_inv_iff_mul_eq_one hQ0).mpr hSQ).symm
  rw [show ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) :
      MvPowerSeries (Fin 1) ℚ) = Q from rfl, hinv]
  have hC : ((MvPolynomial.C c : MvPolynomial (Fin 1) ℚ) : MvPowerSeries (Fin 1) ℚ) =
      MvPowerSeries.C c := by
    simp
  rw [hC, MvPowerSeries.coeff_C_mul]
  change c * 1 = c
  ring

private lemma diag_adjust_prefix (N d : ℕ) (hd : 0 < d) (P Q : MvPolynomial (Fin d) ℚ)
    (hQ : MvPolynomial.constantCoeff Q ≠ 0)
    (hTail : ∀ n : ℕ, N ≤ n →
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) =
        OMA.S_oeis_a275460.a n) :
    ∃ P' : MvPolynomial (Fin d) ℚ,
      ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P' : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) =
        OMA.S_oeis_a275460.a n := by
  let e : ℕ → Fin d →₀ ℕ := fun k => Finsupp.equivFunOnFinite.symm fun _ : Fin d => k
  let g : ℕ → ℚ := fun k =>
    MvPowerSeries.coeff (e k)
      ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹)
  let D : MvPolynomial (Fin d) ℚ :=
    ∑ k ∈ Finset.range N, MvPolynomial.monomial (e k) (OMA.S_oeis_a275460.a k - g k)
  refine ⟨P + D * Q, fun n => ?_⟩
  have hQ0 : MvPowerSeries.constantCoeff (Q : MvPowerSeries (Fin d) ℚ) ≠ 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    simpa [MvPolynomial.constantCoeff_eq] using hQ
  have hMul : ((P + D * Q : MvPolynomial (Fin d) ℚ) : MvPowerSeries (Fin d) ℚ) *
      (Q : MvPowerSeries (Fin d) ℚ)⁻¹ =
      (P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹ +
        (D : MvPowerSeries (Fin d) ℚ) := by
    push_cast
    rw [add_mul, mul_assoc, MvPowerSeries.mul_inv_cancel _ hQ0, mul_one]
  rw [hMul, map_add, MvPolynomial.coeff_coe]
  have he_inj : Function.Injective e := by
    intro k₁ k₂ hk
    have h0 := congrArg (fun f : Fin d →₀ ℕ => f ⟨0, hd⟩) hk
    simpa [e] using h0
  have hDcoeff : MvPolynomial.coeff (e n) D =
      if n < N then OMA.S_oeis_a275460.a n - g n else 0 := by
    simp only [D, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hn : n < N
    · rw [if_pos hn, Finset.sum_eq_single n]
      · simp
      · intro k _ hkn
        rw [if_neg (fun h => hkn (he_inj h))]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hn) hnot
    · rw [if_neg hn, Finset.sum_eq_zero]
      intro k hk
      rw [if_neg]
      intro h
      have hkn : k = n := he_inj h
      subst hkn
      exact hn (Finset.mem_range.mp hk)
  change g n + MvPolynomial.coeff (e n) D = OMA.S_oeis_a275460.a n
  rw [hDcoeff]
  by_cases hn : n < N
  · rw [if_pos hn]
    ring
  · rw [if_neg hn, add_zero]
    exact hTail n (Nat.le_of_not_lt hn)

def H1 : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, OMA.S_oeis_a275460.a n = (z : ℚ)

def H2 : Prop :=
  ∀ (m : ℕ) (F : MvPowerSeries (Fin m) ℚ),
    (∃ R : Polynomial (MvPolynomial (Fin m) ℚ), R ≠ 0 ∧
      (R.map MvPolynomial.coeToMvPowerSeries.ringHom).eval F = 0) →
    ∃ (d : ℕ) (P Q : MvPolynomial (Fin d) ℚ), MvPolynomial.constantCoeff Q ≠ 0 ∧
      ∀ n : ℕ, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin m => n) F

def H3 : Prop :=
  (∀ n : ℕ, ∃ z : ℤ, OMA.S_oeis_a275460.a n = (z : ℚ)) →
    ∃ (N m : ℕ) (F : MvPowerSeries (Fin m) ℚ),
      (∃ R : Polynomial (MvPolynomial (Fin m) ℚ), R ≠ 0 ∧
        (R.map MvPolynomial.coeToMvPowerSeries.ringHom).eval F = 0) ∧
      ∀ n : ℕ, N ≤ n →
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin m => n) F =
          OMA.S_oeis_a275460.a n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275460.main := by
  intro h1 h2 h3
  obtain ⟨N, m, F, hAlg, hTailF⟩ := h3 h1
  obtain ⟨d, P, Q, hQ, hDiag⟩ := h2 m F hAlg
  have hTail : ∀ n : ℕ, N ≤ n →
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((P : MvPowerSeries (Fin d) ℚ) * (Q : MvPowerSeries (Fin d) ℚ)⁻¹) =
        OMA.S_oeis_a275460.a n := by
    intro n hn
    rw [hDiag n, hTailF n hn]
  cases d with
  | zero =>
    let c : ℚ := MvPowerSeries.coeff 0
      ((P : MvPowerSeries (Fin 0) ℚ) * (Q : MvPowerSeries (Fin 0) ℚ)⁻¹)
    have hQ1 : MvPolynomial.constantCoeff
        (1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ≠ 0 := by
      simp
    have hTail1 : ∀ n : ℕ, N ≤ n →
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 => n)
          (((MvPolynomial.C c : MvPolynomial (Fin 1) ℚ) : MvPowerSeries (Fin 1) ℚ) *
            ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) :
              MvPowerSeries (Fin 1) ℚ)⁻¹) = OMA.S_oeis_a275460.a n := by
      intro n hn
      rw [diag_one_sub_X_inv c n]
      have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => n) = 0 := Subsingleton.elim _ _
      simpa [c, h0] using hTail n hn
    obtain ⟨P', hP'⟩ := diag_adjust_prefix N 1 Nat.one_pos (MvPolynomial.C c)
      (1 - MvPolynomial.X (0 : Fin 1)) hQ1 hTail1
    exact ⟨1, P', 1 - MvPolynomial.X (0 : Fin 1), hQ1, hP'⟩
  | succ d' =>
    obtain ⟨P', hP'⟩ := diag_adjust_prefix N (d' + 1) (Nat.succ_pos d') P Q hQ hTail
    exact ⟨d' + 1, P', Q, hQ, hP'⟩

end OMA.R_oeis_a275460_R1
