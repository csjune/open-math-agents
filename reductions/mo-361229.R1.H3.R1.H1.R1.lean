import OMAReductions.R_mo_361229_R1_H3_R1

namespace OMA.R_mo_361229_R1_H3_R1_H1_R1

open Filter Topology Polynomial OMA.S_mo_361229

/-- A primitive hypersurface presentation over a perfect field has a geometrically
irreducible generic plane section. -/
def H1 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [AlgebraicGeometry.GeometricallyIrreducible
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))]
    {z : K} (hz : Transcendental k z),
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (Fin.cons Polynomial.X fun i =>
          Polynomial.C (p i 2 / p i 0) + Polynomial.C (p i 1 / p i 0) * Polynomial.X)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))

/-- Spreading out and uniform Lang-Weil point count on fibers of a monic hypersurface
over an integral domain whose generic fiber has a geometrically irreducible generic plane section. -/
def H2 : Prop := ∀ {R k E : Type} [CommRing R] [IsDomain R] [Field k] [Algebra R k]
    [IsFractionRing R k] [Field E] [Algebra k E] {n : ℕ}
    (P₀ : Polynomial (MvPolynomial (Fin (n + 1)) R)) (hP₀ : P₀.Monic)
    (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      ((P₀.map (MvPolynomial.map (algebraMap R k))).map
        (MvPolynomial.aeval (Fin.cons Polynomial.X fun i =>
          Polynomial.C (p i 2 / p i 0) + Polynomial.C (p i 1 / p i 0) * Polynomial.X)).toRingHom)).map
        (algebraMap E (AlgebraicClosure E)))),
    ∃ c : R, c ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (F : Type) [Field F] [Fintype F] [Algebra R F],
        algebraMap R F c ≠ 0 → M ≤ Nat.card F →
        |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) R) ⧸ Ideal.span {P₀}) →ₐ[R] F) : ℝ) /
          (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε

/-- Uniform fiber point counts on primitive integral hypersurface models yield unit
logarithmic closed-point mass on an integer open of a positive-relative-dimensional domain. -/
def H3 : Prop := (∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [AlgebraicGeometry.GeometricallyIrreducible
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))]
    {z : K} (hz : Transcendental k z),
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra R k] [IsFractionRing R k]
        (P₀ : Polynomial (MvPolynomial (Fin (n + 1)) R)),
        P₀.Monic → P₀.map (MvPolynomial.map (algebraMap R k)) = P →
        ∃ c : R, c ≠ 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
          ∀ (F : Type) [Field F] [Fintype F] [Algebra R F],
            algebraMap R F c ≠ 0 → M ≤ Nat.card F →
            |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) R) ⧸ Ideal.span {P₀}) →ₐ[R] F) : ℝ) /
              (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε) →
  ∀ (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (k : ℕ), ringKrullDim A = ((k + 1) + 1 : ℕ) →
    (∀ m : MaximalSpectrum A, ringKrullDim (Localization.AtPrime m.asIdeal) = ((k + 1) + 1 : ℕ)) →
    ∃ w : ℤ, w ≠ 0 ∧
      let T := Localization.Away (w : A)
      Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum T,
        (Nat.card (T ⧸ m.asIdeal) : ℝ) ^ (-((((k + 1) + 1 : ℕ) : ℝ) + t))) / Real.log (1 / t))
        (𝓝[>] (0 : ℝ)) (𝓝 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_361229_R1_H3_R1.H1 := by
  intro bertini count transfer
  apply transfer
  intro k K _ _ _ _ _ _ z hz
  obtain ⟨n, t, y, P, ht, hP, hker, hder, hgen, E, hE, hAlg, p, hind, hparams, hirr⟩ :=
    bertini k K hz
  refine ⟨n, t, y, P, ht, hP, hker, hder, hgen, ?_⟩
  intro R _ _ _ _ P₀ hP₀ hmap
  exact count P₀ hP₀ p hind hparams (by rwa [hmap])

end OMA.R_mo_361229_R1_H3_R1_H1_R1
