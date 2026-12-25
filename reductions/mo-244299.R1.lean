import OMAStatements.S_mo_244299

-- Reduction mo-244299.R1 of Is it clear that y^3=f(x) has bad reduction at 3?
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open AlgebraicGeometry CategoryTheory Limits Polynomial

namespace OMA.R_mo_244299_R1

open OMA.S_mo_244299

/-- Geometric and differential pillar: a smooth proper model over `ℤ_(3)` of `y^3 = f(x)`
(`Squarefree f`, `deg f ≥ 4`) produces a DVR of `ℚ(C)` with uniformizer `3` whose residue field
is transcendental over `𝔽_3` and not isomorphic to `RatFunc F` for any finite field `F` of char 3. -/
def H1 : Prop :=
  ∀ (f : ℚ[X]), Squarefree f → 4 ≤ f.natDegree →
    ∀ (_ : IsDomain (curveRing f)),
    (∃ (𝒳 : Scheme) (π : 𝒳 ⟶ Spec (CommRingCat.of Z3)),
      Smooth π ∧ IsProper π ∧
      ∃ (_ : IsIntegral (pullback π genericPoint)),
        Nonempty (FractionRing (curveRing f) ≃+* (pullback π genericPoint).functionField)) →
    ∃ (R : ValuationSubring (FractionRing (curveRing f))),
      IsDiscreteValuationRing R ∧
      (∃ h3 : (3 : FractionRing (curveRing f)) ∈ R,
        IsLocalRing.maximalIdeal R = Ideal.span {⟨3, h3⟩}) ∧
      (∃ t : IsLocalRing.ResidueField R,
        ∀ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3 : ℤ) ∣ p.coeff i) →
          Polynomial.eval₂ (Int.castRingHom (IsLocalRing.ResidueField R)) t p ≠ 0) ∧
      (∀ (F : Type) [Field F] [Fintype F],
        CharP F 3 → IsEmpty (IsLocalRing.ResidueField R ≃+* RatFunc F))

/-- Ruled residue theorem (Nagata–Ohm) on `ℚ(x)` at `p = 3`: every valuation subring of `RatFunc ℚ`
extending `ℤ_(3)` has residue field either algebraic over `𝔽_3` or isomorphic to `RatFunc F` for
some finite field `F` of characteristic `3`. -/
def H2 : Prop :=
  ∀ (V : ValuationSubring (RatFunc ℚ)),
    (3 : RatFunc ℚ) ∈ V → (3 : RatFunc ℚ)⁻¹ ∉ V →
    (∀ y : IsLocalRing.ResidueField V,
      ∃ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3 : ℤ) ∣ p.coeff i) ∧
        Polynomial.eval₂ (Int.castRingHom (IsLocalRing.ResidueField V)) y p = 0) ∨
    (∃ (F : Type) (_ : Field F) (_ : Fintype F),
      CharP F 3 ∧ Nonempty (IsLocalRing.ResidueField V ≃+* RatFunc F))

/-- Galois and valuation decomposition pillar: every DVR of `ℚ(C)` with uniformizer `3` restricts
to a `3`-adic valuation on `ℚ(x)` over which the residue field extension is purely inseparable
of exponent dividing `3` (`z^3` lies in the base residue field). -/
def H3 : Prop :=
  ∀ (f : ℚ[X]), Squarefree f → 4 ≤ f.natDegree →
    ∀ (_ : IsDomain (curveRing f)) (R : ValuationSubring (FractionRing (curveRing f))),
      IsDiscreteValuationRing R →
      (∃ h3 : (3 : FractionRing (curveRing f)) ∈ R,
        IsLocalRing.maximalIdeal R = Ideal.span {⟨3, h3⟩}) →
      ∃ (V : ValuationSubring (RatFunc ℚ)),
        (3 : RatFunc ℚ) ∈ V ∧ (3 : RatFunc ℚ)⁻¹ ∉ V ∧
        ∃ φ : IsLocalRing.ResidueField V →+* IsLocalRing.ResidueField R,
          ∀ z : IsLocalRing.ResidueField R, z ^ 3 ∈ Set.range φ

section

private lemma curveRing_isDomain {f : ℚ[X]} (hsf : Squarefree f) (hdeg : 4 ≤ f.natDegree) :
    IsDomain (curveRing f) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hf_nu : ¬ IsUnit f := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hf0
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hP_prime : (Ideal.span ({q} : Set ℚ[X])).IsPrime :=
    (Ideal.span_singleton_prime hq_prime.ne_zero).mpr hq_prime
  let g : ℚ[X][X] := X ^ 3 - C f
  have hg_monic : g.Monic := by
    dsimp only [g]
    exact Polynomial.monic_X_pow_sub_C f (by decide)
  have hg_natDeg : g.natDegree = 3 := by
    dsimp only [g]
    exact Polynomial.natDegree_X_pow_sub_C
  have hg_deg : g.degree = 3 := by
    rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, hg_natDeg]
    rfl
  have hg_irr : Irreducible g := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ hg_monic.isPrimitive
    · rw [hg_monic.leadingCoeff]
      exact hP_prime.one_notMem
    · intro n hn
      rw [hg_deg] at hn
      have hn3 : n < 3 := by exact_mod_cast hn
      dsimp only [g]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hne : n ≠ 3 := by omega
      simp only [if_neg hne, zero_sub]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [ite_true]
        exact Ideal.mem_span_singleton.mpr (dvd_neg.mpr hq_dvd)
      · simp only [if_neg hn0, neg_zero]
        exact Ideal.zero_mem _
    · rw [hg_deg]
      decide
    · dsimp only [g]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp only [show (0 : ℕ) ≠ 3 by decide, ite_false, ite_true, zero_sub]
      rw [Ideal.span_singleton_pow, Ideal.neg_mem_iff, Ideal.mem_span_singleton]
      intro hq2
      rw [pow_two] at hq2
      exact hq_irr.not_isUnit (hsf q hq2)
  have hg_prime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  have hI_prime : (Ideal.span ({g} : Set ℚ[X][X])).IsPrime :=
    (Ideal.span_singleton_prime hg_prime.ne_zero).mpr hg_prime
  exact Ideal.Quotient.isDomain (Ideal.span ({g} : Set ℚ[X][X]))

private lemma three_eq_zero_of_char3 {A : Type*} [CommRing A] [CharP A 3] : (3 : A) = 0 := by
  exact_mod_cast CharP.cast_eq_zero A 3

private lemma add_cube_of_three_eq_zero {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (a b : A) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  linear_combination (a ^ 2 * b + a * b ^ 2) * h3

private lemma sub_cube_of_three_eq_zero {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (a b : A) :
    (a - b) ^ 3 = a ^ 3 - b ^ 3 := by
  linear_combination (-a ^ 2 * b + a * b ^ 2) * h3

private lemma residueField_three_eq_zero {K : Type*} [Field K] (R : ValuationSubring K)
    (h3 : (3 : K) ∈ R) (hmax : IsLocalRing.maximalIdeal R = Ideal.span {⟨3, h3⟩}) :
    (3 : IsLocalRing.ResidueField R) = 0 := by
  have hmem : (⟨3, h3⟩ : R) ∈ IsLocalRing.maximalIdeal R := by
    rw [hmax]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hq : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (⟨3, h3⟩ : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hcast : ((⟨3, h3⟩ : R) : R) = (3 : R) := rfl
  rw [hcast, map_ofNat] at hq
  exact hq

private lemma coeff_comp_X_pow_three (p : Polynomial ℤ) (i : ℕ) :
    (p.comp (X ^ 3)).coeff (3 * i) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    by_cases h : n = i
    · subst h; simp
    · have h3 : 3 * n ≠ 3 * i := by omega
      have h3' : 3 * i ≠ 3 * n := Ne.symm h3
      simp [h, h3']

private lemma algebraic_lift_cube {k1 k2 : Type*} [Field k1] [Field k2]
    (φ : k1 →+* k2) (hcube : ∀ z : k2, z ^ 3 ∈ Set.range φ)
    (halg : ∀ y : k1, ∃ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3 : ℤ) ∣ p.coeff i) ∧
      Polynomial.eval₂ (Int.castRingHom k1) y p = 0)
    (t : k2) :
    ∃ q : Polynomial ℤ, (∃ j : ℕ, ¬ (3 : ℤ) ∣ q.coeff j) ∧
      Polynomial.eval₂ (Int.castRingHom k2) t q = 0 := by
  obtain ⟨y, hy⟩ := hcube t
  obtain ⟨p, ⟨i, hi⟩, hp⟩ := halg y
  refine ⟨p.comp (X ^ 3), ⟨3 * i, by rwa [coeff_comp_X_pow_three]⟩, ?_⟩
  rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X, ← hy]
  have hcomp : Int.castRingHom k2 = φ.comp (Int.castRingHom k1) := by
    ext
    simp
  rw [hcomp, ← Polynomial.hom_eval₂, hp, map_zero]

private lemma poly_cube_decomp {F : Type} [Field F] [Fintype F] (hF3 : CharP F 3)
    (p : Polynomial F) :
    ∃ q0 q1 q2 : Polynomial F, p = q0 ^ 3 + q1 ^ 3 * X + q2 ^ 3 * X ^ 2 := by
  have h3F : (3 : F) = 0 := three_eq_zero_of_char3
  have h3P : (3 : Polynomial F) = 0 := by
    have : (3 : Polynomial F) = C (3 : F) := (map_ofNat C 3).symm
    rw [this, h3F, map_zero]
  have hsurj : Function.Surjective (fun a : F => a ^ 3) := by
    apply Finite.injective_iff_surjective.mp
    intro a b hab
    dsimp only at hab
    have hsub : (a - b) ^ 3 = 0 := by
      rw [sub_cube_of_three_eq_zero h3F, hab, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    obtain ⟨a0, a1, a2, rfl⟩ := ih1
    obtain ⟨b0, b1, b2, rfl⟩ := ih2
    refine ⟨a0 + b0, a1 + b1, a2 + b2, ?_⟩
    rw [add_cube_of_three_eq_zero h3P, add_cube_of_three_eq_zero h3P,
      add_cube_of_three_eq_zero h3P]
    ring
  | monomial n c =>
    obtain ⟨d, rfl⟩ := hsurj c
    let base : Polynomial F := C d * X ^ (n / 3)
    have hbase : base ^ 3 = C (d ^ 3) * X ^ (3 * (n / 3)) := by
      dsimp only [base]
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (n / 3) 3]
    have hmon : Polynomial.monomial n (d ^ 3) = C (d ^ 3) * X ^ n :=
      (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [hmon]
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
    · refine ⟨base, 0, 0, ?_⟩
      simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero, hbase]
      have hn : 3 * (n / 3) = n := by omega
      rw [hn]
    · refine ⟨0, base, 0, ?_⟩
      simp only [zero_pow (by decide : 3 ≠ 0), zero_add, zero_mul, add_zero, hbase]
      have hn : n = 3 * (n / 3) + 1 := by omega
      rw [mul_assoc, ← pow_succ]
      conv_lhs => rw [hn]
    · refine ⟨0, 0, base, ?_⟩
      simp only [zero_pow (by decide : 3 ≠ 0), zero_add, zero_mul, hbase]
      have hn : n = 3 * (n / 3) + 2 := by omega
      conv_lhs => rw [hn, pow_add]
      rw [mul_assoc]

private lemma ratFunc_cube_decomp {F : Type} [Field F] [Fintype F] (hF3 : CharP F 3)
    (w : RatFunc F) :
    ∃ a0 a1 a2 : RatFunc F,
      w = a0 ^ 3 + a1 ^ 3 * RatFunc.X + a2 ^ 3 * RatFunc.X ^ 2 := by
  obtain ⟨q0, q1, q2, hq⟩ := poly_cube_decomp hF3 (w.num * w.denom ^ 2)
  let emb : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hd_ne : emb w.denom ≠ 0 := by
    intro h0
    exact RatFunc.denom_ne_zero w (RatFunc.algebraMap_injective F (by simpa [emb] using h0))
  refine ⟨emb q0 / emb w.denom, emb q1 / emb w.denom, emb q2 / emb w.denom, ?_⟩
  have hw : w = emb w.num / emb w.denom := (RatFunc.num_div_denom w).symm
  have hmap := congrArg emb hq
  simp only [map_add, map_mul, map_pow] at hmap
  have hX : emb X = RatFunc.X := RatFunc.algebraMap_X
  rw [hX] at hmap
  conv_lhs => rw [hw]
  have hd3_ne : (emb w.denom) ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne
  apply mul_right_cancel₀ hd3_ne
  calc (emb w.num / emb w.denom) * (emb w.denom) ^ 3
      = emb w.num * (emb w.denom) ^ 2 := by field_simp [hd_ne]
    _ = (emb q0) ^ 3 + (emb q1) ^ 3 * RatFunc.X + (emb q2) ^ 3 * RatFunc.X ^ 2 := hmap
    _ = ((emb q0 / emb w.denom) ^ 3 + (emb q1 / emb w.denom) ^ 3 * RatFunc.X +
          (emb q2 / emb w.denom) ^ 3 * RatFunc.X ^ 2) * (emb w.denom) ^ 3 := by
        field_simp [hd_ne]

private lemma ratFunc_X_not_cube {F : Type} [Field F] (w : RatFunc F) :
    w ^ 3 ≠ RatFunc.X := by
  intro h
  let emb : Polynomial F →+* RatFunc F := algebraMap (Polynomial F) (RatFunc F)
  have hd_ne_p : w.denom ≠ 0 := RatFunc.denom_ne_zero w
  have hd_ne : emb w.denom ≠ 0 := fun h0 =>
    hd_ne_p (RatFunc.algebraMap_injective F (by simpa [emb] using h0))
  have hw : w = emb w.num / emb w.denom := (RatFunc.num_div_denom w).symm
  rw [hw, div_pow] at h
  have hmul : (emb w.num) ^ 3 = RatFunc.X * (emb w.denom) ^ 3 := by
    have hd3 : (emb w.denom) ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne
    exact (div_eq_iff hd3).mp h
  have hpoly : w.num ^ 3 = Polynomial.X * w.denom ^ 3 := by
    apply RatFunc.algebraMap_injective F
    simpa [emb, map_mul, map_pow, RatFunc.algebraMap_X] using hmul
  have hnum_ne : w.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 3 ≠ 0)] at hpoly
    have hX : (Polynomial.X : Polynomial F) ≠ 0 := Polynomial.X_ne_zero
    have hd3 : w.denom ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne_p
    exact mul_ne_zero hX hd3 hpoly.symm
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 3 hd_ne_p),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

private lemma subfield_between_cubes_dichotomy {F : Type} [Field F] [Fintype F]
    (hF3 : CharP F 3) (L : Subfield (RatFunc F))
    (hcubes : ∀ w : RatFunc F, w ^ 3 ∈ L) :
    (∀ w : RatFunc F, w ∈ L) ∨ (∀ u ∈ L, ∃ w : RatFunc F, u = w ^ 3) := by
  by_cases hall : ∀ u ∈ L, ∃ w : RatFunc F, u = w ^ 3
  · exact Or.inr hall
  · left
    push Not at hall
    obtain ⟨u, huL, hunot⟩ := hall
    obtain ⟨a0, a1, a2, hu_eq⟩ := ratFunc_cube_decomp hF3 u
    have h3R : (3 : RatFunc F) = 0 := by
      have h3F : (3 : F) = 0 := three_eq_zero_of_char3
      have : (3 : RatFunc F) = algebraMap F (RatFunc F) 3 :=
        (map_ofNat (algebraMap F (RatFunc F)) 3).symm
      rw [this, h3F, map_zero]
    have hX_mem : RatFunc.X ∈ L := by
      have ha0L : a0 ^ 3 ∈ L := hcubes a0
      have ha1L : a1 ^ 3 ∈ L := hcubes a1
      have ha2L : a2 ^ 3 ∈ L := hcubes a2
      have hsubL : a1 ^ 3 * RatFunc.X + a2 ^ 3 * RatFunc.X ^ 2 ∈ L := by
        have : a1 ^ 3 * RatFunc.X + a2 ^ 3 * RatFunc.X ^ 2 = u - a0 ^ 3 := by
          rw [hu_eq]; ring
        rw [this]
        exact L.sub_mem huL ha0L
      by_cases ha2_zero : a2 = 0
      · have ha1_ne : a1 ≠ 0 := by
          intro h1
          rw [h1, ha2_zero] at hu_eq
          simp only [zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] at hu_eq
          exact hunot a0 hu_eq
        rw [ha2_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] at hsubL
        have hinvL : (a1 ^ 3)⁻¹ ∈ L := L.inv_mem ha1L
        have hmulL := L.mul_mem hinvL hsubL
        have ha13_ne : a1 ^ 3 ≠ 0 := pow_ne_zero 3 ha1_ne
        simpa [← mul_assoc, inv_mul_cancel₀ ha13_ne] using hmulL
      · have ha23_ne : a2 ^ 3 ≠ 0 := pow_ne_zero 3 ha2_zero
        let c : RatFunc F := a1 ^ 3 / a2 ^ 3
        have hcL : c ∈ L := L.div_mem ha1L ha2L
        let v : RatFunc F := RatFunc.X ^ 2 + c * RatFunc.X
        have hvL : v ∈ L := by
          have : v = (a2 ^ 3)⁻¹ * (a1 ^ 3 * RatFunc.X + a2 ^ 3 * RatFunc.X ^ 2) := by
            dsimp only [v, c]
            field_simp [ha23_ne]
            ring
          rw [this]
          exact L.mul_mem (L.inv_mem ha2L) hsubL
        have hX3L : RatFunc.X ^ 3 ∈ L := hcubes RatFunc.X
        have hc3L : c ^ 3 ∈ L := hcubes c
        have hcombL : (RatFunc.X ^ 3 - c ^ 3) * RatFunc.X ∈ L := by
          have hid : (RatFunc.X ^ 3 - c ^ 3) * RatFunc.X =
              v ^ 2 - c ^ 2 * v - 2 * c * RatFunc.X ^ 3 := by
            dsimp only [v]
            ring
          rw [hid]
          refine L.sub_mem (L.sub_mem (L.pow_mem hvL 2) (L.mul_mem (L.pow_mem hcL 2) hvL)) ?_
          have h2L : (2 : RatFunc F) ∈ L := by
            rw [show (2 : RatFunc F) = 1 + 1 by norm_num]
            exact L.add_mem L.one_mem L.one_mem
          exact L.mul_mem (L.mul_mem h2L hcL) hX3L
        have hdenom_ne : RatFunc.X ^ 3 - c ^ 3 ≠ 0 := by
          intro h0
          have hsub0 : (RatFunc.X - c) ^ 3 = 0 := by
            rw [sub_cube_of_three_eq_zero h3R, h0]
          have hXc : RatFunc.X = c := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub0)
          exact ratFunc_X_not_cube (a1 / a2) (by
            rw [div_pow]
            exact hXc.symm)
        have hdenomL : RatFunc.X ^ 3 - c ^ 3 ∈ L := L.sub_mem hX3L hc3L
        have hmulL := L.mul_mem (L.inv_mem hdenomL) hcombL
        simpa [← mul_assoc, inv_mul_cancel₀ hdenom_ne] using hmulL
    intro w
    obtain ⟨b0, b1, b2, rfl⟩ := ratFunc_cube_decomp hF3 w
    exact L.add_mem (L.add_mem (hcubes b0) (L.mul_mem (hcubes b1) hX_mem))
      (L.mul_mem (hcubes b2) (L.pow_mem hX_mem 2))

private lemma iso_ratFunc_of_cube_range {F kR : Type} [Field F] [Fintype F] [Field kR]
    (hF3 : CharP F 3) (h3kR : (3 : kR) = 0)
    (ι : RatFunc F →+* kR) (hcube : ∀ z : kR, z ^ 3 ∈ Set.range ι) :
    Nonempty (kR ≃+* RatFunc F) := by
  classical
  have hι_inj : Function.Injective ι := ι.injective
  let f : kR → RatFunc F := fun z => Classical.choose (hcube z)
  have hf_spec : ∀ z : kR, ι (f z) = z ^ 3 := fun z => Classical.choose_spec (hcube z)
  let ψ : kR →+* RatFunc F :=
    { toFun := f
      map_one' := hι_inj (by rw [hf_spec, map_one, one_pow])
      map_mul' := fun x y => hι_inj (by rw [hf_spec, map_mul, hf_spec, hf_spec, mul_pow])
      map_zero' := hι_inj (by rw [hf_spec, map_zero, zero_pow (by decide : 3 ≠ 0)])
      map_add' := fun x y => hι_inj (by
        rw [hf_spec, map_add, hf_spec, hf_spec, add_cube_of_three_eq_zero h3kR]) }
  have hψ_inj : Function.Injective ψ := ψ.injective
  have hψ_ι : ∀ w : RatFunc F, ψ (ι w) = w ^ 3 := fun w =>
    hι_inj (by change ι (f (ι w)) = ι (w ^ 3); rw [hf_spec, map_pow])
  have hcubes : ∀ w : RatFunc F, w ^ 3 ∈ ψ.fieldRange := fun w =>
    ⟨ι w, hψ_ι w⟩
  rcases subfield_between_cubes_dichotomy hF3 ψ.fieldRange hcubes with hsurj | hcub
  · refine ⟨RingEquiv.ofBijective ψ ⟨hψ_inj, fun w => ?_⟩⟩
    exact hsurj w
  · refine ⟨(RingEquiv.ofBijective ι ⟨hι_inj, fun z => ?_⟩).symm⟩
    obtain ⟨w, hw⟩ := hcub (ψ z) ⟨z, rfl⟩
    refine ⟨w, ?_⟩
    have hcube_eq : (ι w) ^ 3 = z ^ 3 := by
      calc (ι w) ^ 3 = ι (w ^ 3) := (map_pow ι w 3).symm
        _ = ι (ψ z) := by rw [← hw]
        _ = z ^ 3 := hf_spec z
    have hsub : (ι w - z) ^ 3 = 0 := by
      rw [sub_cube_of_three_eq_zero h3kR, hcube_eq, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_244299.main := by
  intro h1 h2 h3 f hsf hdeg hmodel
  have hdom : IsDomain (curveRing f) := curveRing_isDomain hsf hdeg
  obtain ⟨R, hDVR, ⟨h3R, hmaxR⟩, ⟨t, ht_trans⟩, hnot_rat⟩ := h1 f hsf hdeg hdom hmodel
  obtain ⟨V, h3V, h3V_inv, φ, hcube⟩ := h3 f hsf hdeg hdom R hDVR ⟨h3R, hmaxR⟩
  have h3kR : (3 : IsLocalRing.ResidueField R) = 0 := residueField_three_eq_zero R h3R hmaxR
  rcases h2 V h3V h3V_inv with halg | ⟨F, hF_field, hF_fin, hF3, ⟨e⟩⟩
  · obtain ⟨q, hq_nz, hq_zero⟩ := algebraic_lift_cube φ hcube halg t
    exact ht_trans q hq_nz hq_zero
  · let ι : RatFunc F →+* IsLocalRing.ResidueField R := φ.comp e.symm.toRingHom
    have hcube' : ∀ z : IsLocalRing.ResidueField R, z ^ 3 ∈ Set.range ι := by
      intro z
      obtain ⟨y, hy⟩ := hcube z
      refine ⟨e y, ?_⟩
      change φ (e.symm (e y)) = z ^ 3
      rw [e.symm_apply_apply, hy]
    obtain ⟨iso⟩ := iso_ratFunc_of_cube_range hF3 h3kR ι hcube'
    exact (hnot_rat F hF3).false iso

end

end OMA.R_mo_244299_R1
