import OMAStatements.S_mo_308193

namespace MO308193

open OMA.S_mo_308193 NumberField Polynomial
open scoped Pointwise

noncomputable section

/-- Action of `Gal(Closure K / ℚ)` on `K →ₐ[ℚ] Closure K` by post-composition. -/
def galToPerm (K : Type) [Field K] [NumberField K] :
    (Closure K ≃ₐ[ℚ] Closure K) →* Equiv.Perm (K →ₐ[ℚ] Closure K) where
  toFun σ :=
    { toFun := fun τ => σ.toAlgHom.comp τ
      invFun := fun τ => σ.symm.toAlgHom.comp τ
      left_inv := fun τ => by ext x; simp
      right_inv := fun τ => by ext x; simp }
  map_one' := by ext τ x; rfl
  map_mul' σ₁ σ₂ := by ext τ x; rfl

/-- The trinomial `X ^ n + a * X + 1` in `ℤ[X]`. -/
def trinom (n : ℕ) (a : ℤ) : ℤ[X] := X ^ n + C a * X + 1

/-- Up to sign, the discriminant of `X ^ n + a * X + 1`. -/
def discVal (n : ℕ) (a : ℤ) : ℤ :=
  (n : ℤ) ^ n + (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * a ^ n

section Part1

lemma perm_subgroup_eq_top_of_transpositions {α : Type*} [Fintype α] [DecidableEq α]
    (H : Subgroup (Equiv.Perm α))
    (htrans : ∀ a b : α, ∃ σ ∈ H, σ a = b)
    (hgen : H ≤ Subgroup.closure
      {σ : Equiv.Perm α | σ ∈ H ∧ (σ = 1 ∨ ∃ a b, a ≠ b ∧ σ = Equiv.swap a b)}) :
    H = ⊤ := by
  classical
  let R : α → α → Prop := fun a b => a = b ∨ Equiv.swap a b ∈ H
  have hR_refl : ∀ a, R a a := fun _ => Or.inl rfl
  have hR_symm : ∀ {a b}, R a b → R b a := by
    rintro a b (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (by rwa [Equiv.swap_comm])
  have hR_trans : ∀ {a b c}, R a b → R b c → R a c := by
    rintro a b c (rfl | hab) hbc
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · by_cases hac : a = c
        · exact Or.inl hac
        · by_cases hab_eq : a = b
          · subst hab_eq; exact Or.inr hbc
          · by_cases hbc_eq : b = c
            · subst hbc_eq; exact Or.inr hab
            · right
              have hconj : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
                ext x
                simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
                split_ifs <;> simp_all
              rw [← hconj]
              exact H.mul_mem (H.mul_mem hab hbc) hab
  have hR_closure : ∀ σ ∈ Subgroup.closure
      {σ : Equiv.Perm α | σ ∈ H ∧ (σ = 1 ∨ ∃ a b, a ≠ b ∧ σ = Equiv.swap a b)},
      ∀ a, R a (σ a) := by
    intro σ hmem
    induction hmem using Subgroup.closure_induction with
    | mem τ hτ =>
      rcases hτ.2 with rfl | ⟨x, y, _, rfl⟩
      · intro a; exact hR_refl a
      · intro a
        by_cases hax : a = x
        · subst hax; rw [Equiv.swap_apply_left]; exact Or.inr hτ.1
        · by_cases hay : a = y
          · subst hay; rw [Equiv.swap_apply_right]; exact Or.inr (by rw [Equiv.swap_comm]; exact hτ.1)
          · rw [Equiv.swap_apply_of_ne_of_ne hax hay]; exact hR_refl a
    | one => intro a; exact hR_refl a
    | mul τ₁ τ₂ _ _ ih₁ ih₂ => intro a; exact hR_trans (ih₂ a) (ih₁ (τ₂ a))
    | inv τ _ ih =>
      intro a
      have h := ih (τ⁻¹ a)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
      exact hR_symm h
  have hR_pres : ∀ σ ∈ H, ∀ a, R a (σ a) := fun σ hσ => hR_closure σ (hgen hσ)
  have hswap : ∀ a b : α, Equiv.swap a b ∈ H := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [Equiv.swap_self]; exact H.one_mem
    · obtain ⟨σ, hσ, hσab⟩ := htrans a b
      have h := hR_pres σ hσ a
      rw [hσab] at h
      exact h.resolve_left hab
  have hall : ∀ σ : Equiv.Perm α, σ ∈ H := by
    intro σ
    have hclosure : σ ∈ Subgroup.closure {τ : Equiv.Perm α | Equiv.Perm.IsSwap τ} := by
      rw [Equiv.Perm.closure_isSwap]; trivial
    induction hclosure using Subgroup.closure_induction with
    | mem τ hτ => obtain ⟨a, b, _, rfl⟩ := hτ; exact hswap a b
    | one => exact H.one_mem
    | mul _ _ _ _ ih₁ ih₂ => exact H.mul_mem ih₁ ih₂
    | inv _ _ ih => exact H.inv_mem ih
  rw [eq_top_iff]
  exact fun σ _ => hall σ

variable (K : Type) [Field K] [NumberField K]

lemma galToPerm_injective : Function.Injective (galToPerm K) := by
  intro σ₁ σ₂ h
  have hfix : ∀ τ : K →ₐ[ℚ] Closure K, ∀ x : K, σ₁ (τ x) = σ₂ (τ x) := fun τ x =>
    congrArg (fun f : K →ₐ[ℚ] Closure K => f x) (congrArg (fun e => e τ) h)
  apply AlgEquiv.ext
  intro y
  let NC := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  let E : IntermediateField ℚ (AlgebraicClosure K) :=
    { carrier := {x | ∃ hx : x ∈ NC, σ₁ ⟨x, hx⟩ = σ₂ ⟨x, hx⟩}
      zero_mem' := ⟨NC.zero_mem, by change σ₁ 0 = σ₂ 0; rw [map_zero, map_zero]⟩
      one_mem' := ⟨NC.one_mem, by change σ₁ 1 = σ₂ 1; rw [map_one, map_one]⟩
      add_mem' := fun {a b} ⟨ha, hae⟩ ⟨hb, hbe⟩ => ⟨NC.add_mem ha hb, by
        change σ₁ (⟨a, ha⟩ + ⟨b, hb⟩) = σ₂ (⟨a, ha⟩ + ⟨b, hb⟩)
        rw [map_add, map_add, hae, hbe]⟩
      mul_mem' := fun {a b} ⟨ha, hae⟩ ⟨hb, hbe⟩ => ⟨NC.mul_mem ha hb, by
        change σ₁ (⟨a, ha⟩ * ⟨b, hb⟩) = σ₂ (⟨a, ha⟩ * ⟨b, hb⟩)
        rw [map_mul, map_mul, hae, hbe]⟩
      inv_mem' := fun {a} ⟨ha, hae⟩ => ⟨NC.inv_mem ha, by
        change σ₁ (⟨a, ha⟩⁻¹) = σ₂ (⟨a, ha⟩⁻¹)
        rw [map_inv₀, map_inv₀, hae]⟩
      algebraMap_mem' := fun r => ⟨NC.algebraMap_mem r, by
        change σ₁ (algebraMap ℚ (Closure K) r) = σ₂ (algebraMap ℚ (Closure K) r)
        rw [AlgEquiv.commutes, AlgEquiv.commutes]⟩ }
  have hle : NC ≤ E := by
    change IntermediateField.normalClosure ℚ K (AlgebraicClosure K) ≤ E
    rw [normalClosure_def, iSup_le_iff]
    intro f
    let τ : K →ₐ[ℚ] Closure K := (normalClosure.algHomEquiv ℚ K (AlgebraicClosure K)).symm f
    rintro _ ⟨x, rfl⟩
    exact ⟨(τ x).2, hfix τ x⟩
  obtain ⟨_, hy⟩ := hle y.2
  exact hy

lemma galToPerm_transitive :
    ∀ τ₁ τ₂ : K →ₐ[ℚ] Closure K, ∃ σ : Closure K ≃ₐ[ℚ] Closure K, galToPerm K σ τ₁ = τ₂ := by
  intro τ₁ τ₂
  have : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨AlgebraicClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)⟩
  have : Normal ℚ (AlgebraicClosure K) := IsAlgClosure.normal ℚ (AlgebraicClosure K)
  have : Normal ℚ (Closure K) := normalClosure.normal ℚ K (AlgebraicClosure K)
  let toEquiv : (Closure K →ₐ[ℚ] Closure K) → (Closure K ≃ₐ[ℚ] Closure K) := fun f =>
    AlgEquiv.ofBijective f
      ⟨f.injective, (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.injective⟩
  let h1 : Closure K ≃ₐ[ℚ] Closure K := toEquiv (AlgHom.liftNormal τ₁ (Closure K))
  let h2 : Closure K ≃ₐ[ℚ] Closure K := toEquiv (AlgHom.liftNormal τ₂ (Closure K))
  refine ⟨h1.symm.trans h2, ?_⟩
  apply AlgHom.ext
  intro x
  change h2 (h1.symm (τ₁ x)) = τ₂ x
  have hh1 : h1 (algebraMap K (Closure K) x) = τ₁ x :=
    AlgHom.liftNormal_commutes τ₁ (Closure K) x
  have hh2 : h2 (algebraMap K (Closure K) x) = τ₂ x :=
    AlgHom.liftNormal_commutes τ₂ (Closure K) x
  rw [← hh1, AlgEquiv.symm_apply_apply, hh2]

lemma squarefree_discr_ramification (hsq : Squarefree (NumberField.discr K).natAbs)
    (p : Ideal ℤ) [p.IsMaximal] (hp0 : p ≠ ⊥) :
    (∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver p → P.ramificationIdx ℤ = 1) ∨
      ∃ P₁ : Ideal (𝓞 K), P₁.IsMaximal ∧ P₁.LiesOver p ∧
        P₁.ramificationIdx ℤ = 2 ∧ P₁.inertiaDeg ℤ = 1 ∧
        ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver p → P ≠ P₁ → P.ramificationIdx ℤ = 1 := by
  classical
  obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal p
  change p = Ideal.span {q} at hq
  have hq0 : q ≠ 0 := fun h0 => hp0 (hq.trans (by simp [h0]))
  have hqp : Prime q := by
    have : p.IsPrime := inferInstance
    rw [hq, Ideal.span_singleton_prime hq0] at this
    exact this
  have hqnat : q.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hqp
  have hpow_dvd : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver p →
      P ^ (P.ramificationIdx ℤ - 1) ∣ differentIdeal ℤ (𝓞 K) := by
    intro P hPm hPl
    have hP : P ^ P.ramificationIdx ℤ ∣ p.map (algebraMap ℤ (𝓞 K)) := by
      rw [Ideal.dvd_iff_le, ← Ideal.ramificationIdx'_eq_ramificationIdx p P hp0]
      exact Ideal.le_pow_ramificationIdx'
    exact pow_sub_one_dvd_differentIdeal ℤ P (P.ramificationIdx ℤ) hp0 hP
  have habs_eq : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver p →
      P.absNorm = q.natAbs ^ P.inertiaDeg ℤ := by
    intro P hPm hPl
    have : (Ideal.span {q}).IsMaximal := hq ▸ ‹p.IsMaximal›
    have hPl' : P.LiesOver (Ideal.span {q}) := ⟨by rw [← hq]; exact hPl.1⟩
    rw [Ideal.absNorm_eq_pow_inertiaDeg (R := 𝓞 K) (p := q) P hqp,
      Ideal.inertiaDeg'_eq_inertiaDeg (Ideal.span {q}) P]
  have hbound : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver p →
      P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1) ≤ 1 := by
    intro P hPm hPl
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp (hpow_dvd P hPm hPl))
    rw [NumberField.absNorm_differentIdeal K (𝓞 K), map_pow, habs_eq P hPm hPl, ← pow_mul] at hdvd
    by_contra hgt
    have h2 : 2 ≤ P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1) := by omega
    have hsqdvd : q.natAbs * q.natAbs ∣ (NumberField.discr K).natAbs := by
      rw [← pow_two]
      exact (pow_dvd_pow q.natAbs h2).trans hdvd
    exact hqnat.prime.not_isUnit (hsq q.natAbs hsqdvd)
  by_cases hall : ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver p → P.ramificationIdx ℤ = 1
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨P₁, hP₁m, hP₁l, hP₁ne⟩ := hall
    have hP₁pos : 0 < P₁.ramificationIdx ℤ := Ideal.ramificationIdx_pos P₁ ℤ
    have hsub1 : 1 ≤ P₁.ramificationIdx ℤ - 1 := by omega
    have hf₁pos : 0 < P₁.inertiaDeg ℤ := Ideal.inertiaDeg_pos P₁ ℤ
    have hb₁ := hbound P₁ hP₁m hP₁l
    have hsub_le : P₁.ramificationIdx ℤ - 1 ≤ 1 :=
      calc P₁.ramificationIdx ℤ - 1 = 1 * (P₁.ramificationIdx ℤ - 1) := (one_mul _).symm
        _ ≤ P₁.inertiaDeg ℤ * (P₁.ramificationIdx ℤ - 1) := Nat.mul_le_mul_right _ hf₁pos
        _ ≤ 1 := hb₁
    have he₁ : P₁.ramificationIdx ℤ = 2 := by omega
    have hf₁ : P₁.inertiaDeg ℤ = 1 := by rw [he₁] at hb₁; omega
    refine Or.inr ⟨P₁, hP₁m, hP₁l, he₁, hf₁, fun P hPm hPl hne => ?_⟩
    by_contra hPne
    have hPpos : 0 < P.ramificationIdx ℤ := Ideal.ramificationIdx_pos P ℤ
    have hfPpos : 0 < P.inertiaDeg ℤ := Ideal.inertiaDeg_pos P ℤ
    have hP₁dvd : P₁ ∣ differentIdeal ℤ (𝓞 K) := by
      have := hpow_dvd P₁ hP₁m hP₁l; rwa [he₁, pow_one] at this
    have hPdvd : P ∣ differentIdeal ℤ (𝓞 K) :=
      (dvd_pow_self P (by omega)).trans (hpow_dvd P hPm hPl)
    have hcop : IsCoprime P₁ P := Ideal.isCoprime_iff_sup_eq.mpr (hP₁m.coprime_of_ne hPm hne.symm)
    have hmul : P₁ * P ∣ differentIdeal ℤ (𝓞 K) := hcop.mul_dvd hP₁dvd hPdvd
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hmul)
    rw [NumberField.absNorm_differentIdeal K (𝓞 K), map_mul, habs_eq P₁ hP₁m hP₁l,
      habs_eq P hPm hPl, ← pow_add] at hdvd
    have hsqdvd : q.natAbs * q.natAbs ∣ (NumberField.discr K).natAbs := by
      rw [← pow_two]
      exact (pow_dvd_pow q.natAbs (by omega : 2 ≤ P₁.inertiaDeg ℤ + P.inertiaDeg ℤ)).trans hdvd
    exact hqnat.prime.not_isUnit (hsq q.natAbs hsqdvd)

lemma part1 (hsq : Squarefree (NumberField.discr K).natAbs) :
    Nonempty (((Closure K) ≃ₐ[ℚ] (Closure K)) ≃* Equiv.Perm (Fin (Module.finrank ℚ K))) := by
  classical
  have : IsAlgClosure ℚ (AlgebraicClosure K) :=
    ⟨AlgebraicClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)⟩
  have : Normal ℚ (AlgebraicClosure K) := IsAlgClosure.normal ℚ (AlgebraicClosure K)
  have : Normal ℚ (Closure K) := normalClosure.normal ℚ K (AlgebraicClosure K)
  have : NumberField (Closure K) := {}
  have : IsGalois ℚ (Closure K) := IsGalois.mk
  let L := Closure K
  let G := L ≃ₐ[ℚ] L
  let : MulSemiringAction G (𝓞 L) := inferInstance
  let : IsGaloisGroup G ℤ (𝓞 L) := inferInstance
  let N : Subgroup G := ⨆ (Q : Ideal (𝓞 L)) (_ : Q.IsMaximal), Q.inertia G
  have hN_top : N = ⊤ := by
    let F : IntermediateField ℚ L := FixedPoints.intermediateField N
    have : NumberField F := {}
    have hF_bot : F = ⊥ := by
      by_contra hne
      have hrank : Module.finrank ℚ F ≠ 1 := by
        rwa [ne_eq, IntermediateField.finrank_eq_one_iff]
      obtain ⟨PF, hPFm, hPFunram⟩ :=
        NumberField.exists_not_isUnramifiedAt_int (K := F) (𝒪 := 𝓞 F) hrank
      have hPFp : PF.IsPrime := hPFm.isPrime
      have hPFne : PF ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int PF
      have hp0 : PF.under ℤ ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot hPFne
      have : (PF.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ PF
      have : Finite (ℤ ⧸ PF.under ℤ) := Ring.HasFiniteQuotients.finiteQuotient hp0
      have : PerfectField (PF.under ℤ).ResidueField := inferInstance
      have : Finite (𝓞 F ⧸ PF) := Ring.HasFiniteQuotients.finiteQuotient hPFne
      have : PerfectField PF.ResidueField := inferInstance
      have heF : PF.ramificationIdx ℤ ≠ 1 := by
        intro h1
        apply hPFunram
        exact (Ideal.ramificationIdx_eq_one_iff (R := ℤ) (q := PF)).mp h1
      obtain ⟨Q, hQm, hQover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) PF
      have hQp : Q.IsPrime := hQm.isPrime
      have hQne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hPFne Q
      have : Q.LiesOver (PF.under ℤ) := Ideal.LiesOver.trans Q PF (PF.under ℤ)
      have : IsGaloisGroup N F L := IsGaloisGroup.subgroup G ℚ L N
      have : IsGaloisGroup N (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing N (𝓞 F) (𝓞 L) F L
      have hcard_top : Q.ramificationIdx ℤ = Nat.card (Q.inertia G) := by
        rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (PF.under ℤ) Q G,
          ← Ideal.card_inertia_eq_ramificationIdxIn (G := G) (PF.under ℤ) Q]
      have hcard_mid : Q.ramificationIdx (𝓞 F) = Nat.card (Q.inertia N) := by
        rw [← Ideal.ramificationIdxIn_eq_ramificationIdx PF Q N,
          ← Ideal.card_inertia_eq_ramificationIdxIn (G := N) PF Q]
      have hinertia_le : Q.inertia G ≤ N := le_iSup₂_of_le Q hQm le_rfl
      have hcard_eq : Nat.card (Q.inertia N) = Nat.card (Q.inertia G) := by
        refine Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hinertia_le x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have htower := Ideal.ramificationIdx_tower (R := ℤ) PF Q
      rw [hcard_top, hcard_mid, hcard_eq] at htower
      have hpos : 0 < Nat.card (Q.inertia G) := Nat.card_pos
      have h1 : PF.ramificationIdx ℤ = 1 :=
        Nat.mul_right_cancel hpos (htower.symm.trans (one_mul _).symm)
      exact heF h1
    have hfix := IntermediateField.fixingSubgroup_fixedField N
    rw [show IntermediateField.fixedField N = F from rfl, hF_bot,
      IntermediateField.fixingSubgroup_bot] at hfix
    exact hfix.symm
  have hinertia_swap : ∀ (Q : Ideal (𝓞 L)), Q.IsMaximal → ∀ σ ∈ Q.inertia G,
      galToPerm K σ = 1 ∨ ∃ a b : K →ₐ[ℚ] L, a ≠ b ∧ galToPerm K σ = Equiv.swap a b := by
    intro Q hQm σ hσ
    have hQne : Q ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int Q
    let p : Ideal ℤ := Q.under ℤ
    have hp0 : p ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot hQne
    have hpm : p.IsMaximal := Ideal.IsMaximal.under ℤ Q
    have : Finite (ℤ ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp0
    have : PerfectField p.ResidueField := inferInstance
    let pull (τ : K →ₐ[ℚ] L) : Ideal (𝓞 K) := Q.comap (RingOfIntegers.mapRingHom τ.toRingHom)
    have hpull_max : ∀ τ : K →ₐ[ℚ] L, (pull τ).IsMaximal := fun τ => by
      have : (pull τ).IsPrime := Ideal.IsPrime.comap _
      have hne : pull τ ≠ ⊥ := by
        intro hbot
        apply hp0
        have : p = (pull τ).under ℤ := by ext z; simp [p, pull, Ideal.under]
        rw [this, hbot]; simp
      exact Ideal.IsPrime.isMaximal inferInstance hne
    have hpull_over : ∀ τ : K →ₐ[ℚ] L, (pull τ).LiesOver p := fun τ => by
      constructor; ext z; simp [p, pull, Ideal.under]
    have horbit_inertia : ∀ τ : K →ₐ[ℚ] L, (pull τ).ramificationIdx ℤ = 1 →
        galToPerm K σ τ = τ := by
      intro τ he1
      let E : IntermediateField ℚ L := τ.fieldRange
      let H : Subgroup G := E.fixingSubgroup
      have : NumberField E := {}
      have : IsGaloisGroup H E L := by
        have hfix : FixedPoints.intermediateField H = E :=
          IsGalois.fixedField_fixingSubgroup E
        exact hfix ▸ IsGaloisGroup.subgroup G ℚ L H
      have : IsGaloisGroup H (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L
      let PE : Ideal (𝓞 E) := Q.under (𝓞 E)
      have hPEne : PE ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot hQne
      have hPEm : PE.IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
      have : Finite (𝓞 E ⧸ PE) := Ring.HasFiniteQuotients.finiteQuotient hPEne
      have : PerfectField PE.ResidueField := inferInstance
      let eτ : K ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField τ
      let eO : 𝓞 K ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv eτ.toRingEquiv
      let eO_alg : 𝓞 K ≃ₐ[ℤ] 𝓞 E := AlgEquiv.ofRingEquiv (f := eO) fun _ => map_intCast _ _
      have hPE_eq : PE.ramificationIdx ℤ = (pull τ).ramificationIdx ℤ := by
        have hcomap : PE.comap eO_alg.toRingHom = pull τ := by ext x; rfl
        have hPE_over : PE.LiesOver p := Ideal.LiesOver.trans PE (Q.under (𝓞 E)) p
        have hpull_m := hpull_max τ
        have hpull_o := hpull_over τ
        rw [← Ideal.ramificationIdx'_eq_ramificationIdx p PE hp0,
          ← Ideal.ramificationIdx'_eq_ramificationIdx p (pull τ) hp0, ← hcomap]
        exact (p.ramificationIdx'_comap_eq eO_alg PE).symm
      have hcard_top : Q.ramificationIdx ℤ = Nat.card (Q.inertia G) := by
        rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p Q G,
          ← Ideal.card_inertia_eq_ramificationIdxIn (G := G) p Q]
      have hcard_mid : Q.ramificationIdx (𝓞 E) = Nat.card (Q.inertia H) := by
        rw [← Ideal.ramificationIdxIn_eq_ramificationIdx PE Q H,
          ← Ideal.card_inertia_eq_ramificationIdxIn (G := H) PE Q]
      have htower := Ideal.ramificationIdx_tower (R := ℤ) PE Q
      rw [hPE_eq, he1, one_mul, hcard_top, hcard_mid] at htower
      have hsub_le : (Q.inertia G ⊓ H : Subgroup G) ≤ Q.inertia G := inf_le_left
      have hcard_inf : Nat.card (Q.inertia G ⊓ H : Subgroup G) = Nat.card (Q.inertia H) := by
        refine Nat.card_congr
          { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
            invFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hEq : (Q.inertia G ⊓ H : Subgroup G) = Q.inertia G := by
        apply Subgroup.eq_of_le_of_card_ge hsub_le
        rw [hcard_inf, ← htower]
      have hσH : σ ∈ H := (hEq ▸ hσ).2
      apply AlgHom.ext
      intro x
      exact hσH ⟨τ x, x, rfl⟩
    rcases squarefree_discr_ramification K hsq p hp0 with hall | ⟨P₁, hP₁m, hP₁l, he₁, hf₁, hother⟩
    · left
      apply Equiv.ext
      intro τ
      exact horbit_inertia τ (hall (pull τ) (hpull_max τ) (hpull_over τ))
    · let Sbad : Finset (K →ₐ[ℚ] L) := Finset.univ.filter fun τ => pull τ = P₁
      have hfix_outside : ∀ τ : K →ₐ[ℚ] L, τ ∉ Sbad → galToPerm K σ τ = τ := by
        intro τ hτ
        simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        exact horbit_inertia τ (hother (pull τ) (hpull_max τ) (hpull_over τ) hτ)
      have hcard_bad : Sbad.card ≤ 2 := by
        by_cases hne : Sbad.Nonempty
        · obtain ⟨τ₀, hτ₀⟩ := hne
          simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₀
          let D : Subgroup G := MulAction.stabilizer G Q
          let E : IntermediateField ℚ L := τ₀.fieldRange
          let H : Subgroup G := E.fixingSubgroup
          have : NumberField E := {}
          have : IsGaloisGroup H E L := by
            have hfix : FixedPoints.intermediateField H = E :=
              IsGalois.fixedField_fixingSubgroup E
            exact hfix ▸ IsGaloisGroup.subgroup G ℚ L H
          have : IsGaloisGroup H (𝓞 E) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L
          let PE : Ideal (𝓞 E) := Q.under (𝓞 E)
          have hPEne : PE ≠ ⊥ := mt Ideal.eq_bot_of_comap_eq_bot hQne
          have hPEm : PE.IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
          have : Finite (𝓞 E ⧸ PE) := Ring.HasFiniteQuotients.finiteQuotient hPEne
          have : PerfectField PE.ResidueField := inferInstance
          let eτ : K ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField τ₀
          let eO : 𝓞 K ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv eτ.toRingEquiv
          let eO_alg : 𝓞 K ≃ₐ[ℤ] 𝓞 E := AlgEquiv.ofRingEquiv (f := eO) fun _ => map_intCast _ _
          have hcomap : PE.comap eO_alg.toRingHom = P₁ := by rw [← hτ₀]; ext x; rfl
          have hPE_over : PE.LiesOver p := Ideal.LiesOver.trans PE (Q.under (𝓞 E)) p
          have hePE : PE.ramificationIdx ℤ = 2 := by
            rw [← he₁, ← Ideal.ramificationIdx'_eq_ramificationIdx p PE hp0,
              ← Ideal.ramificationIdx'_eq_ramificationIdx p P₁ hp0, ← hcomap]
            exact (p.ramificationIdx'_comap_eq eO_alg PE).symm
          have hfPE : PE.inertiaDeg ℤ = 1 := by
            rw [← hf₁, ← Ideal.inertiaDeg'_eq_inertiaDeg p PE,
              ← Ideal.inertiaDeg'_eq_inertiaDeg p P₁, ← hcomap]
            exact (p.inertiaDeg'_comap_eq eO_alg PE).symm
          have hsub_orbit : ∀ τ ∈ Sbad, ∃ d : D, galToPerm K d.1 τ₀ = τ := by
            intro τ hτ
            simp only [Sbad, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
            obtain ⟨g, hg⟩ := galToPerm_transitive K τ₀ τ
            have hQ'over : (g⁻¹ • Q).LiesOver PE := by
              constructor
              ext x
              obtain ⟨k, rfl⟩ := eO.surjective x
              change eO k ∈ PE ↔ algebraMap (𝓞 E) (𝓞 L) (eO k) ∈ g⁻¹ • Q
              rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
              have h1 : g • algebraMap (𝓞 E) (𝓞 L) (eO k) =
                  RingOfIntegers.mapRingHom τ.toRingHom k := by
                apply Subtype.ext
                change g (τ₀ k.1) = τ k.1
                exact congrArg (fun f : K →ₐ[ℚ] L => f k.1) hg
              rw [h1]
              have hk1 : RingOfIntegers.mapRingHom τ.toRingHom k ∈ Q ↔ k ∈ P₁ := by
                rw [← hτ]; rfl
              have hk2 : eO k ∈ PE ↔ k ∈ P₁ := by
                rw [← hcomap]; rfl
              exact hk2.trans hk1.symm
            obtain ⟨h, hh⟩ := Ideal.exists_smul_eq_of_isGaloisGroup PE (g⁻¹ • Q) Q H
            have hd : g * h.1⁻¹ ∈ D := by
              show (g * h.1⁻¹) • Q = Q
              have hh' : h.1 • (g⁻¹ • Q) = Q := hh
              have : (h.1 * g⁻¹) • Q = Q := by rwa [mul_smul]
              have hinv : (h.1 * g⁻¹)⁻¹ • Q = Q := by
                rw [inv_smul_eq_iff]; exact this.symm
              rw [mul_inv_rev, inv_inv] at hinv
              exact hinv
            refine ⟨⟨g * h.1⁻¹, hd⟩, ?_⟩
            rw [map_mul, Equiv.Perm.mul_apply]
            have hhfix : galToPerm K h.1⁻¹ τ₀ = τ₀ := by
              apply AlgHom.ext; intro x
              exact (H.inv_mem h.2) ⟨τ₀ x, x, rfl⟩
            rw [hhfix, hg]
          have hcard_D : Nat.card D = Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
            change Nat.card (MulAction.stabilizer G Q) = _
            rw [Ideal.card_stabilizer_eq (G := G) p Q,
              Ideal.ramificationIdxIn_eq_ramificationIdx p Q G,
              Ideal.inertiaDegIn_eq_inertiaDeg p Q G]
          have hcard_DH : Nat.card (MulAction.stabilizer H Q) =
              Q.ramificationIdx (𝓞 E) * Q.inertiaDeg (𝓞 E) := by
            have h1 := Ideal.card_stabilizer_eq (G := H) PE Q
            rw [Ideal.ramificationIdxIn_eq_ramificationIdx PE Q H,
              Ideal.inertiaDegIn_eq_inertiaDeg PE Q H] at h1
            refine (Nat.card_congr ?_).trans h1
            exact
              { toFun := fun x => ⟨x.1, by ext y; exact SetLike.ext_iff.mp x.2 y⟩
                invFun := fun x => ⟨x.1, by ext y; exact SetLike.ext_iff.mp x.2 y⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hcard_inf : Nat.card (D ⊓ H : Subgroup G) = Nat.card (MulAction.stabilizer H Q) := by
            refine Nat.card_congr
              { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
                invFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have htower_e := Ideal.ramificationIdx_tower (R := ℤ) PE Q
          have htower_f := Ideal.inertiaDeg_tower (R := ℤ) PE Q
          have hindex : (H.subgroupOf D).index = 2 := by
            have hmul := Subgroup.card_mul_index (H.subgroupOf D)
            have hsub_card : Nat.card (H.subgroupOf D) = Nat.card (D ⊓ H : Subgroup G) :=
              Nat.card_congr
                { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
                  invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [hsub_card, hcard_inf, hcard_DH, hcard_D, htower_e, htower_f, hePE, hfPE] at hmul
            have hpos : 0 < Q.ramificationIdx (𝓞 E) * Q.inertiaDeg (𝓞 E) :=
              Nat.mul_pos (Ideal.ramificationIdx_pos Q (𝓞 E)) (Ideal.inertiaDeg_pos Q (𝓞 E))
            exact Nat.mul_left_cancel hpos (hmul.trans (by ring))
          let φ : D ⧸ (H.subgroupOf D) → K →ₐ[ℚ] L :=
            Quotient.lift (fun d : D => galToPerm K d.1 τ₀) fun d₁ d₂ h => by
              change QuotientGroup.leftRel (H.subgroupOf D) d₁ d₂ at h
              rw [QuotientGroup.leftRel_apply] at h
              have hmem : d₁.1⁻¹ * d₂.1 ∈ H := h
              have hfix : galToPerm K (d₁.1⁻¹ * d₂.1) τ₀ = τ₀ := by
                apply AlgHom.ext; intro x; exact hmem ⟨τ₀ x, x, rfl⟩
              have h1 := congrArg (galToPerm K d₁.1) hfix
              rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left] at h1
              exact h1.symm
          have hsurj : ∀ τ ∈ Sbad, τ ∈ Set.range φ := by
            intro τ hτ
            obtain ⟨d, hd⟩ := hsub_orbit τ hτ
            exact ⟨QuotientGroup.mk d, hd⟩
          have hle : Sbad.card ≤ Nat.card (D ⧸ H.subgroupOf D) := by
            have hfin : (Sbad : Set (K →ₐ[ℚ] L)) ⊆ Set.range φ := fun τ hτ => hsurj τ hτ
            have h1 := Set.ncard_le_ncard hfin (Set.finite_range φ)
            rw [Set.ncard_coe_finset, ← Set.image_univ] at h1
            exact h1.trans ((Set.ncard_image_le Set.finite_univ).trans (by rw [Set.ncard_univ]))
          rw [Subgroup.index_eq_card] at hindex
          exact hle.trans_eq hindex
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      by_cases h1 : galToPerm K σ = 1
      · exact Or.inl h1
      · right
        have hex : ∃ a : K →ₐ[ℚ] L, galToPerm K σ a ≠ a := by
          by_contra! hall; exact h1 (Equiv.ext hall)
        obtain ⟨a, ha⟩ := hex
        let b := galToPerm K σ a
        have hab : a ≠ b := ha.symm
        have ha_bad : a ∈ Sbad := by by_contra h; exact ha (hfix_outside a h)
        have hb_bad : b ∈ Sbad := by
          by_contra h
          exact hab ((galToPerm K σ).injective (hfix_outside b h)).symm
        have hSbad_eq : Sbad = {a, b} := by
          have hsub : ({a, b} : Finset _) ⊆ Sbad := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hcard_bad)).symm
        refine ⟨a, b, hab, ?_⟩
        apply Equiv.ext
        intro x
        by_cases hxa : x = a
        · subst hxa; rw [Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_right]
            have hsb : galToPerm K σ b ∈ Sbad := by
              by_contra h
              have := (galToPerm K σ).injective (hfix_outside (galToPerm K σ b) h)
              exact hab ((galToPerm K σ).injective this).symm
            rw [hSbad_eq] at hsb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hsb
            rcases hsb with h | h
            · exact h
            · exact absurd ((galToPerm K σ).injective h) hab.symm
          · have hxnot : x ∉ Sbad := by rw [hSbad_eq]; simp [hxa, hxb]
            rw [hfix_outside x hxnot, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hrange : (galToPerm K).range = ⊤ := by
    apply perm_subgroup_eq_top_of_transpositions
    · intro a b
      obtain ⟨σ, hσ⟩ := galToPerm_transitive K a b
      exact ⟨galToPerm K σ, ⟨σ, rfl⟩, hσ⟩
    · rintro _ ⟨σ, rfl⟩
      have hσN : σ ∈ N := hN_top ▸ trivial
      have hle : N ≤ Subgroup.comap (galToPerm K)
          (Subgroup.closure {π : Equiv.Perm (K →ₐ[ℚ] L) |
            π ∈ (galToPerm K).range ∧ (π = 1 ∨ ∃ a b, a ≠ b ∧ π = Equiv.swap a b)}) := by
        rw [iSup₂_le_iff]
        intro Q hQm τ hτ
        exact Subgroup.subset_closure ⟨⟨τ, rfl⟩, hinertia_swap Q hQm τ hτ⟩
      exact hle hσN
  have hbij : Function.Bijective (galToPerm K) :=
    ⟨galToPerm_injective K, fun π => by
      have : π ∈ (galToPerm K).range := hrange ▸ trivial
      exact this⟩
  let e1 : G ≃* Equiv.Perm (K →ₐ[ℚ] L) := MulEquiv.ofBijective (galToPerm K) hbij
  let eAlg : (K →ₐ[ℚ] L) ≃ (K →ₐ[ℚ] AlgebraicClosure K) :=
    { toFun := fun f =>
        { toRingHom := (IntermediateField.normalClosure ℚ K (AlgebraicClosure K)).val.toRingHom.comp f.toRingHom
          commutes' := fun q => by simp }
      invFun := fun f =>
        { toRingHom := ((normalClosure.algHomEquiv ℚ K (AlgebraicClosure K)).symm f).toRingHom
          commutes' := fun q => by simp }
      left_inv := fun f => by ext x; rfl
      right_inv := fun f => by ext x; rfl }
  have hcard : Fintype.card (K →ₐ[ℚ] L) = Module.finrank ℚ K := by
    rw [Fintype.card_congr eAlg, AlgHom.card ℚ K (AlgebraicClosure K)]
  let e2 : (K →ₐ[ℚ] L) ≃ Fin (Module.finrank ℚ K) := Fintype.equivFinOfCardEq hcard
  let ePerm : Equiv.Perm (K →ₐ[ℚ] L) ≃* Equiv.Perm (Fin (Module.finrank ℚ K)) :=
    { toEquiv := e2.permCongr
      map_mul' := fun σ τ => by ext i; simp [Equiv.permCongr_apply] }
  exact ⟨e1.trans ePerm⟩

end Part1

section Part2

lemma trinom_monic {n : ℕ} (hn : 2 ≤ n) (a : ℤ) : (trinom n a).Monic := by
  unfold trinom
  have h1 : (C a * X + 1 : ℤ[X]).natDegree < (X ^ n : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    have hdeg1 : (C a * X : ℤ[X]).natDegree ≤ 1 := by
      calc (C a * X : ℤ[X]).natDegree ≤ (C a : ℤ[X]).natDegree + X.natDegree := natDegree_mul_le
        _ = 1 := by simp
    have hdeg2 : (1 : ℤ[X]).natDegree ≤ 1 := by simp
    exact lt_of_le_of_lt (natDegree_add_le_of_degree_le (by exact_mod_cast hdeg1)
      (by exact_mod_cast hdeg2)) (by omega)
  rw [add_assoc]
  exact (monic_X_pow n).add_of_left (degree_lt_degree h1)

lemma trinom_natDegree {n : ℕ} (hn : 2 ≤ n) (a : ℤ) : (trinom n a).natDegree = n := by
  unfold trinom
  have h1 : (C a * X + 1 : ℤ[X]).natDegree < (X ^ n : ℤ[X]).natDegree := by
    rw [natDegree_X_pow]
    have hdeg1 : (C a * X : ℤ[X]).natDegree ≤ 1 := by
      calc (C a * X : ℤ[X]).natDegree ≤ (C a : ℤ[X]).natDegree + X.natDegree := natDegree_mul_le
        _ = 1 := by simp
    have hdeg2 : (1 : ℤ[X]).natDegree ≤ 1 := by simp
    exact lt_of_le_of_lt (natDegree_add_le_of_degree_le (by exact_mod_cast hdeg1)
      (by exact_mod_cast hdeg2)) (by omega)
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

lemma trinom_coeff_zero {n : ℕ} (hn : 2 ≤ n) (a : ℤ) : (trinom n a).coeff 0 = 1 := by
  unfold trinom
  simp [coeff_X_pow, show (0 : ℕ) ≠ n by omega]

lemma trinom_derivative (n : ℕ) (a : ℤ) :
    (trinom n a).derivative = C (n : ℤ) * X ^ (n - 1) + C a := by
  unfold trinom
  simp [derivative_X_pow, derivative_mul]

lemma trinom_irreducible_int {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (ha : (n + 1 : ℤ) < a) :
    Irreducible (trinom n a) := by
  classical
  have hmon : (trinom n a).Monic := trinom_monic hn a
  have hdeg : (trinom n a).natDegree = n := trinom_natDegree hn a
  refine ⟨fun hu => ?_, fun F G hFG => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have hlc : F.leadingCoeff * G.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hFG, hmon.leadingCoeff]
    have hFu : IsUnit F.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨G.leadingCoeff, hlc⟩
    obtain ⟨u, hu⟩ : ∃ u : ℤ, u * u = 1 ∧ u * F.leadingCoeff = 1 := by
      rcases Int.isUnit_iff.mp hFu with h | h
      · exact ⟨1, by decide, by rw [h]; ring⟩
      · exact ⟨-1, by decide, by rw [h]; ring⟩
    let F₁ : ℤ[X] := C u * F
    let G₁ : ℤ[X] := C u * G
    have hF₁mon : F₁.Monic := by
      rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, hu.2]
    have hG₁mon : G₁.Monic := by
      rw [Monic.def, leadingCoeff_mul, leadingCoeff_C]
      have hGu : G.leadingCoeff = u := by
        calc G.leadingCoeff = (u * F.leadingCoeff) * G.leadingCoeff := by rw [hu.2, one_mul]
          _ = u * (F.leadingCoeff * G.leadingCoeff) := by ring
          _ = u := by rw [hlc, mul_one]
      rw [hGu, hu.1]
    have hFG₁ : trinom n a = F₁ * G₁ := by
      dsimp only [F₁, G₁]
      calc trinom n a = C (u * u) * (F * G) := by rw [hu.1, map_one, one_mul, hFG]
        _ = (C u * F) * (C u * G) := by rw [map_mul]; ring
    by_cases hF0 : F₁.natDegree = 0
    · left
      have h1 : F₁ = 1 := eq_one_of_monic_natDegree_zero hF₁mon hF0
      exact isUnit_iff_exists_inv'.mpr ⟨C u, h1⟩
    · by_cases hG0 : G₁.natDegree = 0
      · right
        have h1 : G₁ = 1 := eq_one_of_monic_natDegree_zero hG₁mon hG0
        exact isUnit_iff_exists_inv'.mpr ⟨C u, h1⟩
      · exfalso
        let φ : ℤ →+* ℂ := Int.castRingHom ℂ
        let PC : ℂ[X] := (trinom n a).map φ
        let FC : ℂ[X] := F₁.map φ
        let GC : ℂ[X] := G₁.map φ
        have hPC_eq : PC = FC * GC := by dsimp only [PC, FC, GC]; rw [hFG₁, Polynomial.map_mul]
        have hPC_mon : PC.Monic := hmon.map φ
        have hFC_mon : FC.Monic := hF₁mon.map φ
        have hGC_mon : GC.Monic := hG₁mon.map φ
        have hsmall : (PC.roots.filter fun z : ℂ => ‖z‖ ≤ 1).card ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ (PC.roots.filter fun z : ℂ => ‖z‖ ≤ 1).card := by omega
          obtain ⟨z₁, z₂, hz₁, hz₂, hpair⟩ :
              ∃ z₁ z₂ : ℂ, ‖z₁‖ ≤ 1 ∧ ‖z₂‖ ≤ 1 ∧ ({z₁, z₂} : Multiset ℂ) ≤ PC.roots := by
            let S := PC.roots.filter fun z : ℂ => ‖z‖ ≤ 1
            have hS2 : 2 ≤ S.card := h2
            have hSpos : 0 < S.card := by omega
            obtain ⟨z₁, hz₁S⟩ := Multiset.card_pos_iff_exists_mem.mp hSpos
            have hS1pos : 0 < (S.erase z₁).card := by
              rw [Multiset.card_erase_of_mem hz₁S]
              exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) hS2)
            obtain ⟨z₂, hz₂S⟩ := Multiset.card_pos_iff_exists_mem.mp hS1pos
            have hz₁m := Multiset.mem_filter.mp hz₁S
            have hz₂m := Multiset.mem_filter.mp (Multiset.mem_of_mem_erase hz₂S)
            refine ⟨z₁, z₂, hz₁m.2, hz₂m.2, ?_⟩
            have hle1 : z₁ ::ₘ z₂ ::ₘ 0 ≤ S := by
              rw [← Multiset.cons_erase hz₁S]
              exact Multiset.cons_le_cons z₁ (Multiset.singleton_le.mpr hz₂S)
            exact hle1.trans (Multiset.filter_le _ _)
          have ha_real : ((n : ℝ) + 1) < (a : ℝ) := by exact_mod_cast ha
          have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
          by_cases h12 : z₁ = z₂
          · subst h12
            have hcnt : 2 ≤ PC.roots.count z₁ := by
              have := Multiset.count_le_of_le z₁ hpair
              simpa using this
            have hmult : 2 ≤ PC.rootMultiplicity z₁ := by
              rwa [← count_roots PC]
            have hdvd : (X - C z₁) ^ 2 ∣ PC :=
              (le_rootMultiplicity_iff hPC_mon.ne_zero).mp hmult
            obtain ⟨Q, hQ⟩ := hdvd
            have hderiv : PC.derivative.eval z₁ = 0 := by
              rw [hQ, derivative_mul, derivative_pow, derivative_X_sub_C]
              simp
            have hPCd : PC.derivative = C (n : ℂ) * X ^ (n - 1) + C (a : ℂ) := by
              change ((trinom n a).map φ).derivative = _
              rw [Polynomial.derivative_map, trinom_derivative n a]
              simp [φ]
            rw [hPCd] at hderiv
            simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hderiv
            have ha_eq : (a : ℂ) = -((n : ℂ) * z₁ ^ (n - 1)) := eq_neg_of_add_eq_zero_right hderiv
            have hnorm : ‖(a : ℂ)‖ ≤ (n : ℝ) := by
              rw [ha_eq, norm_neg, norm_mul, norm_pow, Complex.norm_natCast]
              calc (n : ℝ) * ‖z₁‖ ^ (n - 1) ≤ (n : ℝ) * 1 ^ (n - 1) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz₁ _) (Nat.cast_nonneg _)
                _ = (n : ℝ) := by simp
            rw [Complex.norm_intCast, abs_of_pos ha_pos] at hnorm
            linarith
          · have hr1 : PC.eval z₁ = 0 := (mem_roots hPC_mon.ne_zero).mp
              (Multiset.subset_of_le hpair (by simp))
            have hr2 : PC.eval z₂ = 0 := (mem_roots hPC_mon.ne_zero).mp
              (Multiset.subset_of_le hpair (by simp))
            have hPC_eval : ∀ z : ℂ, PC.eval z = z ^ n + (a : ℂ) * z + 1 := fun z => by
              simp [PC, trinom, φ]
            rw [hPC_eval] at hr1 hr2
            have hsub : (z₁ ^ n - z₂ ^ n) + (a : ℂ) * (z₁ - z₂) = 0 := by
              linear_combination hr1 - hr2
            have hgeom : z₁ ^ n - z₂ ^ n =
                (z₁ - z₂) * ∑ i ∈ Finset.range n, z₁ ^ i * z₂ ^ (n - 1 - i) := by
              simpa [mul_comm] using (geom_sum₂_mul z₁ z₂ n).symm
            rw [hgeom] at hsub
            have hfac : (z₁ - z₂) * ((∑ i ∈ Finset.range n, z₁ ^ i * z₂ ^ (n - 1 - i)) + (a : ℂ)) = 0 := by
              linear_combination hsub
            have hsum0 : (∑ i ∈ Finset.range n, z₁ ^ i * z₂ ^ (n - 1 - i)) + (a : ℂ) = 0 :=
              (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h12)
            have ha_eq : (a : ℂ) = - ∑ i ∈ Finset.range n, z₁ ^ i * z₂ ^ (n - 1 - i) :=
              eq_neg_of_add_eq_zero_right hsum0
            have hnorm : ‖(a : ℂ)‖ ≤ (n : ℝ) := by
              rw [ha_eq, norm_neg]
              calc ‖∑ i ∈ Finset.range n, z₁ ^ i * z₂ ^ (n - 1 - i)‖
                  ≤ ∑ i ∈ Finset.range n, ‖z₁ ^ i * z₂ ^ (n - 1 - i)‖ := norm_sum_le _ _
                _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun i _ => ?_
                    rw [norm_mul, norm_pow, norm_pow]
                    calc ‖z₁‖ ^ i * ‖z₂‖ ^ (n - 1 - i)
                        ≤ 1 ^ i * 1 ^ (n - 1 - i) :=
                          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz₁ _)
                            (pow_le_pow_left₀ (norm_nonneg _) hz₂ _) (pow_nonneg (norm_nonneg _) _)
                            (by positivity)
                      _ = 1 := by simp
                _ = (n : ℝ) := by simp
            rw [Complex.norm_intCast, abs_of_pos ha_pos] at hnorm
            linarith
        have hroots_eq : PC.roots = FC.roots + GC.roots := by
          rw [hPC_eq, roots_mul (mul_ne_zero hFC_mon.ne_zero hGC_mon.ne_zero)]
        have hsplit : (FC.roots.filter fun z : ℂ => ‖z‖ ≤ 1).card +
            (GC.roots.filter fun z : ℂ => ‖z‖ ≤ 1).card ≤ 1 := by
          rw [← Multiset.card_add, ← Multiset.filter_add, ← hroots_eq]
          exact hsmall
        have hnorm_prod : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := fun m => by
          induction m using Multiset.induction with
          | empty => simp
          | cons x s ih => simp [ih]
        have hone_le_prod : ∀ m : Multiset ℝ, (∀ x ∈ m, 1 ≤ x) → 1 ≤ m.prod := fun m => by
          induction m using Multiset.induction with
          | empty => intro _; simp
          | cons x s ih =>
            intro h
            rw [Multiset.prod_cons]
            have hx := h x (Multiset.mem_cons_self _ _)
            have hs := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
            exact one_le_mul_of_one_le_of_one_le hx hs
        have hgt_one : ∀ H : ℤ[X], H.Monic → H.natDegree ≠ 0 →
            (∀ z ∈ (H.map φ).roots, 1 < ‖z‖) → 1 < |H.coeff 0| := by
          intro H hHmon hHdeg hHall
          have hHCmon : (H.map φ).Monic := hHmon.map φ
          have hHsplit : (H.map φ).Splits := IsAlgClosed.splits _
          have hprod := hHsplit.eq_prod_roots_of_monic hHCmon
          have heval0 : ((H.coeff 0 : ℤ) : ℂ) = ((H.map φ).roots.map fun r : ℂ => -r).prod := by
            have := congrArg (eval 0) hprod
            simp only [eval_map, eval₂_at_zero, eval_multiset_prod, Multiset.map_map,
              Function.comp_def, eval_sub, eval_X, eval_C, zero_sub] at this
            exact this
          have hnorm0 : ‖((H.coeff 0 : ℤ) : ℂ)‖ = ((H.map φ).roots.map fun r : ℂ => ‖r‖).prod := by
            rw [heval0, hnorm_prod, Multiset.map_map]
            congr 1
            exact Multiset.map_congr rfl fun r _ => norm_neg r
          have hcard_pos : 0 < (H.map φ).roots.card := by
            rw [← hHsplit.natDegree_eq_card_roots, hHmon.natDegree_map]
            omega
          have hprod_gt : (1 : ℝ) < ((H.map φ).roots.map fun r : ℂ => ‖r‖).prod := by
            obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
            have hcons := Multiset.cons_erase hr₀
            rw [← hcons, Multiset.map_cons, Multiset.prod_cons]
            have hr0_gt : 1 < ‖r₀‖ := hHall r₀ hr₀
            have hrest_ge : 1 ≤ (((H.map φ).roots.erase r₀).map fun r : ℂ => ‖r‖).prod :=
              hone_le_prod _ fun x hx => by
                obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
                exact (hHall r (Multiset.mem_of_mem_erase hr)).le
            exact lt_of_lt_of_le hr0_gt (le_mul_of_one_le_right (norm_nonneg _) hrest_ge)
          rw [← hnorm0, Complex.norm_intCast, ← Int.cast_abs] at hprod_gt
          exact_mod_cast hprod_gt
        have hcoeff0 : F₁.coeff 0 * G₁.coeff 0 = 1 := by
          have := congrArg (fun p : ℤ[X] => p.coeff 0) hFG₁
          rw [trinom_coeff_zero hn a, mul_coeff_zero] at this
          exact this.symm
        have hF0_abs : |F₁.coeff 0| = 1 := by
          have := congrArg abs hcoeff0
          rw [abs_mul, abs_one] at this
          exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) this
        have hG0_abs : |G₁.coeff 0| = 1 := by
          have := congrArg abs hcoeff0
          rw [abs_mul, abs_one] at this
          exact Int.eq_one_of_mul_eq_one_left (abs_nonneg _) this
        rcases (by omega : (FC.roots.filter fun z : ℂ => ‖z‖ ≤ 1).card = 0 ∨
            (GC.roots.filter fun z : ℂ => ‖z‖ ≤ 1).card = 0) with hFempty | hGempty
        · have hall : ∀ z ∈ FC.roots, 1 < ‖z‖ := by
            intro z hz
            by_contra! hle
            have hmem : z ∈ FC.roots.filter fun z : ℂ => ‖z‖ ≤ 1 :=
              Multiset.mem_filter.mpr ⟨hz, hle⟩
            exact absurd (Multiset.card_pos_iff_exists_mem.mpr ⟨z, hmem⟩) (by omega)
          have := hgt_one F₁ hF₁mon hF0 hall
          omega
        · have hall : ∀ z ∈ GC.roots, 1 < ‖z‖ := by
            intro z hz
            by_contra! hle
            have hmem : z ∈ GC.roots.filter fun z : ℂ => ‖z‖ ≤ 1 :=
              Multiset.mem_filter.mpr ⟨hz, hle⟩
            exact absurd (Multiset.card_pos_iff_exists_mem.mpr ⟨z, hmem⟩) (by omega)
          have := hgt_one G₁ hG₁mon hG0 hall
          omega

lemma trinom_irreducible_rat {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (ha : (n + 1 : ℤ) < a) :
    Irreducible ((trinom n a).map (algebraMap ℤ ℚ)) :=
  (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (trinom_monic hn a)).mp
    (trinom_irreducible_int hn ha)

lemma add_pow_expand (x y : ℤ) : ∀ m : ℕ, 1 ≤ m →
    ∃ r : ℤ, (x + y) ^ m = x ^ m + (m : ℤ) * x ^ (m - 1) * y + y ^ 2 * r := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; exact ⟨0, by ring⟩
    · obtain ⟨r, hr⟩ := ih (by omega)
      refine ⟨(k : ℤ) * x ^ (k - 1) + x * r + y * r, ?_⟩
      have hkx : x ^ k = x * x ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      rw [pow_succ', pow_succ', Nat.add_sub_cancel, hr, hkx]
      push_cast
      ring

lemma exists_good_a (n B : ℕ) (hn : 2 ≤ n) :
    ∃ a : ℤ, (n + 1 : ℤ) < a ∧ (n : ℤ) ∣ (a - 1) ∧
      ∃ q : ℕ, q.Prime ∧ B < q ∧ (q : ℤ) ∣ discVal n a ∧ ¬ ((q : ℤ) ^ 2 ∣ discVal n a) := by
  let N : ℕ := max (max B n) 2
  let M : ℕ := N.factorial
  let C : ℕ := n ^ n
  let val : ℤ := 1 + (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * (C : ℤ) ^ (n - 1) * (M : ℤ) ^ n
  have hM2 : 2 ≤ M := by
    have : 2 ≤ N := le_max_right _ _
    exact (by decide : 2 ≤ Nat.factorial 2).trans (Nat.factorial_le this)
  have hC4 : 4 ≤ C := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
      _ ≤ n ^ n := Nat.pow_le_pow_right (by omega) hn
  have hval_gt : 1 < val.natAbs := by
    let P : ℤ := ((n - 1 : ℤ) ^ (n - 1)) * (C : ℤ) ^ (n - 1) * (M : ℤ) ^ n
    have hprod_ge : (16 : ℤ) ≤ P := by
      have h1 : (1 : ℤ) ≤ (n - 1 : ℤ) ^ (n - 1) :=
        one_le_pow₀ (by omega : (1 : ℤ) ≤ (n : ℤ) - 1)
      have h2 : (4 : ℤ) ≤ (C : ℤ) ^ (n - 1) :=
        calc (4 : ℤ) = (4 : ℤ) ^ 1 := (pow_one _).symm
          _ ≤ (C : ℤ) ^ 1 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hC4) 1
          _ ≤ (C : ℤ) ^ (n - 1) := pow_le_pow_right₀ (by omega) (by omega)
      have h3 : (4 : ℤ) ≤ (M : ℤ) ^ n :=
        calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
          _ ≤ (M : ℤ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hM2) 2
          _ ≤ (M : ℤ) ^ n := pow_le_pow_right₀ (by omega) hn
      have h12 : (4 : ℤ) ≤ ((n - 1 : ℤ) ^ (n - 1)) * (C : ℤ) ^ (n - 1) :=
        calc (4 : ℤ) = 1 * 4 := by norm_num
          _ ≤ ((n - 1 : ℤ) ^ (n - 1)) * (C : ℤ) ^ (n - 1) :=
            mul_le_mul h1 h2 (by norm_num) (by linarith only [h1])
      dsimp only [P]
      calc (16 : ℤ) = 4 * 4 := by norm_num
        _ ≤ ((n - 1 : ℤ) ^ (n - 1)) * (C : ℤ) ^ (n - 1) * (M : ℤ) ^ n :=
          mul_le_mul h12 h3 (by norm_num) (by linarith only [h12])
    rcases neg_one_pow_eq_or ℤ (n - 1) with h | h
    · have hv : val = 1 + P := by dsimp only [val, P]; rw [h]; ring
      omega
    · have hv : val = 1 - P := by dsimp only [val, P]; rw [h]; ring
      omega
  obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : val.natAbs ≠ 1)
  have hqdvd_val : (q : ℤ) ∣ val := Int.natCast_dvd.mpr hqdvd
  have hqgtN : N < q := by
    by_contra! hle
    have hqM : q ∣ M := Nat.dvd_factorial hqp.pos hle
    have hqMn : (q : ℤ) ∣ (M : ℤ) ^ n :=
      dvd_pow (Int.natCast_dvd_natCast.mpr hqM) (by omega)
    have hqsub : (q : ℤ) ∣ val - 1 := by
      have : val - 1 = (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * (C : ℤ) ^ (n - 1) * (M : ℤ) ^ n := by
        dsimp only [val]; ring
      rw [this]
      exact dvd_mul_of_dvd_right hqMn _
    have hq1 : (q : ℤ) ∣ 1 := by
      have := dvd_sub hqdvd_val hqsub
      simpa using this
    exact hqp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp (isUnit_of_dvd_one hq1))
  have hqB : B < q := lt_of_le_of_lt ((le_max_left B n).trans (le_max_left _ 2)) hqgtN
  have hqn : n < q := lt_of_le_of_lt ((le_max_right B n).trans (le_max_left _ 2)) hqgtN
  let a₀ : ℤ := (C : ℤ) * (M : ℤ)
  have hdisc_a0 : discVal n a₀ = (C : ℤ) * val := by
    have hpow : (C : ℤ) ^ n = (C : ℤ) * (C : ℤ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    dsimp only [discVal, val, a₀]
    rw [mul_pow, hpow]
    have hCeq : (C : ℤ) = (n : ℤ) ^ n := by dsimp only [C]; push_cast; rfl
    rw [← hCeq]; ring
  have hq_a0 : (q : ℤ) ∣ discVal n a₀ := hdisc_a0 ▸ dvd_mul_of_dvd_right hqdvd_val _
  have hq_not_n : ¬ (q : ℤ) ∣ (n : ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hqn
  have hq_not_n1 : ¬ (q : ℤ) ∣ (n - 1 : ℤ) := by
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [← this, Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hq_not_a0 : ¬ (q : ℤ) ∣ a₀ := by
    intro hd
    have hq_nn : (q : ℤ) ∣ (n : ℤ) ^ n := by
      have h1 : (q : ℤ) ∣ (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * a₀ ^ n :=
        dvd_mul_of_dvd_right (dvd_pow hd (by omega)) _
      have := dvd_sub hq_a0 h1
      simpa [discVal] using this
    exact hq_not_n ((Int.prime_iff_natAbs_prime.mpr (by simpa using hqp)).dvd_of_dvd_pow hq_nn)
  obtain ⟨r, hr⟩ := add_pow_expand a₀ (q : ℤ) n (by omega)
  have hdiff : discVal n (a₀ + q) - discVal n a₀ =
      (q : ℤ) * ((-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * (n : ℤ) * a₀ ^ (n - 1)) +
      (q : ℤ) ^ 2 * ((-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * r) := by
    dsimp only [discVal]
    rw [hr]; ring
  have hq_prime_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hqp)
  have hderiv_ndvd : ¬ (q : ℤ) ∣
      ((-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * (n : ℤ) * a₀ ^ (n - 1)) := by
    intro hd
    rcases hq_prime_int.dvd_or_dvd hd with h1 | h2
    · rcases hq_prime_int.dvd_or_dvd h1 with h3 | h4
      · rcases hq_prime_int.dvd_or_dvd h3 with h5 | h6
        · have : IsUnit ((-1 : ℤ) ^ (n - 1)) := isUnit_one.neg.pow _
          exact hq_prime_int.not_isUnit (isUnit_of_dvd_unit h5 this)
        · exact hq_not_n1 (hq_prime_int.dvd_of_dvd_pow h6)
      · exact hq_not_n h4
    · exact hq_not_a0 (hq_prime_int.dvd_of_dvd_pow h2)
  have hnot_both : ¬ ((q : ℤ) ^ 2 ∣ discVal n a₀ ∧ (q : ℤ) ^ 2 ∣ discVal n (a₀ + q)) := by
    rintro ⟨h1, h2⟩
    have hsub := dvd_sub h2 h1
    rw [hdiff] at hsub
    have hq2 := dvd_sub hsub
      (dvd_mul_right ((q : ℤ) ^ 2) ((-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * r))
    simp only [add_sub_cancel_right] at hq2
    rw [pow_two] at hq2
    exact hderiv_ndvd ((mul_dvd_mul_iff_left (by omega : (q : ℤ) ≠ 0)).mp hq2)
  obtain ⟨a₁, hq_a1, hq2_a1⟩ :
      ∃ a₁ : ℤ, (q : ℤ) ∣ discVal n a₁ ∧ ¬ (q : ℤ) ^ 2 ∣ discVal n a₁ := by
    by_cases h2 : (q : ℤ) ^ 2 ∣ discVal n a₀
    · refine ⟨a₀ + q, ?_, fun h => hnot_both ⟨h2, h⟩⟩
      have hd1 : (q : ℤ) ∣ discVal n (a₀ + q) - discVal n a₀ := by
        rw [hdiff]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
      have := dvd_add hd1 hq_a0
      simpa using this
    · exact ⟨a₀, hq_a0, h2⟩
  have hcop : Nat.Coprime (q ^ 2) n :=
    (hqp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hqn)).pow_left 2
  have hbez := Nat.gcd_eq_gcd_ab (q ^ 2) n
  rw [hcop.gcd_eq_one] at hbez
  let u : ℤ := Nat.gcdA (q ^ 2) n
  let v : ℤ := Nat.gcdB (q ^ 2) n
  have huv : (q : ℤ) ^ 2 * u + (n : ℤ) * v = 1 := by
    simpa [u, v, Nat.cast_pow] using hbez.symm
  let a' : ℤ := a₁ * ((n : ℤ) * v) + (q : ℤ) ^ 2 * u
  let k : ℤ := max 0 (n + 2 - a')
  let a : ℤ := a' + k * ((n : ℤ) * (q : ℤ) ^ 2)
  have hnq2_pos : (1 : ℤ) ≤ (n : ℤ) * (q : ℤ) ^ 2 := by
    have : 2 ≤ q := hqp.two_le
    have hq1 : (1 : ℤ) ≤ (q : ℤ) ^ 2 := one_le_pow₀ (by omega)
    exact one_le_mul_of_one_le_of_one_le (by omega) hq1
  have ha_gt : (n + 1 : ℤ) < a := by
    have hk0 : 0 ≤ k := le_max_left _ _
    have hk1 : n + 2 - a' ≤ k := le_max_right _ _
    have hmul : k * 1 ≤ k * ((n : ℤ) * (q : ℤ) ^ 2) := mul_le_mul_of_nonneg_left hnq2_pos hk0
    dsimp only [a]
    omega
  have ha_mod_n : (n : ℤ) ∣ a - 1 := by
    have h1 : a - 1 = (n : ℤ) * (v * (a₁ - 1) + k * (q : ℤ) ^ 2) := by
      dsimp only [a, a']
      linear_combination huv
    exact ⟨_, h1⟩
  have ha_mod_q2 : (q : ℤ) ^ 2 ∣ a - a₁ := by
    have h1 : a - a₁ = (q : ℤ) ^ 2 * (u * (1 - a₁) + k * (n : ℤ)) := by
      dsimp only [a, a']
      linear_combination a₁ * huv
    exact ⟨_, h1⟩
  have hdisc_mod : (q : ℤ) ^ 2 ∣ discVal n a - discVal n a₁ := by
    have hpow : (q : ℤ) ^ 2 ∣ a ^ n - a₁ ^ n := dvd_trans ha_mod_q2 (sub_dvd_pow_sub_pow a a₁ n)
    have : discVal n a - discVal n a₁ =
        (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * (a ^ n - a₁ ^ n) := by
      dsimp only [discVal]; ring
    rw [this]
    exact dvd_mul_of_dvd_right hpow _
  refine ⟨a, ha_gt, ha_mod_n, q, hqp, hqB, ?_, ?_⟩
  · have hq_diff : (q : ℤ) ∣ discVal n a - discVal n a₁ :=
      dvd_trans (dvd_pow_self _ (by decide)) hdisc_mod
    simpa using dvd_add hq_diff hq_a1
  · intro h2
    exact hq2_a1 (by simpa using dvd_sub h2 hdisc_mod)

lemma norm_gen_sub_algebraMap {K : Type} [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (c : ℚ) :
    Algebra.norm ℚ (pb.gen - algebraMap ℚ K c) =
      (-1 : ℚ) ^ pb.dim * (minpoly ℚ pb.gen).eval c := by
  classical
  let E := AlgebraicClosure K
  have hsplit : ((minpoly ℚ pb.gen).map (algebraMap ℚ E)).Splits := IsAlgClosed.splits _
  have hmon : ((minpoly ℚ pb.gen).map (algebraMap ℚ E)).Monic :=
    (minpoly.monic pb.isIntegral_gen).map _
  have hnodup : ((minpoly ℚ pb.gen).aroots E).Nodup :=
    nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable ℚ pb.gen))
  have hroots : ∀ σ : K →ₐ[ℚ] E, σ pb.gen ∈ (minpoly ℚ pb.gen).aroots E := fun σ => by
    rw [mem_roots (hmon.ne_zero), IsRoot.def, eval_map_algebraMap, aeval_algHom_apply,
      minpoly.aeval, map_zero]
  apply (algebraMap ℚ E).injective
  rw [Algebra.norm_eq_prod_embeddings ℚ (E := E), map_mul, map_pow, map_neg, map_one]
  have hprod_roots := congrArg (eval (algebraMap ℚ E c)) (hsplit.eq_prod_roots_of_monic hmon)
  simp only [eval_map_algebraMap, aeval_algebraMap_apply, eval_multiset_prod,
    Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C] at hprod_roots
  change (algebraMap ℚ E) ((minpoly ℚ pb.gen).eval c) = _ at hprod_roots
  rw [hprod_roots]
  have hcard_emb : (Finset.univ : Finset (K →ₐ[ℚ] E)).card = pb.dim := by
    rw [Finset.card_univ, AlgHom.card ℚ K E, PowerBasis.finrank pb]
  have hemb_bij : (Finset.univ : Finset (K →ₐ[ℚ] E)).prod (fun σ => σ pb.gen - algebraMap ℚ E c) =
      (((minpoly ℚ pb.gen).aroots E).map fun r => r - algebraMap ℚ E c).prod := by
    have hbij : (Finset.univ : Finset (K →ₐ[ℚ] E)).val.map (fun σ => σ pb.gen) =
        (minpoly ℚ pb.gen).aroots E := by
      refine Multiset.eq_of_le_of_card_le ?_ ?_
      · rw [Multiset.le_iff_count]
        intro r
        have hnd : ((Finset.univ : Finset (K →ₐ[ℚ] E)).val.map fun σ => σ pb.gen).Nodup := by
          rw [Multiset.nodup_map_iff_inj_on (Finset.univ.nodup)]
          intro σ₁ _ σ₂ _ h
          exact pb.algHom_ext h
        by_cases hr : r ∈ (Finset.univ : Finset (K →ₐ[ℚ] E)).val.map fun σ => σ pb.gen
        · rw [Multiset.count_eq_one_of_mem hnd hr]
          obtain ⟨σ, _, rfl⟩ := Multiset.mem_map.mp hr
          exact Multiset.one_le_count_iff_mem.mpr (hroots σ)
        · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _
      · dsimp only [aroots]
        rw [← hsplit.natDegree_eq_card_roots, (minpoly.monic pb.isIntegral_gen).natDegree_map,
          pb.natDegree_minpoly, Multiset.card_map]
        exact hcard_emb.ge
    change ((Finset.univ : Finset (K →ₐ[ℚ] E)).val.map fun σ => σ pb.gen - algebraMap ℚ E c).prod = _
    rw [← hbij, Multiset.map_map]
    rfl
  have hprod_eq : (∏ σ : K →ₐ[ℚ] E, σ (pb.gen - algebraMap ℚ K c)) =
      ∏ σ : K →ₐ[ℚ] E, (σ pb.gen - algebraMap ℚ E c) := by
    refine Finset.prod_congr rfl fun σ _ => by simp
  rw [hprod_eq, hemb_bij]
  have hneg : (((minpoly ℚ pb.gen).aroots E).map fun r => r - algebraMap ℚ E c).prod =
      (-1 : E) ^ ((minpoly ℚ pb.gen).aroots E).card *
        (((minpoly ℚ pb.gen).aroots E).map fun r => algebraMap ℚ E c - r).prod := by
    have : (((minpoly ℚ pb.gen).aroots E).map fun r => r - algebraMap ℚ E c) =
        (((minpoly ℚ pb.gen).aroots E).map fun r => (-1 : E) * (algebraMap ℚ E c - r)) :=
      Multiset.map_congr rfl fun r _ => by ring
    rw [this, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  rw [hneg]
  dsimp only [aroots]
  rw [← hsplit.natDegree_eq_card_roots, (minpoly.monic pb.isIntegral_gen).natDegree_map,
    ← pb.natDegree_minpoly]

lemma discr_powerBasis_trinom {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (ha : (n + 1 : ℤ) < a)
    {K : Type} [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hmin : minpoly ℚ pb.gen = (trinom n a).map (algebraMap ℤ ℚ)) :
    Algebra.discr ℚ pb.basis = (-1 : ℚ) ^ (n * (n - 1) / 2) * (discVal n a : ℚ) := by
  let Pℚ : ℚ[X] := (trinom n a).map (algebraMap ℤ ℚ)
  have hdeg : Pℚ.natDegree = n := by
    rw [(trinom_monic hn a).natDegree_map, trinom_natDegree hn a]
  have hdim : pb.dim = n := by
    rw [← pb.natDegree_minpoly, hmin]; exact hdeg
  have hroot : pb.gen ^ n + (a : ℚ) • pb.gen + 1 = 0 := by
    have h0 : aeval pb.gen Pℚ = 0 := by
      have := minpoly.aeval ℚ pb.gen
      rwa [hmin] at this
    have hP : Pℚ = X ^ n + C (a : ℚ) * X + 1 := by simp [Pℚ, trinom]
    rw [hP] at h0
    simpa [Algebra.smul_def] using h0
  have hderiv_val : aeval pb.gen (minpoly ℚ pb.gen).derivative =
      (n : ℚ) • pb.gen ^ (n - 1) + algebraMap ℚ K (a : ℚ) := by
    rw [hmin]
    have hPd : Pℚ.derivative = (C (n : ℚ) * X ^ (n - 1) + C (a : ℚ)) := by
      dsimp only [Pℚ]
      rw [Polynomial.derivative_map, trinom_derivative n a]
      simp
    change aeval pb.gen Pℚ.derivative = _
    rw [hPd]
    simp [Algebra.smul_def]
  have hprod_id : pb.gen * aeval pb.gen (minpoly ℚ pb.gen).derivative =
      -(((n - 1 : ℚ) * (a : ℚ)) • pb.gen + algebraMap ℚ K (n : ℚ)) := by
    rw [hderiv_val]
    have hpow : pb.gen * pb.gen ^ (n - 1) = pb.gen ^ n := by
      rw [← pow_succ', show (n - 1) + 1 = n by omega]
    have h1 : pb.gen * ((n : ℚ) • pb.gen ^ (n - 1) + algebraMap ℚ K (a : ℚ)) =
        (n : ℚ) • pb.gen ^ n + (a : ℚ) • pb.gen := by
      rw [mul_add, Algebra.mul_smul_comm, hpow, mul_comm pb.gen, ← Algebra.smul_def]
    rw [h1]
    have hgn : pb.gen ^ n = -((a : ℚ) • pb.gen) - 1 := by
      linear_combination hroot
    rw [hgn]
    simp only [Algebra.smul_def, map_sub, map_mul, map_one]
    ring
  have hnorm_gen : Algebra.norm ℚ pb.gen = (-1 : ℚ) ^ n := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hmin, hdim]
    have hc0 : Pℚ.coeff 0 = 1 := by
      simp [Pℚ, coeff_map, trinom_coeff_zero hn a]
    change (-1 : ℚ) ^ n * Pℚ.coeff 0 = _
    rw [hc0, mul_one]
  have hden_ne : ((n - 1 : ℚ) * (a : ℚ)) ≠ 0 := by
    have h1 : (1 : ℚ) ≤ (n : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    have h2 : (0 : ℚ) < (a : ℚ) := by
      have : ((n : ℚ) + 1) < (a : ℚ) := by exact_mod_cast ha
      linarith
    exact mul_ne_zero (by linarith) h2.ne'
  let c : ℚ := - (n : ℚ) / ((n - 1 : ℚ) * (a : ℚ))
  have hfactor : -(((n - 1 : ℚ) * (a : ℚ)) • pb.gen + algebraMap ℚ K (n : ℚ)) =
      (-((n - 1 : ℚ) * (a : ℚ))) • (pb.gen - algebraMap ℚ K c) := by
    have hc_mul : -((n - 1 : ℚ) * (a : ℚ)) * c = (n : ℚ) := by
      dsimp only [c]; rw [neg_mul, mul_div_cancel₀ _ hden_ne]; ring
    rw [smul_sub, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, ← map_mul, hc_mul, map_neg]
    ring
  have hnorm_rhs : Algebra.norm ℚ (-(((n - 1 : ℚ) * (a : ℚ)) • pb.gen + algebraMap ℚ K (n : ℚ))) =
      (-1 : ℚ) ^ n * (discVal n a : ℚ) := by
    rw [hfactor, Algebra.smul_def, map_mul, Algebra.norm_algebraMap, norm_gen_sub_algebraMap pb c,
      hdim, hmin, PowerBasis.finrank pb, hdim]
    have hPev : Pℚ.eval c = c ^ n + (a : ℚ) * c + 1 := by simp [Pℚ, trinom]
    change (-((n - 1 : ℚ) * (a : ℚ))) ^ n * ((-1 : ℚ) ^ n * Pℚ.eval c) = _
    rw [hPev]
    have hmul_pow : (-((n - 1 : ℚ) * (a : ℚ))) ^ n * (-1 : ℚ) ^ n = ((n - 1 : ℚ) * (a : ℚ)) ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [← mul_assoc, hmul_pow]
    have hcalc : ((n - 1 : ℚ) * (a : ℚ)) ^ n * (c ^ n + (a : ℚ) * c + 1) =
        (-1 : ℚ) ^ n * (discVal n a : ℚ) := by
      dsimp only [c, discVal]
      have hn_eq : ((n - 1 : ℚ) * (a : ℚ)) ^ n =
          ((n - 1 : ℚ) * (a : ℚ)) * ((n - 1 : ℚ) * (a : ℚ)) ^ (n - 1) := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega]
      have han : (a : ℚ) * (a : ℚ) ^ (n - 1) = (a : ℚ) ^ n := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega]
      have hsign : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - 1) = -1 := by
        rw [← pow_add, show n + (n - 1) = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      push_cast
      rw [div_pow, mul_add, mul_add]
      have hterm1 : ((n - 1 : ℚ) * (a : ℚ)) ^ n * ((-(n : ℚ)) ^ n / ((n - 1 : ℚ) * (a : ℚ)) ^ n) =
          (-(n : ℚ)) ^ n := mul_div_cancel₀ _ (pow_ne_zero n hden_ne)
      have hterm2 : ((n - 1 : ℚ) * (a : ℚ)) ^ n * ((a : ℚ) * (-(n : ℚ) / ((n - 1 : ℚ) * (a : ℚ)))) =
          -(n : ℚ) * (a : ℚ) * ((n - 1 : ℚ) * (a : ℚ)) ^ (n - 1) := by
        rw [hn_eq]
        calc ((n - 1 : ℚ) * (a : ℚ)) * ((n - 1 : ℚ) * (a : ℚ)) ^ (n - 1) *
              ((a : ℚ) * (-(n : ℚ) / ((n - 1 : ℚ) * (a : ℚ))))
            = (a : ℚ) * ((n - 1 : ℚ) * (a : ℚ)) ^ (n - 1) *
              (((n - 1 : ℚ) * (a : ℚ)) * (-(n : ℚ) / ((n - 1 : ℚ) * (a : ℚ)))) := by ring
          _ = -(n : ℚ) * (a : ℚ) * ((n - 1 : ℚ) * (a : ℚ)) ^ (n - 1) := by
              rw [mul_div_cancel₀ _ hden_ne]; ring
      rw [hterm1, hterm2, mul_one, hn_eq, mul_pow, neg_pow, mul_add]
      linear_combination -((n - 1 : ℚ) ^ (n - 1)) * han -
        ((n - 1 : ℚ) ^ (n - 1) * (a : ℚ) ^ n) * hsign
    exact hcalc
  have hnorm_deriv : Algebra.norm ℚ (aeval pb.gen (minpoly ℚ pb.gen).derivative) =
      (discVal n a : ℚ) := by
    have hmul := congrArg (Algebra.norm ℚ) hprod_id
    rw [map_mul, hnorm_gen, hnorm_rhs] at hmul
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℚ) ≠ 0)) hmul
  rw [Algebra.discr_powerBasis_eq_norm ℚ pb, PowerBasis.finrank pb, hdim, hnorm_deriv]

lemma exists_sq_mul_discr_eq {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (ha : (n + 1 : ℤ) < a)
    {K : Type} [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hmin : minpoly ℚ pb.gen = (trinom n a).map (algebraMap ℤ ℚ)) :
    ∃ m : ℤ, m ^ 2 * NumberField.discr K =
      (-1 : ℤ) ^ (n * (n - 1) / 2) * discVal n a := by
  have hgen_int : IsIntegral ℤ pb.gen := by
    refine ⟨trinom n a, trinom_monic hn a, ?_⟩
    change aeval pb.gen (trinom n a) = 0
    rw [← aeval_map_algebraMap ℚ, ← hmin]
    exact minpoly.aeval ℚ pb.gen
  let bO := NumberField.RingOfIntegers.basis K
  let b := NumberField.integralBasis K
  let e : Fin pb.dim ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K) := b.indexEquiv pb.basis |>.symm
  let b' : Module.Basis (Fin pb.dim) ℚ K := b.reindex e.symm
  let bO' : Module.Basis (Fin pb.dim) ℤ (𝓞 K) := bO.reindex e.symm
  let M_int : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := fun i j => bO'.repr ⟨pb.basis j, by
    rw [PowerBasis.coe_basis]; exact hgen_int.pow _⟩ i
  have htoMat : b'.toMatrix pb.basis = M_int.map (algebraMap ℤ ℚ) := by
    ext i j
    rw [Matrix.map_apply, Module.Basis.toMatrix_apply]
    have h1 : pb.basis j = ∑ k, (M_int k j : ℚ) • b' k := by
      have h2 := (bO'.sum_repr ⟨pb.basis j, by
        rw [PowerBasis.coe_basis]; exact hgen_int.pow _⟩).symm
      have h3 := congrArg (algebraMap (𝓞 K) K) h2
      rw [map_sum] at h3
      refine h3.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      have hbk : algebraMap (𝓞 K) K (bO' k) = b' k := by
        dsimp only [b', b, bO', bO]
        rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
        exact (NumberField.integralBasis_apply K (e k)).symm
      rw [hbk]
    rw [h1, map_sum]
    simp [Finsupp.single_apply]
  have hdiscr_rel : Algebra.discr ℚ pb.basis = (b'.toMatrix pb.basis).det ^ 2 * Algebra.discr ℚ b' := by
    have hdisc := Algebra.discr_of_matrix_vecMul b' (b'.toMatrix pb.basis)
    have hvec : Matrix.vecMul (b' : Fin pb.dim → K) ((b'.toMatrix pb.basis).map (algebraMap ℚ K)) =
        pb.basis := by
      ext j
      rw [Matrix.vecMul, dotProduct]
      exact (Finset.sum_congr rfl fun k _ => by
        rw [Matrix.map_apply, Module.Basis.toMatrix_apply, mul_comm, ← Algebra.smul_def]).trans
        (b'.sum_repr (pb.basis j))
    rw [hvec] at hdisc
    exact hdisc
  have hdiscr_b' : Algebra.discr ℚ b' = (NumberField.discr K : ℚ) := by
    rw [show (b' : Fin pb.dim → K) = b ∘ e.symm.symm from by
      ext k; simp [b', Module.Basis.reindex_apply],
      Algebra.discr_reindex ℚ b e.symm, ← NumberField.coe_discr K]
  have hdiscr_pb := discr_powerBasis_trinom hn ha pb hmin
  refine ⟨M_int.det, ?_⟩
  apply Rat.intCast_inj.mp
  push_cast
  rw [← hdiscr_pb, hdiscr_rel, htoMat, hdiscr_b']
  rfl

lemma odd_discVal {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (hmod : (n : ℤ) ∣ a - 1) :
    ¬ ((2 : ℤ) ∣ discVal n a) := by
  intro h2
  dsimp only [discVal] at h2
  rcases Int.even_or_odd (n : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2n : (2 : ℤ) ∣ (n : ℤ) := ⟨k, by omega⟩
    have h2nn : (2 : ℤ) ∣ (n : ℤ) ^ n := dvd_pow h2n (by omega)
    have h2term : (2 : ℤ) ∣ (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * a ^ n := by
      have := dvd_sub h2 h2nn; simpa using this
    have h2a1 : (2 : ℤ) ∣ a - 1 := dvd_trans h2n hmod
    have h2a : ¬ (2 : ℤ) ∣ a := fun ha2 => by
      have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub ha2 h2a1
      omega
    have h2n1 : ¬ (2 : ℤ) ∣ (n : ℤ) - 1 := fun h => by
      have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub h2n h
      omega
    have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases hp2.dvd_or_dvd h2term with h1 | h3
    · rcases hp2.dvd_or_dvd h1 with h4 | h5
      · exact hp2.not_isUnit (isUnit_of_dvd_unit h4 (isUnit_one.neg.pow _))
      · exact h2n1 (hp2.dvd_of_dvd_pow h5)
    · exact h2a (hp2.dvd_of_dvd_pow h3)
  · have h2n1 : (2 : ℤ) ∣ (n : ℤ) - 1 := ⟨k, by omega⟩
    have h2term : (2 : ℤ) ∣ (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * a ^ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow h2n1 (by omega)) _) _
    have h2nn : (2 : ℤ) ∣ (n : ℤ) ^ n := by
      have := dvd_sub h2 h2term; simpa using this
    have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h2n := hp2.dvd_of_dvd_pow h2nn
    obtain ⟨m, hm⟩ := h2n
    omega

lemma lift_poly_zmod (p : ℕ) [Fact p.Prime] (Q : (ZMod p)[X]) :
    ∃ Q_int : ℤ[X], Q_int.map (Int.castRingHom (ZMod p)) = Q := by
  let Q_int : ℤ[X] := ∑ i ∈ Q.support, C ((Q.coeff i).val : ℤ) * X ^ i
  refine ⟨Q_int, ?_⟩
  ext i
  rw [coeff_map]
  simp only [Q_int, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with hi
  · simp
  · simp [notMem_support_iff.mp hi]

lemma int_poly_mod_p_eq_zero {p : ℕ} [Fact p.Prime] {F : ℤ[X]}
    (h : F.map (Int.castRingHom (ZMod p)) = 0) : ∃ R : ℤ[X], F = C (p : ℤ) * R := by
  have hdvd : ∀ i, (p : ℤ) ∣ F.coeff i := fun i => by
    have h0 := congrArg (fun g => g.coeff i) h
    rw [coeff_map, coeff_zero] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (F.coeff i) p).mp h0
  let R : ℤ[X] := ∑ i ∈ F.support, C (F.coeff i / (p : ℤ)) * X ^ i
  refine ⟨R, ?_⟩
  ext i
  rw [coeff_C_mul]
  simp only [R, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with hi
  · exact (Int.mul_ediv_cancel' (hdvd i)).symm
  · rw [notMem_support_iff.mp hi, mul_zero]

lemma trinom_mod_p_factor {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (hmod : (n : ℤ) ∣ a - 1)
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] (hp_discVal : (p : ℤ) ∣ discVal n a) :
    p ≠ 2 ∧ ∃ (r : ZMod p) (Q : (ZMod p)[X]),
      Q.Monic ∧ Q.natDegree = n - 2 ∧
      (trinom n a).map (Int.castRingHom (ZMod p)) = (X - C r) ^ 2 * Q ∧
      IsCoprime ((X - C r) ^ 2) Q ∧
      IsCoprime ((trinom n a).map (Int.castRingHom (ZMod p))).derivative Q := by
  classical
  have hp_ne_two : p ≠ 2 := fun h2 => odd_discVal hn hmod (by simpa [h2] using hp_discVal)
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_not_n : ¬ (p : ℤ) ∣ (n : ℤ) := by
    intro hpn
    have h1 : (p : ℤ) ∣ (n : ℤ) ^ n := dvd_pow hpn (by omega)
    have h2 : (p : ℤ) ∣ (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * a ^ n := by
      have := dvd_sub hp_discVal h1; simpa [discVal] using this
    rcases hp_int.dvd_or_dvd h2 with h3 | h4
    · rcases hp_int.dvd_or_dvd h3 with h5 | h6
      · exact hp_int.not_isUnit (isUnit_of_dvd_unit h5 (isUnit_one.neg.pow _))
      · have hpn1 := hp_int.dvd_of_dvd_pow h6
        have : (p : ℤ) ∣ 1 := by simpa using dvd_sub hpn hpn1
        exact hp_int.not_isUnit (isUnit_of_dvd_one this)
    · have hpa := hp_int.dvd_of_dvd_pow h4
      have hpa1 := dvd_trans hpn hmod
      have : (p : ℤ) ∣ 1 := by simpa using dvd_sub hpa hpa1
      exact hp_int.not_isUnit (isUnit_of_dvd_one this)
  have hp_not_n1 : ¬ (p : ℤ) ∣ (n : ℤ) - 1 := by
    intro hpn1
    have h1 : (p : ℤ) ∣ (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * a ^ n :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hpn1 (by omega)) _) _
    have h2 : (p : ℤ) ∣ (n : ℤ) ^ n := by
      have := dvd_sub hp_discVal h1; simpa [discVal] using this
    exact hp_not_n (hp_int.dvd_of_dvd_pow h2)
  have hp_not_a : ¬ (p : ℤ) ∣ a := by
    intro hpa
    have h1 : (p : ℤ) ∣ (-1 : ℤ) ^ (n - 1) * ((n - 1 : ℤ) ^ (n - 1)) * a ^ n :=
      dvd_mul_of_dvd_right (dvd_pow hpa (by omega)) _
    have h2 : (p : ℤ) ∣ (n : ℤ) ^ n := by
      have := dvd_sub hp_discVal h1; simpa [discVal] using this
    exact hp_not_n (hp_int.dvd_of_dvd_pow h2)
  let modp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Pp : (ZMod p)[X] := (trinom n a).map modp
  have hn_ne : (n : ZMod p) ≠ 0 := by
    intro h; exact hp_not_n ((ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) p).mp (by simpa using h))
  have hn1_ne : ((n - 1 : ℤ) : ZMod p) ≠ 0 := by
    intro h; exact hp_not_n1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h; exact hp_not_a ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hden_ne : ((n - 1 : ℤ) : ZMod p) * (a : ZMod p) ≠ 0 := mul_ne_zero hn1_ne ha_ne
  let r : ZMod p := -(n : ZMod p) / (((n - 1 : ℤ) : ZMod p) * (a : ZMod p))
  have hr_ne : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn_ne) hden_ne
  have hdisc_zero : (discVal n a : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_discVal
  have hPpd : Pp.derivative = C (n : ZMod p) * X ^ (n - 1) + C (a : ZMod p) := by
    dsimp only [Pp]
    rw [Polynomial.derivative_map, trinom_derivative n a]
    simp [modp]
  have hPpd_r : Pp.derivative.eval r = 0 := by
    rw [hPpd]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    dsimp only [r]
    rw [div_pow, neg_pow]
    have hmul_den : (((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ^ (n - 1) ≠ 0 :=
      pow_ne_zero _ hden_ne
    apply mul_left_cancel₀ hmul_den
    rw [mul_zero, mul_add]
    have h1 : (((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ^ (n - 1) *
        ((n : ZMod p) * ((-1 : ZMod p) ^ (n - 1) * (n : ZMod p) ^ (n - 1) /
          (((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ^ (n - 1))) =
        (-1 : ZMod p) ^ (n - 1) * (n : ZMod p) ^ n := by
      have hpn : (n : ZMod p) * (n : ZMod p) ^ (n - 1) = (n : ZMod p) ^ n := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega]
      calc (((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ^ (n - 1) *
            ((n : ZMod p) * ((-1 : ZMod p) ^ (n - 1) * (n : ZMod p) ^ (n - 1) /
              (((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ^ (n - 1)))
          = (-1 : ZMod p) ^ (n - 1) * ((n : ZMod p) * (n : ZMod p) ^ (n - 1)) *
            ((((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ^ (n - 1) /
              (((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ^ (n - 1)) := by ring
        _ = (-1 : ZMod p) ^ (n - 1) * (n : ZMod p) ^ n := by rw [div_self hmul_den, mul_one, hpn]
    have h2 : (((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ^ (n - 1) * (a : ZMod p) =
        ((n - 1 : ℤ) : ZMod p) ^ (n - 1) * (a : ZMod p) ^ n := by
      rw [mul_pow, mul_assoc]
      congr 1
      rw [← pow_succ, show (n - 1) + 1 = n by omega]
    rw [h1, h2]
    have hd0 : (n : ZMod p) ^ n + (-1 : ZMod p) ^ (n - 1) *
        ((n - 1 : ℤ) : ZMod p) ^ (n - 1) * (a : ZMod p) ^ n = 0 := by
      simpa [discVal] using hdisc_zero
    have hsign : (-1 : ZMod p) ^ (n - 1) * (-1 : ZMod p) ^ (n - 1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ZMod p) ^ (n - 1) * (n : ZMod p) ^ n +
          ((n - 1 : ℤ) : ZMod p) ^ (n - 1) * (a : ZMod p) ^ n
        = (-1 : ZMod p) ^ (n - 1) *
          ((n : ZMod p) ^ n + (-1 : ZMod p) ^ (n - 1) *
            ((n - 1 : ℤ) : ZMod p) ^ (n - 1) * (a : ZMod p) ^ n) := by
          rw [mul_add, ← mul_assoc ((-1 : ZMod p) ^ (n - 1)),
            ← mul_assoc ((-1 : ZMod p) ^ (n - 1)), hsign, one_mul]
      _ = 0 := by rw [hd0, mul_zero]
  have hPp_r : Pp.eval r = 0 := by
    have h1 : (n : ZMod p) * Pp.eval r =
        r * Pp.derivative.eval r + (((n - 1 : ℤ) : ZMod p) * (a : ZMod p) * r + (n : ZMod p)) := by
      have hPp_ev : Pp.eval r = r ^ n + (a : ZMod p) * r + 1 := by simp [Pp, trinom, modp]
      have hPpd_ev : Pp.derivative.eval r = (n : ZMod p) * r ^ (n - 1) + (a : ZMod p) := by
        rw [hPpd]; simp
      have hrn : r * r ^ (n - 1) = r ^ n := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega]
      rw [hPp_ev, hPpd_ev]
      push_cast
      linear_combination -(n : ZMod p) * hrn
    have h2 : ((n - 1 : ℤ) : ZMod p) * (a : ZMod p) * r + (n : ZMod p) = 0 := by
      dsimp only [r]; rw [mul_div_cancel₀ _ hden_ne]; ring
    rw [hPpd_r, mul_zero, h2, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hn_ne
  obtain ⟨S₁, hS₁⟩ := dvd_iff_isRoot.mpr hPp_r
  have hS₁_r : S₁.eval r = 0 := by
    have h := congrArg (eval r) (congrArg derivative hS₁)
    rw [hPpd_r, derivative_mul, derivative_X_sub_C] at h
    simpa using h.symm
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hS₁_r
  have hPp_fac : Pp = (X - C r) ^ 2 * Q := by
    rw [hS₁, hQ, pow_two, mul_assoc]
  have hPp_mon : Pp.Monic := (trinom_monic hn a).map modp
  have hQ_mon : Q.Monic := by
    have h1 : ((X - C r) ^ 2).Monic := (monic_X_sub_C r).pow 2
    have h2 : ((X - C r) ^ 2 * Q).leadingCoeff = 1 := hPp_fac ▸ hPp_mon.leadingCoeff
    rwa [leadingCoeff_mul, h1.leadingCoeff, one_mul] at h2
  have hQ_deg : Q.natDegree = n - 2 := by
    have h1 : Pp.natDegree = n := by rw [(trinom_monic hn a).natDegree_map, trinom_natDegree hn a]
    have h2 : ((X - C r) ^ 2).natDegree = 2 := by
      rw [(monic_X_sub_C r).natDegree_pow 2, natDegree_X_sub_C]
    rw [hPp_fac, ((monic_X_sub_C r).pow 2).natDegree_mul' hQ_mon.ne_zero, h2] at h1
    omega
  have hQ_r_ne : Q.eval r ≠ 0 := by
    have hdd1 : Pp.derivative.derivative.eval r =
        (n : ZMod p) * ((n - 1 : ℤ) : ZMod p) * r ^ (n - 2) := by
      rw [hPpd, derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [show ((n - 1 : ℕ) : ZMod p) = ((n - 1 : ℤ) : ZMod p) by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_sub (by omega : 1 ≤ n)]; simp,
        show n - 1 - 1 = n - 2 by omega]
      ring
    have hdd2 : Pp.derivative.derivative.eval r = 2 * Q.eval r := by
      rw [hPp_fac, pow_two]
      simp only [derivative_mul, map_add, derivative_X_sub_C, eval_add, eval_mul,
        eval_sub, eval_X, eval_C, eval_one, sub_self, zero_mul, mul_zero, zero_add, add_zero]
      ring
    intro h0
    rw [h0, mul_zero] at hdd2
    rw [hdd1] at hdd2
    exact mul_ne_zero (mul_ne_zero hn_ne hn1_ne) (pow_ne_zero (n - 2) hr_ne) hdd2
  have hcop_Xr_Q : IsCoprime ((X - C r) ^ 2) Q :=
    ((Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr
      (fun h => hQ_r_ne (dvd_iff_isRoot.mp h))).pow_left
  have hcop_Ppd_Q : IsCoprime Pp.derivative Q := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    by_contra hnu
    let d := EuclideanDomain.gcd Pp.derivative Q
    have hd0 : d ≠ 0 := fun h => hQ_mon.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).2
    have hd_pos : 0 < d.natDegree :=
      Nat.pos_of_ne_zero fun h0 => hnu (isUnit_iff_degree_eq_zero.mpr
        (by rw [degree_eq_natDegree hd0, h0]; rfl))
    let Fbar := AlgebraicClosure (ZMod p)
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (d.map (algebraMap (ZMod p) Fbar))
      (by rw [degree_map_eq_of_injective (algebraMap (ZMod p) Fbar).injective,
        degree_eq_natDegree hd0]; exact_mod_cast hd_pos.ne')
    have hβd : aeval β d = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hβ
    have hβPpd : aeval β Pp.derivative = 0 := by
      obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_left Pp.derivative Q
      rw [hk, map_mul, hβd, zero_mul]
    have hβQ : aeval β Q = 0 := by
      obtain ⟨k, hk⟩ := EuclideanDomain.gcd_dvd_right Pp.derivative Q
      rw [hk, map_mul, hβd, zero_mul]
    have hβPp : aeval β Pp = 0 := by rw [hPp_fac, map_mul, hβQ, mul_zero]
    have hlin : ((n - 1 : ℤ) : Fbar) * (a : Fbar) * β + (n : Fbar) = 0 := by
      have h1 : aeval β Pp = β ^ n + (a : Fbar) * β + 1 := by
        simp [Pp, trinom, modp]
      have h2 : aeval β Pp.derivative = (n : Fbar) * β ^ (n - 1) + (a : Fbar) := by
        rw [hPpd]; simp
      have hbn : β * β ^ (n - 1) = β ^ n := by
        rw [← pow_succ', show (n - 1) + 1 = n by omega]
      rw [h1] at hβPp
      rw [h2] at hβPpd
      push_cast
      linear_combination (n : Fbar) * hβPp - β * hβPpd + (n : Fbar) * hbn
    have hβ_eq : β = algebraMap (ZMod p) Fbar r := by
      have hdenF : algebraMap (ZMod p) Fbar (((n - 1 : ℤ) : ZMod p) * (a : ZMod p)) ≠ 0 :=
        (map_ne_zero_iff (algebraMap (ZMod p) Fbar) (algebraMap (ZMod p) Fbar).injective).mpr hden_ne
      apply mul_left_cancel₀ hdenF
      rw [← map_mul, show ((n - 1 : ℤ) : ZMod p) * (a : ZMod p) * r = -(n : ZMod p) from
        mul_div_cancel₀ _ hden_ne, map_neg, map_mul, map_intCast, map_intCast, map_natCast]
      linear_combination hlin
    rw [hβ_eq, aeval_algebraMap_apply] at hβQ
    exact hQ_r_ne ((algebraMap (ZMod p) Fbar).injective (by simpa using hβQ))
  exact ⟨hp_ne_two, r, Q, hQ_mon, hQ_deg, hPp_fac, hcop_Xr_Q, hcop_Ppd_Q⟩

lemma trinom_ideals_of_mod_p {n : ℕ} (hn : 2 ≤ n) {a : ℤ}
    {p : ℕ} (hp : p.Prime) [Fact p.Prime]
    (r : ZMod p) (Q : (ZMod p)[X]) (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = n - 2)
    (hPp_fac : (trinom n a).map (Int.castRingHom (ZMod p)) = (X - C r) ^ 2 * Q)
    (hcop_Xr_Q : IsCoprime ((X - C r) ^ 2) Q)
    (hcop_Ppd_Q : IsCoprime ((trinom n a).map (Int.castRingHom (ZMod p))).derivative Q)
    (hp_ne_two : p ≠ 2)
    {K : Type} [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hmin : minpoly ℚ pb.gen = (trinom n a).map (algebraMap ℤ ℚ)) :
    ∃ I₁ I₂ : Ideal (𝓞 K),
      IsCoprime I₁ I₂ ∧
      I₁ * I₂ = Ideal.span {(p : 𝓞 K)} ∧
      IsCoprime (differentIdeal ℤ (𝓞 K)) I₂ ∧
      I₁.absNorm = p ^ 2 ∧
      ¬ I₁ ∣ differentIdeal ℤ (𝓞 K) := by
  classical
  let Pℚ : ℚ[X] := (trinom n a).map (algebraMap ℤ ℚ)
  let modp : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) h2d
    have := hp.two_le
    omega
  let r_int : ℤ := (r.val : ℤ)
  have hr_cast : (r_int : ZMod p) = r := by simp [r_int]
  obtain ⟨Q_int, hQ_cast⟩ := lift_poly_zmod p Q
  have hfac_mod : (trinom n a - (X - C r_int) ^ 2 * Q_int).map modp = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      map_X, map_C, hQ_cast]
    change (trinom n a).map modp - (X - C (r_int : ZMod p)) ^ 2 * Q = 0
    rw [hr_cast, hPp_fac, sub_self]
  obtain ⟨R_int, hR_int⟩ := int_poly_mod_p_eq_zero hfac_mod
  obtain ⟨Up, Vp, hUVp⟩ := hcop_Xr_Q
  obtain ⟨U_int, hU_cast⟩ := lift_poly_zmod p Up
  obtain ⟨V_int, hV_cast⟩ := lift_poly_zmod p Vp
  have hUV_mod : (1 - (U_int * (X - C r_int) ^ 2 + V_int * Q_int)).map modp = 0 := by
    dsimp only [modp]
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      hU_cast, hV_cast, hQ_cast, show Int.castRingHom (ZMod p) r_int = r from hr_cast]
    exact sub_eq_zero.mpr hUVp.symm
  obtain ⟨W_int, hW_int⟩ := int_poly_mod_p_eq_zero hUV_mod
  obtain ⟨Ap, Bp, hABp⟩ := hcop_Ppd_Q
  obtain ⟨A_int, hA_cast⟩ := lift_poly_zmod p Ap
  obtain ⟨B_int, hB_cast⟩ := lift_poly_zmod p Bp
  have hAB_mod : (1 - (A_int * (trinom n a).derivative + B_int * Q_int)).map modp = 0 := by
    dsimp only [modp]
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, hA_cast, hB_cast, hQ_cast, ← Polynomial.derivative_map]
    exact sub_eq_zero.mpr hABp.symm
  obtain ⟨C_int, hC_int⟩ := int_poly_mod_p_eq_zero hAB_mod
  have hgen_int : IsIntegral ℤ pb.gen := by
    refine ⟨trinom n a, trinom_monic hn a, ?_⟩
    change aeval pb.gen (trinom n a) = 0
    rw [← aeval_map_algebraMap ℚ, ← hmin]
    exact minpoly.aeval ℚ pb.gen
  let α : 𝓞 K := ⟨pb.gen, hgen_int⟩
  have hPα : aeval α (trinom n a) = 0 := by
    apply Subtype.ext
    change algebraMap (𝓞 K) K (aeval α (trinom n a)) = 0
    rw [← aeval_algebraMap_apply, show algebraMap (𝓞 K) K α = pb.gen from rfl,
      ← aeval_map_algebraMap ℚ, ← hmin]
    exact minpoly.aeval ℚ pb.gen
  have hmin_α : minpoly ℤ α = trinom n a := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K (IsIntegralClosure.isIntegral ℤ K α)
    have h2 : (minpoly ℤ α).map (algebraMap ℤ ℚ) = (trinom n a).map (algebraMap ℤ ℚ) :=
      h1.symm.trans hmin
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ) h2
  have hcond_diff : conductor ℤ α * differentIdeal ℤ (𝓞 K) =
      Ideal.span {aeval α (trinom n a).derivative} := by
    rw [← hmin_α]
    exact conductor_mul_differentIdeal ℤ ℚ K α pb.adjoin_gen_eq_top
  have hP'_cond : aeval α (trinom n a).derivative ∈ conductor ℤ α := by
    have h1 : Ideal.span {aeval α (trinom n a).derivative} ≤ conductor ℤ α := by
      rw [← hcond_diff]; exact Ideal.mul_le_left
    exact h1 (Ideal.subset_span rfl)
  have hP'_diff : aeval α (trinom n a).derivative ∈ differentIdeal ℤ (𝓞 K) := by
    have h1 : Ideal.span {aeval α (trinom n a).derivative} ≤ differentIdeal ℤ (𝓞 K) := by
      rw [← hcond_diff]; exact Ideal.mul_le_right
    exact h1 (Ideal.subset_span rfl)
  let I₁ : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), (α - (r_int : 𝓞 K)) ^ 2}
  let I₂ : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), aeval α Q_int}
  have hUV_α : aeval α U_int * (α - (r_int : 𝓞 K)) ^ 2 + aeval α V_int * aeval α Q_int +
      (p : 𝓞 K) * aeval α W_int = 1 := by
    have := congrArg (aeval α) hW_int
    simp only [map_sub, map_one, map_add, map_mul, map_pow, aeval_X, aeval_C] at this
    simp only [eq_intCast, Int.cast_natCast] at this
    linear_combination -this
  have hcop_I1I2 : IsCoprime I₁ I₂ := by
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨aeval α U_int * (α - (r_int : 𝓞 K)) ^ 2 + (p : 𝓞 K) * aeval α W_int,
      I₁.add_mem (I₁.mul_mem_left _ (Ideal.subset_span (by simp)))
        (I₁.mul_mem_right _ (Ideal.subset_span (by simp))),
      aeval α V_int * aeval α Q_int,
      I₂.mul_mem_left _ (Ideal.subset_span (by simp)), ?_⟩
    linear_combination hUV_α
  have hI1I2_eq : I₁ * I₂ = Ideal.span {(p : 𝓞 K)} := by
    apply le_antisymm
    · rw [Ideal.span_mul_span, Ideal.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · have hrel := congrArg (aeval α) hR_int
        simp only [map_sub, hPα, zero_sub, map_mul, map_pow, aeval_X, aeval_C] at hrel
        simp only [eq_intCast, Int.cast_natCast] at hrel
        have heq : (α - (r_int : 𝓞 K)) ^ 2 * aeval α Q_int = (p : 𝓞 K) * (-aeval α R_int) := by
          linear_combination -hrel
        change (α - (r_int : 𝓞 K)) ^ 2 * aeval α Q_int ∈ Ideal.span {(p : 𝓞 K)}
        rw [heq]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.mul_eq_inf_of_isCoprime hcop_I1I2]
      exact le_inf (Ideal.span_le.mpr (by rintro _ rfl; exact Ideal.subset_span (by simp)))
        (Ideal.span_le.mpr (by rintro _ rfl; exact Ideal.subset_span (by simp)))
  have hAB_α : aeval α A_int * aeval α (trinom n a).derivative + aeval α B_int * aeval α Q_int +
      (p : 𝓞 K) * aeval α C_int = 1 := by
    have := congrArg (aeval α) hC_int
    simp only [map_sub, map_one, map_add, map_mul, aeval_C] at this
    simp only [eq_intCast, Int.cast_natCast] at this
    linear_combination -this
  have hcop_diff_I2 : IsCoprime (differentIdeal ℤ (𝓞 K)) I₂ := by
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨aeval α A_int * aeval α (trinom n a).derivative,
      (differentIdeal ℤ (𝓞 K)).mul_mem_left _ hP'_diff,
      aeval α B_int * aeval α Q_int + (p : 𝓞 K) * aeval α C_int,
      I₂.add_mem (I₂.mul_mem_left _ (Ideal.subset_span (by simp)))
        (I₂.mul_mem_right _ (Ideal.subset_span (by simp))), ?_⟩
    linear_combination hAB_α
  have hI2_norm : I₂.absNorm = p ^ (n - 2) := by
    let ψ : ℤ[X] →+* 𝓞 K ⧸ I₂ := (Ideal.Quotient.mk I₂).comp (aeval α).toRingHom
    have hψ_surj : Function.Surjective ψ := by
      intro y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      let c : 𝓞 K := aeval α A_int * aeval α (trinom n a).derivative
      have hc_cond : c ∈ conductor ℤ α := (conductor ℤ α).mul_mem_left _ hP'_cond
      have hcz_mem : c * z ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) := hc_cond z
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hcz_mem
      obtain ⟨f, hf⟩ := hcz_mem
      change aeval α f = c * z at hf
      refine ⟨f, ?_⟩
      change Ideal.Quotient.mk I₂ (aeval α f) = Ideal.Quotient.mk I₂ z
      rw [hf, Ideal.Quotient.eq]
      have hdiff_eq : c * z - z =
          -(aeval α B_int * aeval α Q_int + (p : 𝓞 K) * aeval α C_int) * z := by
        dsimp only [c]; linear_combination z * hAB_α
      rw [hdiff_eq]
      exact I₂.mul_mem_right _ (I₂.neg_mem (I₂.add_mem
        (I₂.mul_mem_left _ (Ideal.subset_span (by simp)))
        (I₂.mul_mem_right _ (Ideal.subset_span (by simp)))))
    have hψ_ker : RingHom.ker ψ = Ideal.span {C (p : ℤ), Q_int} := by
      apply le_antisymm
      · intro f hf
        rw [RingHom.mem_ker] at hf
        have hfa : aeval α f ∈ I₂ := Ideal.Quotient.eq_zero_iff_mem.mp hf
        let c : 𝓞 K := aeval α A_int * aeval α (trinom n a).derivative
        have hc_cond : c ∈ conductor ℤ α := (conductor ℤ α).mul_mem_left _ hP'_cond
        have hmem_I2 : ∀ w ∈ I₂, ∃ u v : ℤ[X], c * w = (p : 𝓞 K) * aeval α u + aeval α Q_int * aeval α v := by
          intro w hw
          rw [show I₂ = Ideal.span {(p : 𝓞 K), aeval α Q_int} from rfl, Ideal.mem_span_pair] at hw
          obtain ⟨x, y, hxy⟩ := hw
          have hx_ad : c * x ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) := hc_cond x
          have hy_ad : c * y ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) := hc_cond y
          rw [Algebra.adjoin_singleton_eq_range_aeval] at hx_ad hy_ad
          obtain ⟨u, hu⟩ := hx_ad
          obtain ⟨v, hv⟩ := hy_ad
          change aeval α u = c * x at hu
          change aeval α v = c * y at hv
          refine ⟨u, v, ?_⟩
          rw [← hxy, hu, hv]
          ring
        obtain ⟨u, v, huv⟩ := hmem_I2 (aeval α f) hfa
        let g : ℤ[X] := A_int * (trinom n a).derivative * f - (C (p : ℤ) * u + Q_int * v)
        have hg_zero : aeval α g = 0 := by
          simp only [g, map_sub, map_add, map_mul, aeval_C]
          simp only [eq_intCast, Int.cast_natCast]
          dsimp only [c] at huv
          linear_combination huv
        have hP_dvd_g : trinom n a ∣ g := by
          rw [← hmin_α]
          exact minpoly.isIntegrallyClosed_dvd (IsIntegralClosure.isIntegral ℤ K α) hg_zero
        have hP_mem : trinom n a ∈ Ideal.span {C (p : ℤ), Q_int} := by
          have : trinom n a = (X - C r_int) ^ 2 * Q_int + C (p : ℤ) * R_int := by
            linear_combination hR_int
          rw [this]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        have hg_mem : g ∈ Ideal.span {C (p : ℤ), Q_int} := by
          obtain ⟨t, ht⟩ := hP_dvd_g
          rw [ht]
          exact Ideal.mul_mem_right _ _ hP_mem
        have hf_eq : f = g + (C (p : ℤ) * u + Q_int * v) +
            (B_int * Q_int + C (p : ℤ) * C_int) * f := by
          dsimp only [g]
          linear_combination f * hC_int
        rw [hf_eq]
        refine Ideal.add_mem _ (Ideal.add_mem _ hg_mem ?_) ?_
        · exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        · exact Ideal.mul_mem_right _ _ (Ideal.add_mem _
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      · rw [Ideal.span_le]
        rintro f (hf | hf)
        · rw [hf, SetLike.mem_coe, RingHom.mem_ker]
          change Ideal.Quotient.mk I₂ (aeval α (C (p : ℤ))) = 0
          rw [aeval_C, eq_intCast, Int.cast_natCast, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (by simp)
        · rw [hf, SetLike.mem_coe, RingHom.mem_ker]
          change Ideal.Quotient.mk I₂ (aeval α Q_int) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span (by simp)
    let e₁ : ℤ[X] ⧸ Ideal.span {C (p : ℤ), Q_int} ≃+* 𝓞 K ⧸ I₂ :=
      (Ideal.quotEquivOfEq hψ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
    let χ : ℤ[X] →+* (ZMod p)[X] ⧸ Ideal.span {Q} :=
      (Ideal.Quotient.mk (Ideal.span {Q})).comp (Polynomial.mapRingHom modp)
    have hχ_surj : Function.Surjective χ := fun y => by
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨g_int, hg⟩ := lift_poly_zmod p g
      exact ⟨g_int, by change Ideal.Quotient.mk _ (g_int.map modp) = _; rw [hg]⟩
    have hχ_ker : RingHom.ker χ = Ideal.span {C (p : ℤ), Q_int} := by
      apply le_antisymm
      · intro f hf
        rw [RingHom.mem_ker] at hf
        have hQdvd : Q ∣ f.map modp := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hf)
        obtain ⟨s, hs⟩ := hQdvd
        obtain ⟨s_int, hs_cast⟩ := lift_poly_zmod p s
        have hmod0 : (f - Q_int * s_int).map modp = 0 := by
          rw [Polynomial.map_sub, Polynomial.map_mul, hQ_cast, hs_cast, hs, sub_self]
        obtain ⟨t_int, ht⟩ := int_poly_mod_p_eq_zero hmod0
        have hf_eq : f = C (p : ℤ) * t_int + Q_int * s_int := by linear_combination ht
        rw [hf_eq]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      · rw [Ideal.span_le]
        rintro f (hf | hf)
        · rw [hf, SetLike.mem_coe, RingHom.mem_ker]
          change Ideal.Quotient.mk _ ((C (p : ℤ)).map modp) = 0
          simp [modp]
        · rw [hf, SetLike.mem_coe, RingHom.mem_ker]
          change Ideal.Quotient.mk _ (Q_int.map modp) = 0
          rw [hQ_cast, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.subset_span rfl
    let e₂ : ℤ[X] ⧸ Ideal.span {C (p : ℤ), Q_int} ≃+* (ZMod p)[X] ⧸ Ideal.span {Q} :=
      (Ideal.quotEquivOfEq hχ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hχ_surj)
    have hcard_eq : I₂.absNorm = Nat.card ((ZMod p)[X] ⧸ Ideal.span {Q}) := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact Nat.card_congr (e₁.symm.trans e₂).toEquiv
    have hcard_Q : Nat.card ((ZMod p)[X] ⧸ Ideal.span {Q}) = p ^ (n - 2) := by
      let bQ := (AdjoinRoot.powerBasis' hQ_mon).basis
      have hcard_AR : Nat.card (AdjoinRoot Q) = p ^ Q.natDegree := by
        rw [Nat.card_congr bQ.equivFun.toEquiv, Nat.card_pi]
        simp [ZMod.card]
      exact hcard_AR.trans (by rw [hQ_deg])
    exact hcard_eq.trans hcard_Q
  have hI1_norm : I₁.absNorm = p ^ 2 := by
    have hmul := congrArg Ideal.absNorm hI1I2_eq
    rw [map_mul, hI2_norm, Ideal.absNorm_span_natCast] at hmul
    have hrankO : Module.finrank ℤ (𝓞 K) = n := by
      rw [NumberField.RingOfIntegers.rank K, PowerBasis.finrank pb, ← pb.natDegree_minpoly, hmin,
        (trinom_monic hn a).natDegree_map, trinom_natDegree hn a]
    rw [hrankO] at hmul
    conv_rhs at hmul => rw [show n = 2 + (n - 2) by omega, pow_add]
    exact mul_right_cancel₀ (pow_ne_zero _ hp.ne_zero) hmul
  have hI1_ndvd : ¬ I₁ ∣ differentIdeal ℤ (𝓞 K) := by
    let pz : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hpz_max : pz.IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (hp_int.irreducible)
    let : Field (ℤ ⧸ pz) := Ideal.Quotient.field pz
    have hmap_p : pz.map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p : 𝓞 K)} := by
      simp [pz, Ideal.map_span]
    have hP_eq : I₁ * I₂ = pz.map (algebraMap ℤ (𝓞 K)) := hI1I2_eq.trans hmap_p.symm
    let : Algebra (ℤ ⧸ pz) (𝓞 K ⧸ I₁) := Ideal.Quotient.algebraQuotientOfLEComap (by
      rw [← Ideal.map_le_iff_le_comap, ← hP_eq]; exact Ideal.mul_le_left)
    let : Algebra (ℤ ⧸ pz) (𝓞 K ⧸ I₂) := Ideal.Quotient.algebraQuotientOfLEComap (by
      rw [← Ideal.map_le_iff_le_comap, ← hP_eq]; exact Ideal.mul_le_right)
    have : IsScalarTower ℤ (ℤ ⧸ pz) (𝓞 K ⧸ I₁) := .of_algebraMap_eq' rfl
    have : IsScalarTower ℤ (ℤ ⧸ pz) (𝓞 K ⧸ I₂) := .of_algebraMap_eq' rfl
    have : Module.Finite (ℤ ⧸ pz) (𝓞 K ⧸ I₁) := Module.Finite.of_restrictScalars_finite ℤ _ _
    have : Module.Finite (ℤ ⧸ pz) (𝓞 K ⧸ I₂) := Module.Finite.of_restrictScalars_finite ℤ _ _
    let e : (𝓞 K ⧸ pz.map (algebraMap ℤ (𝓞 K))) ≃ₐ[ℤ ⧸ pz] ((𝓞 K ⧸ I₁) × (𝓞 K ⧸ I₂)) :=
      { __ := (Ideal.quotEquivOfEq hP_eq.symm).trans (Ideal.quotientMulEquivQuotientProd I₁ I₂ hcop_I1I2)
        commutes' := Quotient.ind fun _ => rfl }
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e.symm (1, 0))
    refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ I₁ I₂ hP_eq y ?_ ?_
    · have h2 := congrArg Prod.snd (congrArg e hy)
      simp only [AlgEquiv.apply_symm_apply] at h2
      simpa [e, Ideal.Quotient.eq_zero_iff_mem] using h2
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain,
        hy, Algebra.trace_eq_of_algEquiv, Algebra.trace_prod_apply, map_zero, add_zero,
        Algebra.trace_apply, map_one, LinearMap.trace_one]
      have hcard_Zp : Nat.card (ℤ ⧸ pz) = p := by
        have eZ : (ℤ ⧸ pz) ≃+* ZMod p :=
          (Ideal.quotEquivOfEq rfl).trans (Int.quotientSpanNatEquivZMod p)
        rw [Nat.card_congr eZ.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
      have hcard_I1 : Nat.card (𝓞 K ⧸ I₁) = p ^ 2 := by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
        exact hI1_norm
      have : Finite (ℤ ⧸ pz) := Nat.finite_of_card_ne_zero (by rw [hcard_Zp]; exact hp.ne_zero)
      have : Finite (𝓞 K ⧸ I₁) :=
        Nat.finite_of_card_ne_zero (by rw [hcard_I1]; exact pow_ne_zero 2 hp.ne_zero)
      let : Fintype (ℤ ⧸ pz) := Fintype.ofFinite _
      let : Fintype (𝓞 K ⧸ I₁) := Fintype.ofFinite _
      have hfin : Module.finrank (ℤ ⧸ pz) (𝓞 K ⧸ I₁) = 2 := by
        have h1 : Nat.card (𝓞 K ⧸ I₁) =
            Nat.card (ℤ ⧸ pz) ^ Module.finrank (ℤ ⧸ pz) (𝓞 K ⧸ I₁) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Module.card_eq_pow_finrank (K := ℤ ⧸ pz) (V := 𝓞 K ⧸ I₁)
        rw [hcard_I1, hcard_Zp] at h1
        exact (Nat.pow_right_injective hp.two_le) h1.symm
      rw [hfin]
      intro h2z
      have eZ : (ℤ ⧸ pz) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
      have h2m := congrArg eZ h2z
      simp only [Nat.cast_ofNat, map_ofNat, map_zero] at h2m
      exact h2_ne h2m
  exact ⟨I₁, I₂, hcop_I1I2, hI1I2_eq, hcop_diff_I2, hI1_norm, hI1_ndvd⟩

lemma squarefree_discr_trinom {n : ℕ} (hn : 2 ≤ n) {a : ℤ} (ha : (n + 1 : ℤ) < a)
    (hmod : (n : ℤ) ∣ a - 1)
    {K : Type} [Field K] [NumberField K] (pb : PowerBasis ℚ K)
    (hmin : minpoly ℚ pb.gen = (trinom n a).map (algebraMap ℤ ℚ)) :
    Squarefree (NumberField.discr K).natAbs := by
  classical
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp_dvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := exists_sq_mul_discr_eq hn ha pb hmin
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_discVal : (p : ℤ) ∣ discVal n a := by
    have h1 : (p : ℤ) ∣ NumberField.discr K :=
      Int.natCast_dvd.mpr ((dvd_mul_right p p).trans hpp_dvd)
    have h2 : (p : ℤ) ∣ (-1 : ℤ) ^ (n * (n - 1) / 2) * discVal n a :=
      hm ▸ dvd_mul_of_dvd_right h1 _
    exact (hp_int.dvd_or_dvd h2).resolve_left fun h =>
      hp_int.not_isUnit (isUnit_of_dvd_unit h (isUnit_one.neg.pow _))
  obtain ⟨hp_ne_two, r, Q, hQ_mon, hQ_deg, hPp_fac, hcop_Xr_Q, hcop_Ppd_Q⟩ :=
    trinom_mod_p_factor hn hmod hp hp_discVal
  obtain ⟨I₁, I₂, hcop_I1I2, hI1I2_eq, hcop_diff_I2, hI1_norm, hI1_ndvd⟩ :=
    trinom_ideals_of_mod_p hn hp r Q hQ_mon hQ_deg hPp_fac hcop_Xr_Q hcop_Ppd_Q hp_ne_two pb hmin
  let D := differentIdeal ℤ (𝓞 K)
  have hD_ne : D ≠ ⊥ := differentIdeal_ne_bot
  have hD_norm : D.absNorm = (NumberField.discr K).natAbs :=
    NumberField.absNorm_differentIdeal K (𝓞 K)
  have hI1_ne : I₁ ≠ ⊥ := fun h => by
    rw [h, Ideal.absNorm_bot] at hI1_norm
    exact pow_ne_zero 2 hp.ne_zero hI1_norm.symm
  have hprime_dvd_mprod : ∀ s : Multiset ℕ, p ∣ s.prod → ∃ x ∈ s, p ∣ x := fun s => by
    induction s using Multiset.induction with
    | empty =>
      intro h; rw [Multiset.prod_zero] at h
      exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
    | cons x t ih =>
      intro h; rw [Multiset.prod_cons] at h
      rcases hp.dvd_mul.mp h with hx | ht
      · exact ⟨x, Multiset.mem_cons_self _ _, hx⟩
      · obtain ⟨y, hy, hpy⟩ := ih ht
        exact ⟨y, Multiset.mem_cons_of_mem hy, hpy⟩
  have hprime_I1 : ∀ P : Ideal (𝓞 K), P ∈ UniqueFactorizationMonoid.normalizedFactors I₁ →
      P.IsMaximal ∧ (P.absNorm = p ∨ P.absNorm = p ^ 2) := by
    intro P hP
    have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hPne : P ≠ ⊥ := hPp.ne_zero
    have hPpr : P.IsPrime := (Ideal.prime_iff_isPrime hPne).mp hPp
    have hPm : P.IsMaximal := hPpr.isMaximal hPne
    have hPdvdI1 : P ∣ I₁ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
    have hPnorm_dvd : P.absNorm ∣ p ^ 2 := by
      rw [← hI1_norm]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvdI1)
    have hPnorm_ne1 : P.absNorm ≠ 1 := fun h => hPm.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    obtain ⟨k, hk2, hk⟩ := (Nat.dvd_prime_pow hp).mp hPnorm_dvd
    have hk0 : k ≠ 0 := fun h0 => hPnorm_ne1 (by rw [hk, h0, pow_zero])
    refine ⟨hPm, ?_⟩
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · left; simpa using hk
    · right; exact hk
  have hD_fac_dvd_I1 : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors D,
      p ∣ P.absNorm → P ∣ I₁ := by
    intro P hP hpP
    have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hPne : P ≠ ⊥ := hPp.ne_zero
    have hPpr : P.IsPrime := (Ideal.prime_iff_isPrime hPne).mp hPp
    have hPm : P.IsMaximal := hPpr.isMaximal hPne
    have hP_mem : (p : 𝓞 K) ∈ P := by
      obtain ⟨q, hq⟩ := IsPrincipalIdealRing.principal (P.under ℤ)
      change P.under ℤ = Ideal.span {q} at hq
      have hq0 : q ≠ 0 := fun h0 => hPne (Ideal.eq_bot_of_comap_eq_bot (hq.trans (by simp [h0])))
      have hqp : Prime q := by
        have : (P.under ℤ).IsPrime := inferInstance
        rwa [hq, Ideal.span_singleton_prime hq0] at this
      have : P.LiesOver (Ideal.span {q}) := ⟨hq.symm⟩
      have habs : P.absNorm = q.natAbs ^ (Ideal.span {q}).inertiaDeg' P :=
        Ideal.absNorm_eq_pow_inertiaDeg (R := 𝓞 K) (p := q) P hqp
      rw [habs] at hpP
      have hpeq : p = q.natAbs :=
        (Nat.prime_dvd_prime_iff_eq hp (Int.prime_iff_natAbs_prime.mp hqp)).mp
          (hp.dvd_of_dvd_pow hpP)
      have hqmem : (q : 𝓞 K) ∈ P := by
        have : q ∈ P.under ℤ := hq ▸ Ideal.subset_span rfl
        simpa [Ideal.under] using this
      rw [hpeq]
      rcases Int.natAbs_eq q with h | h
      · have hcast : (q.natAbs : 𝓞 K) = (q : 𝓞 K) := by
          rw [← Int.cast_natCast, ← h]
        rwa [hcast]
      · have hcast : (q.natAbs : 𝓞 K) = -(q : 𝓞 K) := by
          rw [← Int.cast_natCast, show (q.natAbs : ℤ) = -q by omega, Int.cast_neg]
        rw [hcast]
        exact P.neg_mem hqmem
    have hP_dvd_p : P ∣ Ideal.span {(p : 𝓞 K)} := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (by simpa))
    rw [← hI1I2_eq] at hP_dvd_p
    rcases hPp.dvd_or_dvd hP_dvd_p with h1 | h2
    · exact h1
    · exfalso
      have hPD : P ∣ D := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP
      have h1 : P ∣ (1 : Ideal (𝓞 K)) := by
        rw [Ideal.one_eq_top, ← Ideal.isCoprime_iff_sup_eq.mp hcop_diff_I2]
        exact Ideal.dvd_iff_le.mpr (sup_le (Ideal.dvd_iff_le.mp hPD) (Ideal.dvd_iff_le.mp h2))
      exact hPp.not_isUnit (isUnit_of_dvd_one h1)
  let F := UniqueFactorizationMonoid.normalizedFactors I₁
  have hF_prod : F.prod = I₁ :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI1_ne)
  have hF_norm : (F.map Ideal.absNorm).prod = p ^ 2 := by
    rw [← map_multiset_prod, hF_prod, hI1_norm]
  have hF_card_pos : 0 < F.card := by
    by_contra h0
    have hFe : F = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hFe, Multiset.map_zero, Multiset.prod_zero] at hF_norm
    have hge : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
    omega
  have hF_card_le : F.card ≤ 2 := by
    have hpow_le : ∀ s : Multiset ℕ, (∀ x ∈ s, p ≤ x) → p ^ s.card ≤ s.prod := fun s => by
      induction s using Multiset.induction with
      | empty => intro _; simp
      | cons x t ih =>
        intro h
        rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
        exact Nat.mul_le_mul (h x (Multiset.mem_cons_self _ _))
          (ih fun y hy => h y (Multiset.mem_cons_of_mem hy))
    have hge : p ^ F.card ≤ (F.map Ideal.absNorm).prod := by
      rw [← Multiset.card_map Ideal.absNorm F]
      refine hpow_le _ fun x hx => ?_
      obtain ⟨P, hPF, rfl⟩ := Multiset.mem_map.mp hx
      rcases (hprime_I1 P hPF).2 with h | h
      · omega
      · rw [h]; exact Nat.le_self_pow (by decide : 2 ≠ 0) p
    rw [hF_norm] at hge
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hge
  have hnot_dvd_of_simple : ∀ P Q' : Ideal (𝓞 K), P.IsMaximal → IsCoprime P Q' →
      P * Q' = I₁ → ¬ P ∣ D := by
    intro P Q' hPm hcopPQ' hPQ'
    let pz : Ideal ℤ := Ideal.span {(p : ℤ)}
    have : pz.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp_int.irreducible
    have : Finite (ℤ ⧸ pz) := Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.span_singleton_eq_bot.not.mpr hp_int.ne_zero)
    have hcop_PI2 : IsCoprime P I₂ := by
      obtain ⟨x, y, hxy⟩ := hcop_I1I2
      exact ⟨x * Q', y, by rw [mul_assoc, mul_comm Q' P, hPQ', hxy]⟩
    have hcop_full : IsCoprime P (Q' * I₂) := hcopPQ'.mul_right hcop_PI2
    have hmul_full : P * (Q' * I₂) = pz.map (algebraMap ℤ (𝓞 K)) := by
      rw [← mul_assoc, hPQ', hI1I2_eq]
      simp [pz, Ideal.map_span]
    exact not_dvd_differentIdeal_of_isCoprime ℤ P (Q' * I₂) hcop_full hmul_full
  have hD_prod : (UniqueFactorizationMonoid.normalizedFactors D).prod = D :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hD_ne)
  have hD_norm_fac : ((UniqueFactorizationMonoid.normalizedFactors D).map Ideal.absNorm).prod =
      (NumberField.discr K).natAbs := by
    rw [← map_multiset_prod, hD_prod, hD_norm]
  rcases (by omega : F.card = 1 ∨ F.card = 2) with hF1 | hF2
  · obtain ⟨P, hPF⟩ := Multiset.card_eq_one.mp hF1
    have hPmem : P ∈ F := hPF ▸ Multiset.mem_singleton_self P
    have hPI1 : P = I₁ := by rw [← hF_prod, hPF, Multiset.prod_singleton]
    have hPndvd : ¬ P ∣ D := hnot_dvd_of_simple P 1 (hprime_I1 P hPmem).1 isCoprime_one_right
      (by rw [mul_one, hPI1])
    have hp_ndvd_D : ¬ p ∣ (NumberField.discr K).natAbs := by
      rw [← hD_norm_fac]
      intro hd
      obtain ⟨N, hN, hpN⟩ := hprime_dvd_mprod _ hd
      obtain ⟨Q', hQ'D, rfl⟩ := Multiset.mem_map.mp hN
      have hQ'I1 := hD_fac_dvd_I1 Q' hQ'D hpN
      rw [← hPI1] at hQ'I1
      have hQ'p : Prime Q' := UniqueFactorizationMonoid.prime_of_normalized_factor Q' hQ'D
      have hPp : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
      have hEq : Q' = P := associated_iff_eq.mp ((hQ'p.dvd_prime_iff_associated hPp).mp hQ'I1)
      exact hPndvd (hEq ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ'D)
    exact hp_ndvd_D ((dvd_mul_right p p).trans hpp_dvd)
  · obtain ⟨P₁, P₂, hPF⟩ := Multiset.card_eq_two.mp hF2
    have hP₁mem : P₁ ∈ F := hPF ▸ by simp
    have hP₂mem : P₂ ∈ F := hPF ▸ by simp
    have hP₁P₂ : P₁ * P₂ = I₁ := by rw [← hF_prod, hPF]; simp
    have hP₁p : Prime P₁ := UniqueFactorizationMonoid.prime_of_normalized_factor P₁ hP₁mem
    have hP₂p : Prime P₂ := UniqueFactorizationMonoid.prime_of_normalized_factor P₂ hP₂mem
    by_cases h12 : P₁ = P₂
    · subst h12
      have hP₁sq : P₁ ^ 2 = I₁ := by rw [pow_two, hP₁P₂]
      have hP₁norm : P₁.absNorm = p := by
        have := congrArg Ideal.absNorm hP₁sq
        rw [map_pow, hI1_norm] at this
        exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) this
      have hcnt_le : (UniqueFactorizationMonoid.normalizedFactors D).count P₁ ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ (UniqueFactorizationMonoid.normalizedFactors D).count P₁ := by omega
        have hdvd : P₁ ^ 2 ∣ D := by
          rw [← hD_prod, ← Multiset.prod_replicate 2 P₁]
          refine Multiset.prod_dvd_prod_of_le (Multiset.le_iff_count.mpr fun Q' => ?_)
          rw [Multiset.count_replicate]
          split_ifs with hQ'
          · subst hQ'; exact h2
          · exact Nat.zero_le _
        exact hI1_ndvd (hP₁sq ▸ hdvd)
      let G₁ := (UniqueFactorizationMonoid.normalizedFactors D).filter (· = P₁)
      let G₂ := (UniqueFactorizationMonoid.normalizedFactors D).filter (· ≠ P₁)
      have hD_split : UniqueFactorizationMonoid.normalizedFactors D = G₁ + G₂ :=
        (Multiset.filter_add_not _ _).symm
      have hG₁_dvd : (G₁.map Ideal.absNorm).prod ∣ p := by
        have hG₁_eq : G₁ = Multiset.replicate ((UniqueFactorizationMonoid.normalizedFactors D).count P₁) P₁ :=
          Multiset.filter_eq' _ _
        rw [hG₁_eq, Multiset.map_replicate, Multiset.prod_replicate, hP₁norm]
        exact pow_dvd_pow p hcnt_le |>.trans (by simp)
      have hG₂_cop : ¬ p ∣ (G₂.map Ideal.absNorm).prod := by
        intro hd
        obtain ⟨N, hN, hpN⟩ := hprime_dvd_mprod _ hd
        obtain ⟨Q', hQ'G₂, rfl⟩ := Multiset.mem_map.mp hN
        have hQ'D := (Multiset.mem_filter.mp hQ'G₂).1
        have hQ'ne := (Multiset.mem_filter.mp hQ'G₂).2
        have hQ'I1 := hD_fac_dvd_I1 Q' hQ'D hpN
        rw [← hP₁sq] at hQ'I1
        have hQ'p : Prime Q' := UniqueFactorizationMonoid.prime_of_normalized_factor Q' hQ'D
        have hQ'P1 : Q' ∣ P₁ := hQ'p.dvd_of_dvd_pow hQ'I1
        exact hQ'ne (associated_iff_eq.mp ((hQ'p.dvd_prime_iff_associated hP₁p).mp hQ'P1))
      rw [← hD_norm_fac, hD_split, Multiset.map_add, Multiset.prod_add] at hpp_dvd
      have hp_dvd_G₁_mul : p * p ∣ p * (G₂.map Ideal.absNorm).prod :=
        hpp_dvd.trans (mul_dvd_mul_right hG₁_dvd _)
      have hp_dvd_G₂ : p ∣ (G₂.map Ideal.absNorm).prod :=
        (mul_dvd_mul_iff_left hp.ne_zero).mp hp_dvd_G₁_mul
      exact hG₂_cop hp_dvd_G₂
    · have hcop12 : IsCoprime P₁ P₂ :=
        Ideal.isCoprime_iff_sup_eq.mpr ((hprime_I1 P₁ hP₁mem).1.coprime_of_ne (hprime_I1 P₂ hP₂mem).1 h12)
      have hP₁ndvd : ¬ P₁ ∣ D := hnot_dvd_of_simple P₁ P₂ (hprime_I1 P₁ hP₁mem).1 hcop12 hP₁P₂
      have hP₂ndvd : ¬ P₂ ∣ D := hnot_dvd_of_simple P₂ P₁ (hprime_I1 P₂ hP₂mem).1 hcop12.symm
        (mul_comm P₂ P₁ ▸ hP₁P₂)
      have hp_ndvd_D : ¬ p ∣ (NumberField.discr K).natAbs := by
        rw [← hD_norm_fac]
        intro hd
        obtain ⟨N, hN, hpN⟩ := hprime_dvd_mprod _ hd
        obtain ⟨Q', hQ'D, rfl⟩ := Multiset.mem_map.mp hN
        have hQ'I1 := hD_fac_dvd_I1 Q' hQ'D hpN
        rw [← hP₁P₂] at hQ'I1
        have hQ'p : Prime Q' := UniqueFactorizationMonoid.prime_of_normalized_factor Q' hQ'D
        rcases hQ'p.dvd_or_dvd hQ'I1 with h1 | h2
        · have hEq : Q' = P₁ := associated_iff_eq.mp ((hQ'p.dvd_prime_iff_associated hP₁p).mp h1)
          exact hP₁ndvd (hEq ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ'D)
        · have hEq : Q' = P₂ := associated_iff_eq.mp ((hQ'p.dvd_prime_iff_associated hP₂p).mp h2)
          exact hP₂ndvd (hEq ▸ UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ'D)
      exact hp_ndvd_D ((dvd_mul_right p p).trans hpp_dvd)

lemma part2 (n B : ℕ) (hn : 2 ≤ n) :
    ∃ (K : Type) (hK : Field K),
      letI := hK
      ∃ hN : NumberField K,
        letI := hN
        Module.finrank ℚ K = n ∧ Squarefree (NumberField.discr K).natAbs ∧
          B < (NumberField.discr K).natAbs := by
  obtain ⟨a, ha, hmod, q, hqp, hqB, hq_dvd, hq2_ndvd⟩ := exists_good_a n B hn
  let Pℚ : ℚ[X] := (trinom n a).map (algebraMap ℤ ℚ)
  have hirr : Irreducible Pℚ := trinom_irreducible_rat hn ha
  have hmon : Pℚ.Monic := (trinom_monic hn a).map (algebraMap ℤ ℚ)
  have hdeg : Pℚ.natDegree = n := by
    rw [(trinom_monic hn a).natDegree_map, trinom_natDegree hn a]
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (Pℚ.map (algebraMap ℚ ℂ)) (by
    rw [hmon.degree_map, degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast (by omega : n ≠ 0))
  have hα_aeval : aeval α Pℚ = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hα_root
  have hα_int : IsIntegral ℚ α := ⟨Pℚ, hmon, hα_aeval⟩
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {α}
  let K : Type := E
  let hK : Field K := inferInstance
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis hα_int
  let hN : NumberField K := { to_finiteDimensional := pb.finite }
  have hmin : minpoly ℚ pb.gen = Pℚ := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ hmon).symm
    apply Subtype.ext
    change algebraMap E ℂ (aeval pb.gen Pℚ) = 0
    rw [← aeval_algebraMap_apply]
    have hgen : algebraMap E ℂ pb.gen = α := by
      rw [IntermediateField.adjoin.powerBasis_gen hα_int]; rfl
    rw [hgen]
    exact hα_aeval
  refine ⟨K, hK, hN, ?_, squarefree_discr_trinom hn ha hmod pb hmin, ?_⟩
  · rw [PowerBasis.finrank pb, ← pb.natDegree_minpoly, hmin, hdeg]
  · obtain ⟨m, hm⟩ := exists_sq_mul_discr_eq hn ha pb hmin
    have hq_int : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hqp)
    have hq_not_m : ¬ (q : ℤ) ∣ m := fun hqm => by
      have h1 : (q : ℤ) ^ 2 ∣ m ^ 2 * NumberField.discr K :=
        dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hqm 2) _
      rw [hm] at h1
      have h2 : (q : ℤ) ^ 2 ∣ discVal n a := by
        obtain ⟨t, ht⟩ := h1
        refine ⟨(-1 : ℤ) ^ (n * (n - 1) / 2) * t, ?_⟩
        have hsign : (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (n * (n - 1) / 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc discVal n a = (-1 : ℤ) ^ (n * (n - 1) / 2) * ((-1 : ℤ) ^ (n * (n - 1) / 2) * discVal n a) := by
              rw [← mul_assoc, hsign, one_mul]
          _ = (-1 : ℤ) ^ (n * (n - 1) / 2) * ((q : ℤ) ^ 2 * t) := by rw [ht]
          _ = (q : ℤ) ^ 2 * ((-1 : ℤ) ^ (n * (n - 1) / 2) * t) := by ring
      exact hq2_ndvd h2
    have hq_dvd_prod : (q : ℤ) ∣ m ^ 2 * NumberField.discr K := by
      rw [hm]; exact dvd_mul_of_dvd_right hq_dvd _
    have hq_dvd_discr : (q : ℤ) ∣ NumberField.discr K :=
      (hq_int.dvd_or_dvd hq_dvd_prod).resolve_left fun h => hq_not_m (hq_int.dvd_of_dvd_pow h)
    have hq_nat_dvd : q ∣ (NumberField.discr K).natAbs := Int.natCast_dvd.mp hq_dvd_discr
    have hdiscr_pos : 0 < (NumberField.discr K).natAbs :=
      Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
    exact lt_of_lt_of_le hqB (Nat.le_of_dvd hdiscr_pos hq_nat_dvd)

end Part2

end
end MO308193

theorem OMA.solution : type_of% @OMA.S_mo_308193.main :=
  ⟨fun K _ _ hsq => MO308193.part1 K hsq, fun n B hn => MO308193.part2 n B hn⟩
