import OMAStatements.S_mo_469005

namespace Mo469005Proof

open OMA.S_mo_469005
open scoped TensorProduct

private lemma isIntegral_tensor_integers (p : ℕ) [Fact p.Prime]
    (K L : Type) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra ℚ_[p] L]
    [Algebra ℤ_[p] K] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] L] :
    Algebra.IsIntegral ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) := by
  constructor
  intro t
  refine TensorProduct.induction_on t isIntegral_zero ?_ (fun _ _ hx hy => hx.add hy)
  intro x y
  have hOK : Algebra.IsIntegral ℤ_[p] (integralClosure ℤ_[p] K) :=
    (Subalgebra.isIntegral_iff (S := integralClosure ℤ_[p] K)).mpr (fun _ ha => ha)
  have hOL : Algebra.IsIntegral ℤ_[p] (integralClosure ℤ_[p] L) :=
    (Subalgebra.isIntegral_iff (S := integralClosure ℤ_[p] L)).mpr (fun _ ha => ha)
  have hx : IsIntegral ℤ_[p] x := hOK.isIntegral x
  have hy : IsIntegral ℤ_[p] y := hOL.isIntegral y
  have h1 : IsIntegral ℤ_[p] (x ⊗ₜ[ℤ_[p]] (1 : integralClosure ℤ_[p] L)) :=
    hx.map (Algebra.TensorProduct.includeLeft :
      integralClosure ℤ_[p] K →ₐ[ℤ_[p]]
        integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
  have h2 : IsIntegral ℤ_[p] ((1 : integralClosure ℤ_[p] K) ⊗ₜ[ℤ_[p]] y) :=
    hy.map (Algebra.TensorProduct.includeRight :
      integralClosure ℤ_[p] L →ₐ[ℤ_[p]]
        integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
  have hmul : x ⊗ₜ[ℤ_[p]] y =
      (x ⊗ₜ[ℤ_[p]] (1 : integralClosure ℤ_[p] L)) *
        ((1 : integralClosure ℤ_[p] K) ⊗ₜ[ℤ_[p]] y) := by
    simp
  rw [hmul]
  exact h1.mul h2

private lemma isIntegral_pi_iff (R : Type*) [CommRing R]
    (ι : Type*) [Finite ι] (E : ι → Type*) [∀ i, CommRing (E i)]
    [∀ i, Algebra R (E i)] (f : ∀ i, E i) :
    IsIntegral R f ↔ ∀ i, IsIntegral R (f i) := by
  constructor
  · intro hf i
    exact hf.map (Pi.evalAlgHom R E i)
  · intro hf
    let _ : Fintype ι := Fintype.ofFinite ι
    choose P hPmonic hPeval using hf
    refine ⟨∏ i : ι, P i, Polynomial.monic_prod_of_monic Finset.univ P (fun i _ => hPmonic i), ?_⟩
    rw [← Polynomial.aeval_def]
    funext j
    have hev : (Polynomial.aeval f (∏ i : ι, P i)) j =
        Polynomial.aeval (f j) (∏ i : ι, P i) := by
      simpa using (Polynomial.aeval_algHom_apply (Pi.evalAlgHom R E j) f (∏ i : ι, P i)).symm
    rw [hev, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [Polynomial.aeval_def]; exact hPeval j)

private lemma main_proof : type_of% @OMA.S_mo_469005.main := by
  intro p _ K L _ _ _ _ _ _ _ _ _ _ ι _ E _ _ _ _ _ e
  let _ : Algebra (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) (K ⊗[ℚ_[p]] L) :=
    (integerTensorMap p K L).toRingHom.toAlgebra
  have _ : Algebra.IsIntegral ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) :=
    isIntegral_tensor_integers p K L
  have _ : IsScalarTower ℤ_[p] (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L)
      (K ⊗[ℚ_[p]] L) :=
    IsScalarTower.of_algebraMap_eq (fun r => ((integerTensorMap p K L).commutes r).symm)
  intro z
  have h1 : IsIntegral (integralClosure ℤ_[p] K ⊗[ℤ_[p]] integralClosure ℤ_[p] L) z ↔
      IsIntegral ℤ_[p] z :=
    ⟨fun hz => isIntegral_trans z hz, fun hz => hz.tower_top⟩
  have h2 : IsIntegral ℤ_[p] z ↔ IsIntegral ℤ_[p] (e z) := by
    let eZ : K ⊗[ℚ_[p]] L ≃ₐ[ℤ_[p]] (∀ i, E i) := e.restrictScalars ℤ_[p]
    constructor
    · intro hz
      exact hz.map eZ.toAlgHom
    · intro hz
      have hback := hz.map eZ.symm.toAlgHom
      simpa [eZ] using hback
  rw [h1, h2, isIntegral_pi_iff]

end Mo469005Proof

theorem OMA.solution : type_of% @OMA.S_mo_469005.main :=
  Mo469005Proof.main_proof
