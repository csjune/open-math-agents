import OMAStatements.S_mo_418300

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_418300.main := fun R _ I _ _ _ _ _ f g hf he hg => by
  let e := I.subtype.comp (TensorProduct.lid R I).toLinearMap
  have h : e.comp (f.rTensor I) = f.comp e :=
    TensorProduct.ext' fun a b => by simpa [e, smul_eq_mul, mul_comm] using (f.map_smul b.1 a).symm
  have hi : Function.Injective (e ∘ f.rTensor I) := by
    rw [← LinearMap.coe_comp, h]
    exact hf.comp (Subtype.val_injective.comp (TensorProduct.lid R I).injective)
  exact ⟨Function.Injective.of_comp hi, rTensor_exact I he hg, LinearMap.rTensor_surjective I hg⟩
