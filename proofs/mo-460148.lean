import OMAStatements.S_mo_460148

namespace Mo460148Proof

open OMA.S_mo_460148

noncomputable section

private def E (i j : Fin 2) : Mat :=
  Matrix.single i j (1 : ℚ)

private def H : Mat :=
  E 0 0 - E 1 1

private def ad (a : Mat) : Der Mat :=
  ⟨{ toFun := fun x => a * x - x * a
     map_add' := fun x y => by noncomm_ring
     map_smul' := fun r x => by
       simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub] },
   fun x y => by
     change a * (x * y) - x * y * a = (a * x - x * a) * y + x * (a * y - y * a)
     noncomm_ring⟩

private def traceToQ : HH0 Mat →ₗ[ℚ] ℚ :=
  (Commutators Mat).liftQ (Matrix.traceLinearMap (Fin 2) ℚ ℚ) (by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl⟩
    change Matrix.trace (x * y - y * x) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])

private def qToHH0 : ℚ →ₗ[ℚ] HH0 Mat :=
  (Commutators Mat).mkQ.comp ((LinearMap.smulRight LinearMap.id (E 0 0)))

private lemma E_mul (i j k l : Fin 2) :
    E i j * E k l = if j = k then E i l else 0 := by
  ext a b
  rw [Matrix.mul_apply]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single j]
    · by_cases h1 : i = a <;> by_cases h2 : l = b <;> simp [E, Matrix.single, h1, h2]
    · intro x _ hxj
      simp [E, Matrix.single, hxj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · simp only [Matrix.zero_apply]
    rw [Finset.sum_eq_zero]
    intro x _
    by_cases hx : j = x
    · subst hx
      simp [E, Matrix.single, Ne.symm h]
    · simp [E, Matrix.single, hx]

private lemma E_sum_diag : (∑ k : Fin 2, E k 0 * E 0 k) = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, Matrix.single, Matrix.mul_apply]

private lemma mat_decomp_basis (M : Mat) :
    M = ∑ i : Fin 2, ∑ j : Fin 2, M i j • E i j := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, Matrix.single]

private lemma mat_decomp_comm (M : Mat) :
    M = (Matrix.trace M / 2) • (1 : Mat) +
      ((M 0 0 - M 1 1) / 2) • H +
      M 0 1 • E 0 1 + M 1 0 • E 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, E, Matrix.trace, Matrix.diag, Matrix.single] <;> ring

private lemma H_eq_comm : H = E 0 1 * E 1 0 - E 1 0 * E 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, E, Matrix.single, Matrix.mul_apply]

private lemma E01_eq_comm : E 0 1 = E 0 0 * E 0 1 - E 0 1 * E 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, Matrix.single, Matrix.mul_apply]

private lemma E10_eq_comm : E 1 0 = E 1 1 * E 1 0 - E 1 0 * E 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E, Matrix.single, Matrix.mul_apply]

private lemma comm_mem (x y : Mat) : x * y - y * x ∈ Commutators Mat :=
  Submodule.subset_span ⟨x, y, rfl⟩

private lemma mem_commutators_of_trace_zero {M : Mat} (hM : Matrix.trace M = 0) :
    M ∈ Commutators Mat := by
  have hdec := mat_decomp_comm M
  rw [hM, zero_div, zero_smul, zero_add] at hdec
  rw [hdec]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · rw [H_eq_comm]
    exact Submodule.smul_mem _ _ (comm_mem _ _)
  · rw [E01_eq_comm]
    exact Submodule.smul_mem _ _ (comm_mem _ _)
  · rw [E10_eq_comm]
    exact Submodule.smul_mem _ _ (comm_mem _ _)

private lemma hh0_eq_smul_mk_one (M : Mat) :
    (Commutators Mat).mkQ M = (Matrix.trace M / 2) • (Commutators Mat).mkQ (1 : Mat) := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply mem_commutators_of_trace_zero
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat]
  ring

private lemma karoubiD_eq_zero : karoubiD Mat = 0 := by
  ext M
  change karoubiD Mat ((Commutators Mat).mkQ M) = 0
  rw [hh0_eq_smul_mk_one M, map_smul]
  suffices h : karoubiD Mat ((Commutators Mat).mkQ (1 : Mat)) = 0 by
    rw [h, smul_zero]
  change (formCommutators Mat).mkQ (universalD Mat 1) = 0
  have h1 : universalD Mat 1 = 0 := by
    simp [universalD]
  rw [h1, map_zero]

private lemma traceToQ_left_inv : Function.LeftInverse qToHH0 traceToQ := by
  intro q
  obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective (Commutators Mat) q
  change (Commutators Mat).mkQ (Matrix.trace M • E 0 0) = (Commutators Mat).mkQ M
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  apply mem_commutators_of_trace_zero
  have hE : Matrix.trace (E 0 0) = 1 := by
    simp [E, Matrix.trace, Matrix.diag, Matrix.single]
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hE, mul_one, sub_self]

private lemma traceToQ_right_inv : Function.RightInverse qToHH0 traceToQ := by
  intro r
  change Matrix.trace (r • E 0 0) = r
  have hE : Matrix.trace (E 0 0) = 1 := by
    simp [E, Matrix.trace, Matrix.diag, Matrix.single]
  rw [Matrix.trace_smul, smul_eq_mul, hE, mul_one]

private lemma karoubiH0_equiv : Nonempty (KaroubiH0 Mat ≃ₗ[ℚ] ℚ) := by
  have hker : KaroubiH0 Mat = ⊤ := by
    simp [KaroubiH0, karoubiD_eq_zero]
  let hh0Equiv : HH0 Mat ≃ₗ[ℚ] ℚ :=
    LinearEquiv.ofLinearMap traceToQ qToHH0
      (LinearMap.ext traceToQ_right_inv)
      (LinearMap.ext traceToQ_left_inv)
  exact ⟨(LinearEquiv.ofEq _ _ hker).trans (Submodule.topEquiv.trans hh0Equiv)⟩

private lemma der_eq_ad (d : Der Mat) :
    ∃ a : Mat, d = ad a := by
  let a : Mat := ∑ k : Fin 2, d.val (E k 0) * E 0 k
  refine ⟨a, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hunit : ∀ i j : Fin 2, d.val (E i j) = a * E i j - E i j * a := by
    intro i j
    have ha1 : a * E i j = d.val (E i 0) * E 0 j := by
      simp only [a, Finset.sum_mul, Matrix.mul_assoc, E_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have ha2 : E i j * a = d.val (E i 0) * E 0 j - d.val (E i j) := by
      have hterm : ∀ k : Fin 2,
          E i j * (d.val (E k 0) * E 0 k) =
            d.val (E i j * E k 0) * E 0 k - d.val (E i j) * (E k 0 * E 0 k) := by
        intro k
        have hleib := d.property (E i j) (E k 0)
        calc E i j * (d.val (E k 0) * E 0 k)
            = (E i j * d.val (E k 0)) * E 0 k := by rw [Matrix.mul_assoc]
          _ = (d.val (E i j * E k 0) - d.val (E i j) * E k 0) * E 0 k := by
              rw [hleib, add_sub_cancel_left]
          _ = d.val (E i j * E k 0) * E 0 k - d.val (E i j) * (E k 0 * E 0 k) := by
              rw [sub_mul, Matrix.mul_assoc]
      calc E i j * a
          = ∑ k : Fin 2, E i j * (d.val (E k 0) * E 0 k) := by
              simp only [a, Finset.mul_sum]
        _ = ∑ k : Fin 2, (d.val (E i j * E k 0) * E 0 k - d.val (E i j) * (E k 0 * E 0 k)) := by
              refine Finset.sum_congr rfl fun k _ => hterm k
        _ = (∑ k : Fin 2, d.val (E i j * E k 0) * E 0 k) -
              d.val (E i j) * (∑ k : Fin 2, E k 0 * E 0 k) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = d.val (E i 0) * E 0 j - d.val (E i j) * (1 : Mat) := by
              rw [E_sum_diag]
              congr 1
              rw [Finset.sum_eq_single j]
              · simp [E_mul]
              · intro k _ hkj
                have hjk : j ≠ k := hkj.symm
                simp [E_mul, hjk]
              · intro hj
                exact absurd (Finset.mem_univ j) hj
        _ = d.val (E i 0) * E 0 j - d.val (E i j) := by rw [mul_one]
    rw [ha1, ha2, sub_sub_cancel]
  rw [mat_decomp_basis x]
  simp only [map_sum, map_smul, hunit]
  rfl

private lemma actsTrivially_mat : ActsTrivially Mat := by
  intro d x
  obtain ⟨a, rfl⟩ := der_eq_ad d
  exact comm_mem a x

private lemma ad_add (a b : Mat) : ad (a + b) = ad a + ad b := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (a + b) * x - x * (a + b) = (a * x - x * a) + (b * x - x * b)
  noncomm_ring

private lemma ad_smul (r : ℚ) (a : Mat) : ad (r • a) = r • ad a := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (r • a) * x - x * (r • a) = r • (a * x - x * a)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private lemma ad_one : ad (1 : Mat) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (1 : Mat) * x - x * 1 = 0
  simp

private lemma bracket_ad (a b : Mat) : bracket (ad a) (ad b) = ad (a * b - b * a) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (a * (b * x - x * b) - (b * x - x * b) * a) -
      (b * (a * x - x * a) - (a * x - x * a) * b) =
    (a * b - b * a) * x - x * (a * b - b * a)
  noncomm_ring

private lemma trivialH1_eq_zero (f : trivialH1 Mat) : f = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro d
  obtain ⟨a, rfl⟩ := der_eq_ad d
  have hdec : ad a =
      ((a 0 0 - a 1 1) / 2) • bracket (ad (E 0 1)) (ad (E 1 0)) +
      a 0 1 • bracket (ad (E 0 0)) (ad (E 0 1)) +
      a 1 0 • bracket (ad (E 1 1)) (ad (E 1 0)) := by
    rw [bracket_ad, bracket_ad, bracket_ad, ← H_eq_comm, ← E01_eq_comm, ← E10_eq_comm]
    conv_lhs => rw [mat_decomp_comm a]
    rw [ad_add, ad_add, ad_add, ad_smul, ad_smul, ad_smul, ad_smul, ad_one, smul_zero, zero_add]
  change f.val (ad a) = 0
  rw [hdec, map_add, map_add, map_smul, map_smul, map_smul,
    f.property, f.property, f.property, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

private lemma trivialH1_not_equiv (V : Type) [AddCommGroup V] [Module ℚ V] :
    IsEmpty ((trivialH1 Mat) ≃ₗ[ℚ] (V × ℚ)) := by
  refine ⟨fun e => ?_⟩
  have h1 : e.symm (0, (0 : ℚ)) = e.symm (0, (1 : ℚ)) := by
    rw [trivialH1_eq_zero (e.symm (0, 0)), trivialH1_eq_zero (e.symm (0, 1))]
  have h2 := congrArg (fun x => (e x).2) h1
  simp only [LinearEquiv.apply_symm_apply] at h2
  exact zero_ne_one h2

end

end Mo460148Proof

theorem OMA.solution : type_of% @OMA.S_mo_460148.main :=
  ⟨Mo460148Proof.karoubiH0_equiv,
   Mo460148Proof.actsTrivially_mat,
   Mo460148Proof.trivialH1_not_equiv⟩
