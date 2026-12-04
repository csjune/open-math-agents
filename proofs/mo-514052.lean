import OMAStatements.S_mo_514052

open Matrix OMA.S_mo_514052

private theorem cur (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) (hW : (weight x y r).det ≠ 0) :
    dotProduct (curvature r) ((weight x y r)⁻¹ *ᵥ curvature r) = 0 := by
  let A : Mat := of fun i =>
    ![x i / r i, y i / r i, curvature r i, (r i ^ 2 - x i ^ 2 - y i ^ 2) / (2 * r i)]
  let B : Mat := of fun m j =>
    (![x j / r j, y j / r j, (r j ^ 2 - x j ^ 2 - y j ^ 2) / (2 * r j), curvature r j] : Fin 4 → ℝ) m
  have hfac : weight x y r = A * B := by
    ext i j
    have h2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
    have h3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl
    simp only [weight, A, B, curvature, mul_apply, of_apply, Fin.sum_univ_four,
      cons_val_zero, cons_val_one, h2, h3]
    have := (hr i).ne'; have := (hr j).ne'
    field_simp; ring
  have h1 : B * ((weight x y r)⁻¹ * A) = 1 := by
    rw [← Matrix.mul_assoc, mul_eq_one_comm, ← Matrix.mul_assoc, ← hfac]
    exact Matrix.mul_nonsing_inv _ hW.isUnit
  exact congrArg (fun M : Mat => M 3 2) h1

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := by
  intro x y r hr
  refine ⟨fun hw => ?_, fun ht => ?_⟩
  · simpa only [laplacian, sub_sub_cancel] using cur x y r hr hw
  · set M : Mat := completeLaplacian - (2 : ℝ) • 1
    have hW : weight x y r = M := by
      ext i j
      have := (hr i).ne'; have := (hr j).ne'
      by_cases h : i = j
      · subst h
        simp only [weight, M, completeLaplacian, Matrix.sub_apply, Matrix.smul_apply, one_apply,
          ↓reduceIte, smul_eq_mul]
        field_simp; ring
      · simp only [weight, M, completeLaplacian, Matrix.sub_apply, Matrix.smul_apply, one_apply,
          h, ↓reduceIte, smul_eq_mul, ht i j h]
        field_simp; ring
    have hM : M * ((4⁻¹ : ℝ) • M) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [M, completeLaplacian, mul_apply, Matrix.sub_apply, Matrix.smul_apply,
          one_apply, Fin.sum_univ_four, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.coe_ofNat_eq_mod, smul_eq_mul] <;> norm_num
    have hd : (weight x y r).det ≠ 0 := by
      rw [hW]; intro h0
      have := congrArg det hM
      rw [det_mul, h0, zero_mul, det_one] at this
      exact zero_ne_one this
    have hz := cur x y r hr hd
    rw [hW, inv_eq_right_inv hM, smul_mulVec, dotProduct_smul, smul_eq_mul] at hz
    linarith
