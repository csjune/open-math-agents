import OMAStatements.S_mo_278600

open OMA.S_mo_278600 TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_278600.main := by
  intro n k l
  have he : eulerClass n k l = (k * l) • hyperplaneClass n ^ 2 := by
    have hp : totalChernPoly k l =
        1 + Polynomial.C (k + l) * Polynomial.X + Polynomial.C (k * l) * Polynomial.X ^ 2 := by
      simp only [totalChernPoly, lineBundleChernPoly, map_add, map_mul]
      ring
    rw [eulerClass, hp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_one]
    norm_num
  refine ⟨⟨⟨⟨⟨fun x => inl (eulerClass n k l * snd x), by simp⟩, fun _ _ => by simp [mul_add]⟩,
    fun x y => by ext <;> simp [signGrad, smul_eq_mul] <;> ring,
    fun _ => by simp, by simp⟩⟩, fun d => ?_⟩
  have h_inr (b : CohomologyCP n) : d.toAddMonoidHom (inr b) = inl (eulerClass n k l * b) := by
    have h := d.leibniz (inl b) (inr 1)
    rw [inl_mul_inr, smul_eq_mul, mul_one, d.map_base, zero_mul, zero_add, d.transgression] at h
    simpa only [signGrad, fst_inl, snd_inl, inr_zero, sub_zero, ← inl_mul, mul_comm] using h
  have h_pow (j : ℕ) : d.toAddMonoidHom (inr (hyperplaneClass n ^ j)) =
      inl ((k * l) • hyperplaneClass n ^ (j + 2)) := by
    rw [h_inr, he, smul_mul_assoc, ← pow_add, Nat.add_comm 2 j]
  refine ⟨fun x => ?_, h_pow, fun j hj => ?_, fun j hj c => ?_⟩
  · rw [← inl_fst_add_inr_snd_eq x, map_add, d.map_base, zero_add, h_inr, d.map_base]
  · rw [h_pow, hyperplaneClass, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (by omega))), smul_zero, inl_zero]
  · rw [inr_smul, map_zsmul, h_pow, ← inl_smul, smul_smul]
    refine ⟨fun h => ?_, fun h => by rw [h, zero_smul, inl_zero]⟩
    have hm : (c * (k * l)) • (Polynomial.X : Polynomial ℤ) ^ (j + 2) ∈
        Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)} := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_zsmul, map_pow, hyperplaneClass, fst_inl, fst_zero] using congrArg fst h
    simpa only [Polynomial.coeff_smul, Polynomial.coeff_X_pow, ↓reduceIte, smul_eq_mul,
      mul_one] using Polynomial.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hm) (j + 2) (by omega)
