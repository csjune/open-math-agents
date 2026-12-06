import OMAStatements.S_mo_443412

open Polynomial OMA.S_mo_443412

theorem OMA.solution : type_of% @OMA.S_mo_443412.main := by
  rintro ⟨f, hf, hf0, _, hfg⟩
  obtain ⟨s₁, h₁, _, hs₁, _, e₁⟩ := hfg (X ^ 2) (by simp [OnCusp]) (by simp)
  obtain ⟨s₂, h₂, _, hs₂, hh₂, e₂⟩ := hfg (X ^ 3) (by simp [OnCusp]) (by simp)
  have e₁2 := congrArg (fun p : ℚ[X] => p.coeff 2) e₁
  have e₂2 := congrArg (fun p : ℚ[X] => p.coeff 2) e₂
  have e₂3 := congrArg (fun p : ℚ[X] => p.coeff 3) e₂
  rw [coeff_mul_X_pow'] at e₁2 e₂2 e₂3
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, Nat.reduceLeDiff, Nat.not_succ_le_zero, ↓reduceIte, Nat.sub_self,
    hf0, show f.coeff 1 = 0 from hf, show h₂.coeff 1 = 0 from hh₂, mul_zero, zero_mul,
    add_zero, zero_add] at e₁2 e₂2 e₂3
  rcases mul_eq_zero.mp e₂2.symm with h | h
  · rw [h, zero_mul] at e₂3; exact hs₂ e₂3
  · rw [h, mul_zero] at e₁2; exact hs₁ e₁2
