import OMAStatements.S_mo_182336

open OMA.S_mo_182336 Finset

theorem OMA.solution : type_of% @OMA.S_mo_182336.main := by
  rintro (_ | n) hd k hk T hT
  · omega
  classical
  let b : ℤ := ⌊T⌋₊
  let I := Icc (-b) b
  have hmem (A : Points (n + 1) k T) (i j) : A.1 i j ∈ I := by
    have h1 : (A.1 i j : ℝ) ^ 2 ≤ T ^ 2 :=
      le_trans (single_le_sum (f := fun l => (A.1 i l : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
        (le_trans (single_le_sum (f := fun r => ∑ l, (A.1 r l : ℝ) ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)) A.2.2)
    have h2 : (A.1 i j).natAbs ≤ ⌊T⌋₊ :=
      Nat.le_floor <| by simpa using (sq_le_sq₀ (abs_nonneg _) hT).mp (by simpa using h1)
    simp only [I, mem_Icc, b]; omega
  have ex (A : Points (n + 1) k T) : ∃ j : Fin (n + 1), (A.1.submatrix Fin.succ j.succAbove).det ≠ 0 := by
    by_contra! h
    exact hk <| by
      rw [← A.2.1, Matrix.det_succ_row_zero]
      exact sum_eq_zero fun j _ => by simp [h j]
  let c (A : Points (n + 1) k T) := (ex A).choose
  let f (A : Points (n + 1) k T) : Fin (n + 1) × (Fin n × Fin (n + 1) ⊕ Fin n → I) :=
    (c A, Sum.elim (fun p => ⟨_, hmem A p.1.succ p.2⟩) (fun j => ⟨_, hmem A 0 ((c A).succAbove j)⟩))
  have inj : Function.Injective f := by
    intro A B e
    have hc : c A = c B := congrArg Prod.fst e
    have hlow (i : Fin n) (j : Fin (n + 1)) : A.1 i.succ j = B.1 i.succ j :=
      congrArg (fun z => (z.2 (.inl (i, j))).1) e
    have htop (j : Fin n) : A.1 0 ((c A).succAbove j) = B.1 0 ((c A).succAbove j) := by
      simpa [f, hc] using congrArg (fun z => (z.2 (.inr j)).1) e
    have hm (j : Fin (n + 1)) :
        (A.1.submatrix Fin.succ j.succAbove).det = (B.1.submatrix Fin.succ j.succAbove).det :=
      congrArg Matrix.det <| by ext i l; exact hlow i _
    have hdet : A.1.det = B.1.det := A.2.1.trans B.2.1.symm
    rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero,
      Fin.sum_univ_succAbove _ (c A), Fin.sum_univ_succAbove _ (c A)] at hdet
    simp_rw [htop, hm] at hdet
    have hmid : A.1 0 (c A) = B.1 0 (c A) :=
      mul_left_cancel₀ (pow_ne_zero _ (by decide)) <|
        mul_right_cancel₀ ((hm (c A)).symm ▸ (ex A).choose_spec) (add_right_cancel hdet)
    exact Subtype.ext <| Matrix.ext fun i j =>
      i.cases ((c A).succAboveCases hmid htop j) (fun r => hlow r j)
  refine ⟨Finite.of_injective f inj, ?_⟩
  have hcard := Nat.card_le_card_of_injective f inj
  have hi : Fintype.card I = 2 * ⌊T⌋₊ + 1 := by simp [I, Int.card_Icc, b]; omega
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_sum,
    Fintype.card_fin, hi] at hcard
  exact hcard.trans_eq <| by congr 2; rw [show (n + 1) ^ 2 = n * (n + 1) + n + 1 by ring]; omega
