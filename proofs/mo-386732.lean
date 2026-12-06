import OMAStatements.S_mo_386732

open OMA.S_mo_386732

theorem OMA.solution : type_of% @OMA.S_mo_386732.main := by
  intro k _ _ Z W
  have hzd (d : ℕ) (p : Polynomial k) :
      zeroDiv d p = zeroDiv 0 p + Finsupp.single none (d : ℤ) := by
    simp only [zeroDiv, add_assoc, ← Finsupp.single_add, Nat.cast_zero, zero_sub]
    congr 2; omega
  have halg_le : (algebraic (k := k)) ≤ rational := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro z ⟨d, p, q, _, _, ht, rfl⟩
    refine AddSubgroup.subset_closure ⟨p, q, by simpa using ht 0, by simpa using ht 1, ?_⟩
    rw [hzd d p, hzd d q, add_sub_add_right_eq_sub]
  have hdeg_zd (p : Polynomial k) : degree (zeroDiv 0 p) = 0 := by
    simp only [zeroDiv, map_add, map_multiset_sum, Multiset.map_map, Function.comp_def, degree,
      Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply, Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul, mul_one, Nat.cast_zero, zero_sub]
    rw [← (IsAlgClosed.splits p).natDegree_eq_card_roots]
    ring
  have hrat_le : ∀ z ∈ rational (k := k), z.1 = 0 ∧ degree z.2 = 0 := by
    let φ : Cycles k →+ ℤ × ℤ :=
      (AddMonoidHom.fst ℤ (Option k →₀ ℤ)).prod (degree.comp (AddMonoidHom.snd ℤ (Option k →₀ ℤ)))
    intro z hz
    have hmem : z ∈ φ.ker := (AddSubgroup.closure_le _).2 (by
      rintro w ⟨p, q, _, _, rfl⟩
      simp [φ, hdeg_zd]) hz
    simpa [φ, Prod.ext_iff] using hmem
  have hker_le : ∀ z : Cycles k, z.1 = 0 → degree z.2 = 0 → z ∈ algebraic := by
    rintro ⟨z1, D⟩ hz1 hD
    subst hz1
    have hgen (x : Option k) : ((0 : ℤ), Finsupp.single x (1 : ℤ) - Finsupp.single none 1) ∈
        algebraic := by
      cases x with
      | none => rw [sub_self]; exact zero_mem _
      | some a =>
        refine AddSubgroup.subset_closure
          ⟨1, Polynomial.X - Polynomial.C a, 1, by simp, by simp, fun t => ?_, ?_⟩
        · by_cases h1 : t = 1
          · simp [h1]
          · intro h0
            have h1' := congrArg (fun p => p.coeff 1) h0
            simp only [sub_mul, one_mul, mul_one, Polynomial.coeff_add, Polynomial.coeff_sub,
              Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero,
              ↓reduceIte, Nat.one_ne_zero, sub_zero, mul_one, add_zero] at h1'
            exact h1 (sub_eq_zero.mp h1').symm
        · simp [zeroDiv, Polynomial.roots_X_sub_C]
    have hsum : ((0 : ℤ), D) =
        D.sum (fun x n => n • ((0 : ℤ), Finsupp.single x 1 - Finsupp.single none 1)) := by
      apply Prod.ext
      · simp [Finsupp.sum, Prod.fst_sum]
      · simp only [Finsupp.sum, Prod.snd_sum, Prod.smul_snd, smul_sub, Finsupp.smul_single,
          smul_eq_mul, mul_one, Finset.sum_sub_distrib]
        have h1 : ∑ x ∈ D.support, Finsupp.single x (D x) = D := Finsupp.sum_single D
        have h2 : ∑ x ∈ D.support, Finsupp.single (none : Option k) (D x) =
            Finsupp.single none (degree D) := by
          rw [show degree D = ∑ x ∈ D.support, D x by simp [degree, Finsupp.liftAddHom_apply, Finsupp.sum]]
          exact (map_sum (Finsupp.singleAddHom (none : Option k)) _ _).symm
        rw [h1, h2, hD, Finsupp.single_zero, sub_zero]
    rw [hsum]
    exact AddSubgroup.sum_mem _ fun x _ => AddSubgroup.zsmul_mem _ (hgen x) _
  have hchar (z : Cycles k) : z ∈ rational ↔ z.1 = 0 ∧ degree z.2 = 0 :=
    ⟨hrat_le z, fun ⟨h1, h2⟩ => halg_le (hker_le z h1 h2)⟩
  refine ⟨⟨fun h => halg_le h, fun h => hker_le _ (hrat_le _ h).1 (hrat_le _ h).2⟩, ?_⟩
  rw [hchar]
  simp [sub_eq_zero]
