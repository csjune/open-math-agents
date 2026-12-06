import OMAStatements.S_mo_497373

open OMA.S_mo_497373 Finset MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_497373.main := by
  intro n _ b hb i j hij
  refine ⟨fun x hx => ⟨?_, fun S T hiS hjS hiT hjT => ?_⟩, fun t c S hiS hjS => ?_⟩
  · obtain ⟨σ, hσ⟩ := hx.2
    have hstep (u : Fin n) :
        insert u (univ.filter fun a => (σ a).val < (σ u).val) =
          univ.filter fun a => (σ a).val < (σ u).val + 1 := by
      ext a
      simp [le_iff_lt_or_eq, Fin.val_inj, σ.injective.eq_iff, or_comm]
    rcases lt_or_gt_of_ne (σ.injective.ne hij.ne) with h | h
    · refine ⟨univ.filter fun a => (σ a).val < (σ i).val, by simp, by simp [h.le], ?_⟩
      intro h0
      exact mul_ne_zero (hstep i ▸ hσ ((σ i).val + 1)) (hb _) (congrArg Prod.fst h0)
    · refine ⟨univ.filter fun a => (σ a).val < (σ j).val, by simp [h.le], by simp, ?_⟩
      intro h0
      exact mul_ne_zero (hstep j ▸ hσ ((σ j).val + 1)) (hb _) (congrArg Prod.snd h0)
  · have hp := hx.1 (C (b (insert j S) * b (insert i T)) * X (insert i S) * X (insert j T) -
        C (b (insert i S) * b (insert j T)) * X (insert j S) * X (insert i T)) fun t c => by
      simp [orbit, card_insert_of_notMem, prod_insert, hiS, hjS, hiT, hjT]; ring
    simp only [map_sub, map_mul, eval_C, eval_X, sub_eq_zero] at hp
    simpa only [agrees, pair, mul_assoc, mul_left_comm, mul_comm] using hp
  · simp [agrees, pair, orbit, card_insert_of_notMem, prod_insert, hiS, hjS]; ring
