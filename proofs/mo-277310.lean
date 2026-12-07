import OMAStatements.S_mo_277310

open Filter OMA.S_mo_277310

theorem OMA.solution : type_of% @OMA.S_mo_277310.main := by
  have lg (k : ℕ) : ∀ᶠ n in U, k ≤ n :=
    (eventually_ge_atTop k).filter_mono (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
  refine ⟨fun ε hε => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hkp : (0 : ℝ) < k := lt_trans (by positivity) hk
    refine ⟨fun _ => ∅, fun n => Finset.Iio ⟨n / k, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩,
      fun x hx => (hx.exists.elim fun _ h => (Finset.notMem_empty _ h).elim),
      fun x ⟨j, hj⟩ => by
        filter_upwards [hj, lg ((j + 1) * k)] with n hxn hn
        rw [hxn, Finset.mem_Iio]
        have := (Nat.le_div_iff_mul_le (by exact_mod_cast hkp)).2 hn
        change min j n < n / k; omega,
      Hyperreal.ofSeq_lt_ofSeq.2 <| Eventually.of_forall fun n => by
        simp only [Finset.sdiff_empty, Fin.card_Iio]
        have : ((n / k : ℕ) : ℝ) * k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
        exact ((div_le_div_iff₀ (by positivity) hkp).2 (by linarith)).trans_lt
          ((one_div_lt hε hkp).mp hk)⟩
  · obtain ⟨A, B, hA, hB, hs⟩ := h infinitesimal
      (Hyperreal.ofSeq_lt_ofSeq.2 <| Eventually.of_forall fun _ => by positivity)
    have hBA : ∀ᶠ n in U, B n ⊆ A n := (Hyperreal.ofSeq_lt_ofSeq.mp hs).mono fun n hn => by
      have hc : (B n \ A n).card < 1 := by
        exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < n + 1)).mp hn
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
    have hall (j : ℕ) : ∀ᶠ n in U, stdPoint j n ∈ B n := hB ⟨j, Eventually.of_forall fun _ => rfl⟩
    have hne : ∀ᶠ n in U, (B n).Nonempty := (hall 0).mono fun _ h => ⟨_, h⟩
    let x : Point := fun n => if hn : (B n).Nonempty then (B n).max' hn else 0
    obtain ⟨j, hj⟩ := hA (show ∀ᶠ n in U, x n ∈ A n by
      filter_upwards [hne, hBA] with n hn hsub
      exact hsub (by simpa [x, hn] using (B n).max'_mem hn))
    obtain ⟨_, hf⟩ := (show ∀ᶠ _ in U, False by
      filter_upwards [hne, hj, hall (j + 1), lg (j + 1)] with n hn hx hnx hl
      have hv : (stdPoint (j + 1) n).val ≤ ((B n).max' hn).val := (B n).le_max' _ hnx
      rw [show (B n).max' hn = stdPoint j n by simpa [x, hn] using hx] at hv
      change min (j + 1) n ≤ min j n at hv; omega).exists
    exact hf
