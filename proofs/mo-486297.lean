import OMAStatements.S_mo_486297

open OMA.S_mo_486297 MeasureTheory ProbabilityTheory Filter
open scoped Matrix BigOperators ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_486297.main := by
  intro Ω _ ν _ α μ S σ w ha hμ hS hσ hw hind hlaw
  let K := 2 + μ * S ^ 2
  let q := gammaMeasure α α (Set.Iic K)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hq : q < 1 := by
    have := isProbabilityMeasure_gammaMeasure ha ha
    have hp : 0 < gammaMeasure α α (Set.Iic K)ᶜ := by
      rw [Set.compl_Iic, gammaMeasure, withDensity_apply _ measurableSet_Ioi]
      rw [show gammaPDF α α = fun x => ENNReal.ofReal (gammaPDFReal α α x) from rfl,
        setLIntegral_pos_iff (measurable_gammaPDFReal α α).ennreal_ofReal]
      exact (by simp : 0 < volume (Set.Ioi K)).trans_le (measure_mono fun x hx =>
        ⟨(ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha ha (hK.trans_lt hx))).ne', hx⟩)
    simpa only [q, prob_add_prob_compl measurableSet_Iic] using
      ENNReal.lt_add_right (measure_ne_top (gammaMeasure α α) (Set.Iic K)) hp.ne'
  have hb (n : ℕ) : ν (dominates n μ σ w) ≤ q ^ n := by
    calc ν (dominates n μ σ w)
      _ ≤ ν (⋂ i ∈ Finset.range n, w i ⁻¹' Set.Iic K) := measure_mono fun ω hω => by
          simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic, Finset.mem_range]
          intro i hi
          have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h := hω (Pi.single ⟨i, hi⟩ 1) (by intro h; simpa using congrFun h ⟨i, hi⟩)
          simp only [Pi.single_apply, Matrix.mulVec_single_one, Matrix.col_apply,
            fourierMatrix, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp_ofReal_mul_I, mul_one,
            inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), apply_ite norm, norm_one, norm_zero,
            apply_ite (· ^ 2), one_pow, zero_pow two_ne_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
          have hs : ∑ k : Fin n, σ k ^ 2 * (n : ℝ)⁻¹ ≤ S ^ 2 :=
            (Finset.sum_le_card_nsmul _ _ (S ^ 2 * (n : ℝ)⁻¹) fun k _ =>
              mul_le_mul_of_nonneg_right
                (sq_abs (σ k) ▸ pow_le_pow_left₀ (abs_nonneg _) (hσ k) 2) (by positivity)).trans_eq
              (by simp; field_simp)
          exact h.le.trans (by dsimp [K]; gcongr)
      _ = ∏ i ∈ Finset.range n, ν (w i ⁻¹' Set.Iic K) :=
          hind.measure_inter_preimage_eq_mul _ fun _ _ => measurableSet_Iic
      _ = q ^ n := by simp [q, ← Measure.map_apply (hw _) measurableSet_Iic, hlaw]
  exact ⟨q, hq, hb, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (fun _ => bot_le) hb⟩
