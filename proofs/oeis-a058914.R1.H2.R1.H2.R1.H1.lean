import OMAReductions.R_oeis_a058914_R1_H2_R1_H2_R1

-- Step oeis-a058914.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a058914.R1.H2.R1.H2.R1
-- Credit: @csjune

theorem OMA.solution : OMA.R_oeis_a058914_R1_H2_R1_H2_R1.H1 := by
  intro f hf left refl
  have hf0 : f 0 = 0 := by
    have h0 := left 0 ⟨le_rfl, zero_le_one⟩
    have harg : (0 : ℝ) / (0 + 1) = 0 := by norm_num
    rw [harg] at h0
    linarith
  have hrange : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f u ∧ f u ≤ 1 := by
    have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
    obtain ⟨z₀, hz₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
    have hz₀_le : f z₀ ≤ 0 := by
      calc f z₀ ≤ f 0 := hmin (by norm_num)
        _ = 0 := hf0
    have hupper : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ≤ 1 - f z₀ := by
      intro u hu
      have h1u : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hm : f z₀ ≤ f (1 - u) := hmin h1u
      rw [refl u hu] at hm
      linarith
    have hz₀_ge : 0 ≤ f z₀ := by
      by_cases hz : z₀ ≤ 1 / 2
      · have hpos : 0 < 1 - z₀ := by linarith
        have hu : z₀ / (1 - z₀) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hz₀.1 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
        have harg : (z₀ / (1 - z₀)) / (z₀ / (1 - z₀) + 1) = z₀ := by
          field_simp
          ring
        have hl := left _ hu
        rw [harg] at hl
        have hmin_u : f z₀ ≤ f (z₀ / (1 - z₀)) := hmin hu
        linarith
      · have hz_gt : 1 / 2 < z₀ := lt_of_not_ge hz
        have hpos : 0 < z₀ := by linarith
        have hu : (1 - z₀) / z₀ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hz₀.2]) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
        have harg : ((1 - z₀) / z₀) / ((1 - z₀) / z₀ + 1) = 1 - z₀ := by
          field_simp
          ring
        have hl := left _ hu
        rw [harg, refl z₀ hz₀] at hl
        have hup := hupper _ hu
        linarith
    have hz₀_eq : f z₀ = 0 := le_antisymm hz₀_le hz₀_ge
    intro u hu
    refine ⟨?_, ?_⟩
    · calc (0 : ℝ) = f z₀ := hz₀_eq.symm
        _ ≤ f u := hmin hu
    · calc f u ≤ 1 - f z₀ := hupper u hu
        _ = 1 := by rw [hz₀_eq, sub_zero]
  have hleft_half : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), f x ≤ 1 / 2 := by
    intro x hx
    have hpos : 0 < 1 - x := by linarith [hx.2]
    have hu : x / (1 - x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx.1 hpos.le, (div_le_one hpos).mpr (by linarith [hx.2])⟩
    have harg : (x / (1 - x)) / (x / (1 - x) + 1) = x := by
      field_simp
      ring
    have hl := left _ hu
    rw [harg] at hl
    have hb := (hrange _ hu).2
    linarith
  have hright_half : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, 1 / 2 ≤ f y := by
    intro y hy
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
    have h1y : 1 - y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hb := hleft_half (1 - y) h1y
    rw [refl y hy01] at hb
    linarith
  let K : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ {p | p.1 ≤ p.2}
  have hK_comp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  have hK_ne : K.Nonempty := ⟨(0, 0), by simp [K]⟩
  have hcont_diff : ContinuousOn (fun p : ℝ × ℝ => f p.1 - f p.2) K :=
    (hf.comp continuous_fst.continuousOn (fun p hp => hp.1.1)).sub
      (hf.comp continuous_snd.continuousOn (fun p hp => hp.1.2))
  obtain ⟨⟨x₀, y₀⟩, hp₀, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont_diff
  have hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1 := hp₀.1.1
  have hy₀ : y₀ ∈ Set.Icc (0 : ℝ) 1 := hp₀.1.2
  have hxy₀ : x₀ ≤ y₀ := hp₀.2
  have hdiff_le : f x₀ - f y₀ ≤ 0 := by
    by_cases hy_half : y₀ ≤ 1 / 2
    · have h1x : 0 < 1 - x₀ := by linarith
      have h1y : 0 < 1 - y₀ := by linarith
      let x₁ := x₀ / (1 - x₀)
      let y₁ := y₀ / (1 - y₀)
      have hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hx₀.1 h1x.le, (div_le_one h1x).mpr (by linarith)⟩
      have hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hy₀.1 h1y.le, (div_le_one h1y).mpr (by linarith)⟩
      have hxy₁ : x₁ ≤ y₁ := by
        dsimp [x₁, y₁]
        rw [div_le_div_iff₀ h1x h1y]
        nlinarith
      have hargx : x₁ / (x₁ + 1) = x₀ := by dsimp [x₁]; field_simp; ring
      have hargy : y₁ / (y₁ + 1) = y₀ := by dsimp [y₁]; field_simp; ring
      have hfx : f x₀ = f x₁ / 2 := by simpa [hargx] using left x₁ hx₁
      have hfy : f y₀ = f y₁ / 2 := by simpa [hargy] using left y₁ hy₁
      have hmem : (x₁, y₁) ∈ K := ⟨⟨hx₁, hy₁⟩, hxy₁⟩
      have hm : f x₁ - f y₁ ≤ f x₀ - f y₀ := hmax hmem
      linarith
    · by_cases hx_half : 1 / 2 ≤ x₀
      · let a := 1 - y₀
        let b := 1 - x₀
        have ha : a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hy₀.2], by linarith⟩
        have hb : b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx₀.2], by linarith⟩
        have hab : a ≤ b := by dsimp [a, b]; linarith
        have h1a : 0 < 1 - a := by linarith [ha.2]
        have h1b : 0 < 1 - b := by linarith [hb.2]
        let a₁ := a / (1 - a)
        let b₁ := b / (1 - b)
        have ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg ha.1 h1a.le, (div_le_one h1a).mpr (by linarith [ha.2])⟩
        have hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hb.1 h1b.le, (div_le_one h1b).mpr (by linarith [hb.2])⟩
        have hab₁ : a₁ ≤ b₁ := by
          dsimp [a₁, b₁]
          rw [div_le_div_iff₀ h1a h1b]
          nlinarith
        have harga : a₁ / (a₁ + 1) = a := by dsimp [a₁]; field_simp; ring
        have hargb : b₁ / (b₁ + 1) = b := by dsimp [b₁]; field_simp; ring
        have hfa : f a = f a₁ / 2 := by simpa [harga] using left a₁ ha₁
        have hfb : f b = f b₁ / 2 := by simpa [hargb] using left b₁ hb₁
        have hfx : f x₀ = 1 - f b := by dsimp [b]; linarith [refl x₀ hx₀]
        have hfy : f y₀ = 1 - f a := by dsimp [a]; linarith [refl y₀ hy₀]
        have hmem : (a₁, b₁) ∈ K := ⟨⟨ha₁, hb₁⟩, hab₁⟩
        have hm : f a₁ - f b₁ ≤ f x₀ - f y₀ := hmax hmem
        linarith
      · have hx_lt : x₀ ≤ 1 / 2 := le_of_not_ge hx_half
        have hy_gt : 1 / 2 ≤ y₀ := le_of_not_ge hy_half
        have hfx := hleft_half x₀ ⟨hx₀.1, hx_lt⟩
        have hfy := hright_half y₀ ⟨hy_gt, hy₀.2⟩
        linarith
  intro x hx y hy hxy
  have hm : f x - f y ≤ f x₀ - f y₀ := hmax (show (x, y) ∈ K from ⟨⟨hx, hy⟩, hxy⟩)
  linarith
