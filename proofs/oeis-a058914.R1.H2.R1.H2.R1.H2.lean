import OMAReductions.R_oeis_a058914_R1_H2_R1_H2_R1

-- Step oeis-a058914.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a058914.R1.H2.R1.H2.R1
-- Credit: @csjune

private lemma step_left (f : ℝ → ℝ)
    (left : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2)
    {a b hv : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hf : f (a / b) = hv) :
    f (a / (a + b)) = hv / 2 := by
  have hx : a / b ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩
  have h := left (a / b) hx
  have harg : (a / b) / (a / b + 1) = a / (a + b) := by
    have h1 : a / b + 1 = (a + b) / b := by field_simp
    rw [h1, div_div_div_cancel_right₀ hb.ne']
  rw [harg, hf] at h
  exact h

private lemma step_refl (f : ℝ → ℝ)
    (refl : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x)
    {a b hv : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hf : f (a / b) = hv) :
    f ((b - a) / b) = 1 - hv := by
  have hx : a / b ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩
  have h := refl (a / b) hx
  have harg : 1 - a / b = (b - a) / b := by field_simp
  rw [← harg, h, hf]

theorem OMA.solution : OMA.R_oeis_a058914_R1_H2_R1_H2_R1.H2 := by
  intro f hmono left refl x hx _ix fx
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have f_half : f (1 / 2) = 1 / 2 := by
    have h := refl (1 / 2) (by norm_num)
    norm_num at h
    linarith
  have f_1_3 : f (1 / 3) = 1 / 4 := by
    have h := step_left f left (a := 1) (b := 2) (hv := 1 / 2) (by norm_num) (by norm_num) (by norm_num) f_half
    norm_num at h; exact h
  have f_2_3 : f (2 / 3) = 3 / 4 := by
    have h := step_refl f refl (a := 1) (b := 3) (hv := 1 / 4) (by norm_num) (by norm_num) (by norm_num) f_1_3
    norm_num at h; exact h
  have f_2_5 : f (2 / 5) = 3 / 8 := by
    have h := step_left f left (a := 2) (b := 3) (hv := 3 / 4) (by norm_num) (by norm_num) (by norm_num) f_2_3
    norm_num at h; exact h
  have f_3_5 : f (3 / 5) = 5 / 8 := by
    have h := step_refl f refl (a := 2) (b := 5) (hv := 3 / 8) (by norm_num) (by norm_num) (by norm_num) f_2_5
    norm_num at h; exact h
  have f_3_8 : f (3 / 8) = 5 / 16 := by
    have h := step_left f left (a := 3) (b := 5) (hv := 5 / 8) (by norm_num) (by norm_num) (by norm_num) f_3_5
    norm_num at h; exact h
  have f_5_8 : f (5 / 8) = 11 / 16 := by
    have h := step_refl f refl (a := 3) (b := 8) (hv := 5 / 16) (by norm_num) (by norm_num) (by norm_num) f_3_8
    norm_num at h; exact h
  have f_5_13 : f (5 / 13) = 11 / 32 := by
    have h := step_left f left (a := 5) (b := 8) (hv := 11 / 16) (by norm_num) (by norm_num) (by norm_num) f_5_8
    norm_num at h; exact h
  have f_5_18 : f (5 / 18) = 11 / 64 := by
    have h := step_left f left (a := 5) (b := 13) (hv := 11 / 32) (by norm_num) (by norm_num) (by norm_num) f_5_13
    norm_num at h; exact h
  have f_13_18 : f (13 / 18) = 53 / 64 := by
    have h := step_refl f refl (a := 5) (b := 18) (hv := 11 / 64) (by norm_num) (by norm_num) (by norm_num) f_5_18
    norm_num at h; exact h
  have f_13_31 : f (13 / 31) = 53 / 128 := by
    have h := step_left f left (a := 13) (b := 18) (hv := 53 / 64) (by norm_num) (by norm_num) (by norm_num) f_13_18
    norm_num at h; exact h
  have f_8_13 : f (8 / 13) = 21 / 32 := by
    have h := step_refl f refl (a := 5) (b := 13) (hv := 11 / 32) (by norm_num) (by norm_num) (by norm_num) f_5_13
    norm_num at h; exact h
  have f_8_21 : f (8 / 21) = 21 / 64 := by
    have h := step_left f left (a := 8) (b := 13) (hv := 21 / 32) (by norm_num) (by norm_num) (by norm_num) f_8_13
    norm_num at h; exact h
  have f_8_29 : f (8 / 29) = 21 / 128 := by
    have h := step_left f left (a := 8) (b := 21) (hv := 21 / 64) (by norm_num) (by norm_num) (by norm_num) f_8_21
    norm_num at h; exact h
  have f_21_29 : f (21 / 29) = 107 / 128 := by
    have h := step_refl f refl (a := 8) (b := 29) (hv := 21 / 128) (by norm_num) (by norm_num) (by norm_num) f_8_29
    norm_num at h; exact h
  have f_21_50 : f (21 / 50) = 107 / 256 := by
    have h := step_left f left (a := 21) (b := 29) (hv := 107 / 128) (by norm_num) (by norm_num) (by norm_num) f_21_29
    norm_num at h; exact h
  have f_3_11 : f (3 / 11) = 5 / 32 := by
    have h := step_left f left (a := 3) (b := 8) (hv := 5 / 16) (by norm_num) (by norm_num) (by norm_num) f_3_8
    norm_num at h; exact h
  have f_8_11 : f (8 / 11) = 27 / 32 := by
    have h := step_refl f refl (a := 3) (b := 11) (hv := 5 / 32) (by norm_num) (by norm_num) (by norm_num) f_3_11
    norm_num at h; exact h
  have f_8_19 : f (8 / 19) = 27 / 64 := by
    have h := step_left f left (a := 8) (b := 11) (hv := 27 / 32) (by norm_num) (by norm_num) (by norm_num) f_8_11
    norm_num at h; exact h
  have f_1_4 : f (1 / 4) = 1 / 8 := by
    have h := step_left f left (a := 1) (b := 3) (hv := 1 / 4) (by norm_num) (by norm_num) (by norm_num) f_1_3
    norm_num at h; exact h
  have f_3_4 : f (3 / 4) = 7 / 8 := by
    have h := step_refl f refl (a := 1) (b := 4) (hv := 1 / 8) (by norm_num) (by norm_num) (by norm_num) f_1_4
    norm_num at h; exact h
  have f_3_7 : f (3 / 7) = 7 / 16 := by
    have h := step_left f left (a := 3) (b := 4) (hv := 7 / 8) (by norm_num) (by norm_num) (by norm_num) f_3_4
    norm_num at h; exact h
  have f_4_7 : f (4 / 7) = 9 / 16 := by
    have h := step_refl f refl (a := 3) (b := 7) (hv := 7 / 16) (by norm_num) (by norm_num) (by norm_num) f_3_7
    norm_num at h; exact h
  have f_4_11 : f (4 / 11) = 9 / 32 := by
    have h := step_left f left (a := 4) (b := 7) (hv := 9 / 16) (by norm_num) (by norm_num) (by norm_num) f_4_7
    norm_num at h; exact h
  have f_4_15 : f (4 / 15) = 9 / 64 := by
    have h := step_left f left (a := 4) (b := 11) (hv := 9 / 32) (by norm_num) (by norm_num) (by norm_num) f_4_11
    norm_num at h; exact h
  have f_11_15 : f (11 / 15) = 55 / 64 := by
    have h := step_refl f refl (a := 4) (b := 15) (hv := 9 / 64) (by norm_num) (by norm_num) (by norm_num) f_4_15
    norm_num at h; exact h
  have f_11_26 : f (11 / 26) = 55 / 128 := by
    have h := step_left f left (a := 11) (b := 15) (hv := 55 / 64) (by norm_num) (by norm_num) (by norm_num) f_11_15
    norm_num at h; exact h
  have f_2_7 : f (2 / 7) = 3 / 16 := by
    have h := step_left f left (a := 2) (b := 5) (hv := 3 / 8) (by norm_num) (by norm_num) (by norm_num) f_2_5
    norm_num at h; exact h
  have f_5_7 : f (5 / 7) = 13 / 16 := by
    have h := step_refl f refl (a := 2) (b := 7) (hv := 3 / 16) (by norm_num) (by norm_num) (by norm_num) f_2_7
    norm_num at h; exact h
  have f_5_12 : f (5 / 12) = 13 / 32 := by
    have h := step_left f left (a := 5) (b := 7) (hv := 13 / 16) (by norm_num) (by norm_num) (by norm_num) f_5_7
    norm_num at h; exact h
  have f_7_12 : f (7 / 12) = 19 / 32 := by
    have h := step_refl f refl (a := 5) (b := 12) (hv := 13 / 32) (by norm_num) (by norm_num) (by norm_num) f_5_12
    norm_num at h; exact h
  have f_7_19 : f (7 / 19) = 19 / 64 := by
    have h := step_left f left (a := 7) (b := 12) (hv := 19 / 32) (by norm_num) (by norm_num) (by norm_num) f_7_12
    norm_num at h; exact h
  have f_7_26 : f (7 / 26) = 19 / 128 := by
    have h := step_left f left (a := 7) (b := 19) (hv := 19 / 64) (by norm_num) (by norm_num) (by norm_num) f_7_19
    norm_num at h; exact h
  have f_19_26 : f (19 / 26) = 109 / 128 := by
    have h := step_refl f refl (a := 7) (b := 26) (hv := 19 / 128) (by norm_num) (by norm_num) (by norm_num) f_7_26
    norm_num at h; exact h
  have f_19_45 : f (19 / 45) = 109 / 256 := by
    have h := step_left f left (a := 19) (b := 26) (hv := 109 / 128) (by norm_num) (by norm_num) (by norm_num) f_19_26
    norm_num at h; exact h
  have f_3_10 : f (3 / 10) = 7 / 32 := by
    have h := step_left f left (a := 3) (b := 7) (hv := 7 / 16) (by norm_num) (by norm_num) (by norm_num) f_3_7
    norm_num at h; exact h
  have f_7_10 : f (7 / 10) = 25 / 32 := by
    have h := step_refl f refl (a := 3) (b := 10) (hv := 7 / 32) (by norm_num) (by norm_num) (by norm_num) f_3_10
    norm_num at h; exact h
  have f_7_17 : f (7 / 17) = 25 / 64 := by
    have h := step_left f left (a := 7) (b := 10) (hv := 25 / 32) (by norm_num) (by norm_num) (by norm_num) f_7_10
    norm_num at h; exact h
  have f_10_17 : f (10 / 17) = 39 / 64 := by
    have h := step_refl f refl (a := 7) (b := 17) (hv := 25 / 64) (by norm_num) (by norm_num) (by norm_num) f_7_17
    norm_num at h; exact h
  have f_10_27 : f (10 / 27) = 39 / 128 := by
    have h := step_left f left (a := 10) (b := 17) (hv := 39 / 64) (by norm_num) (by norm_num) (by norm_num) f_10_17
    norm_num at h; exact h
  have f_10_37 : f (10 / 37) = 39 / 256 := by
    have h := step_left f left (a := 10) (b := 27) (hv := 39 / 128) (by norm_num) (by norm_num) (by norm_num) f_10_27
    norm_num at h; exact h
  have f_27_37 : f (27 / 37) = 217 / 256 := by
    have h := step_refl f refl (a := 10) (b := 37) (hv := 39 / 256) (by norm_num) (by norm_num) (by norm_num) f_10_37
    norm_num at h; exact h
  have f_27_64 : f (27 / 64) = 217 / 512 := by
    have h := step_left f left (a := 27) (b := 37) (hv := 217 / 256) (by norm_num) (by norm_num) (by norm_num) f_27_37
    norm_num at h; exact h
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hx_lt : x < 21 / 50 := lt_of_not_ge hlt
    by_cases h13 : x ≤ 13 / 31
    · have hm := hmono hx01 (by norm_num) h13
      rw [fx, f_13_31] at hm
      linarith [hx.1]
    · have h13_lt : 13 / 31 < x := lt_of_not_ge h13
      have hm := hmono hx01 (by norm_num) hx_lt.le
      rw [fx, f_21_50] at hm
      linarith
  · by_contra hgt
    have hx_gt : 8 / 19 < x := lt_of_not_ge hgt
    by_cases h11 : 11 / 26 ≤ x
    · have hm := hmono (by norm_num) hx01 h11
      rw [fx, f_11_26] at hm
      linarith [hx.2]
    · have hx_lt11 : x < 11 / 26 := lt_of_not_ge h11
      by_cases h19 : 19 / 45 ≤ x
      · have hm := hmono (by norm_num) hx01 h19
        rw [fx, f_19_45] at hm
        linarith
      · have hx_lt19 : x < 19 / 45 := lt_of_not_ge h19
        by_cases h27 : 27 / 64 ≤ x
        · have hm := hmono (by norm_num) hx01 h27
          rw [fx, f_27_64] at hm
          linarith
        · have hx_lt27 : x < 27 / 64 := lt_of_not_ge h27
          have hm := hmono (by norm_num) hx01 hx_gt.le
          rw [fx, f_8_19] at hm
          linarith
