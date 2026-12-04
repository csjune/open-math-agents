import OMAStatements.S_arxiv_2409_06655

-- Problem: The structure of Hurwitz numbers with fixed ramification profile and varying genus
-- Upstream: formal-conjectures statements/arxiv-2409.06655.lean:0 (declaration OMA.S_arxiv_2409_06655.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section Arxiv240906655

open OMA.S_arxiv_2409_06655

private lemma bracket_add_right (a x y : ℤ × ℤ) :
    bracket a (x + y) = bracket a x + bracket a y := by
  unfold bracket
  change a.1 * (x.2 + y.2) - (x.1 + y.1) * a.2 =
    (a.1 * x.2 - x.1 * a.2) + (a.1 * y.2 - y.1 * a.2)
  ring

private lemma bracket_add_left (x y b : ℤ × ℤ) :
    bracket (x + y) b = bracket x b + bracket y b := by
  unfold bracket
  change (x.1 + y.1) * b.2 - b.1 * (x.2 + y.2) =
    (x.1 * b.2 - b.1 * x.2) + (y.1 * b.2 - b.1 * y.2)
  ring

private lemma bracket_swap (x y : ℤ × ℤ) :
    bracket y x = -bracket x y := by
  unfold bracket
  ring

private lemma map_bracket_add_sum (x y : ℤ × ℤ) (r : List (ℤ × ℤ)) :
    (r.map (bracket (x + y))).sum = (r.map (bracket x)).sum + (r.map (bracket y)).sum := by
  induction r with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, bracket_add_left, ih]
    ring

private lemma pairSum_prepend_diff (l xs₁ xs₂ : List (ℤ × ℤ))
    (h : ∀ a, (xs₁.map (bracket a)).sum = (xs₂.map (bracket a)).sum) :
    pairSum (l ++ xs₁) - pairSum (l ++ xs₂) = pairSum xs₁ - pairSum xs₂ := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.sum_append, h a]
    omega

private lemma map_snd_prepend_eq (l xs₁ xs₂ : List (ℤ × ℤ))
    (h : (xs₁.map Prod.snd).sum = (xs₂.map Prod.snd).sum) :
    ((l ++ xs₁).map Prod.snd).sum = ((l ++ xs₂).map Prod.snd).sum := by
  simp only [List.map_append, List.sum_append, h]

private lemma merge_score_eq (k : ℤ) (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    score (k + bracket x y) (l ++ (x + y) :: r) = score k (l ++ x :: y :: r) := by
  have hsnd : (((x + y) :: r).map Prod.snd).sum = ((x :: y :: r).map Prod.snd).sum := by
    simp only [List.map_cons, List.sum_cons]
    change (x.2 + y.2) + (r.map Prod.snd).sum = x.2 + (y.2 + (r.map Prod.snd).sum)
    omega
  have hbr : ∀ a, (((x + y) :: r).map (bracket a)).sum = ((x :: y :: r).map (bracket a)).sum := by
    intro a
    simp only [List.map_cons, List.sum_cons, bracket_add_right]
    omega
  have hbase : pairSum (x :: y :: r) = bracket x y + pairSum ((x + y) :: r) := by
    simp only [pairSum, List.map_cons, List.sum_cons, map_bracket_add_sum]
    omega
  have hp := pairSum_prepend_diff l ((x + y) :: r) (x :: y :: r) hbr
  have hm := map_snd_prepend_eq l ((x + y) :: r) (x :: y :: r) hsnd
  unfold score
  omega

private lemma swap_score_eq (k : ℤ) (l r : List (ℤ × ℤ)) (x y : ℤ × ℤ) :
    score k (l ++ y :: x :: r) = score k (l ++ x :: y :: r) - 2 * bracket x y := by
  have hsnd : ((y :: x :: r).map Prod.snd).sum = ((x :: y :: r).map Prod.snd).sum := by
    simp only [List.map_cons, List.sum_cons]
    omega
  have hbr : ∀ a, ((y :: x :: r).map (bracket a)).sum = ((x :: y :: r).map (bracket a)).sum := by
    intro a
    simp only [List.map_cons, List.sum_cons]
    omega
  have hbase : pairSum (y :: x :: r) = pairSum (x :: y :: r) - 2 * bracket x y := by
    simp only [pairSum, List.map_cons, List.sum_cons]
    rw [bracket_swap y x]
    omega
  have hp := pairSum_prepend_diff l (y :: x :: r) (x :: y :: r) hbr
  have hm := map_snd_prepend_eq l (y :: x :: r) (x :: y :: r) hsnd
  unfold score
  omega

private lemma bracket_pos_of_hyp (x y : ℤ × ℤ)
    (hx1 : 0 < x.1) (hx2 : 0 < x.2) (hy1 : y.1 ≤ 0) (hy2 : 0 ≤ y.2)
    (hy : 0 ≤ y.1 → 0 < y.2) : 0 < bracket x y := by
  unfold bracket
  rcases lt_or_eq_of_le hy1 with hlt | heq
  · have h1 : 0 ≤ x.1 * y.2 := mul_nonneg (by omega) hy2
    have h2 : 0 < (-y.1) * x.2 := mul_pos (by omega) hx2
    have h3 : (-y.1) * x.2 = -(y.1 * x.2) := neg_mul y.1 x.2
    omega
  · have hy2pos : 0 < y.2 := hy (by omega)
    have h1 : 0 < x.1 * y.2 := mul_pos hx1 hy2pos
    rw [heq, zero_mul]
    omega

end Arxiv240906655

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_06655.main := by
  intro k l r x y hx1 hx2 hy1 hy2 hy
  exact ⟨merge_score_eq k l r x y,
    ⟨OMA.S_arxiv_2409_06655.bracket x y,
      bracket_pos_of_hyp x y hx1 hx2 hy1 hy2 hy,
      swap_score_eq k l r x y⟩⟩
