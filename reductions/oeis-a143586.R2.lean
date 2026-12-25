import OMAStatements.S_oeis_a143586

-- Reduction oeis-a143586.R2 of A143586: Length of row n of the Kolakoski fan A143477.
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a143586_R2

open OMA.S_oeis_a143586

def H1 : Prop :=
  ∀ (k d : ℕ) (p w : List ℕ),
    p.length = d → (∀ s ∈ p, s = 1 ∨ s = 2) → (∀ x ∈ w, x = 1 ∨ x = 2) →
    (∀ q : List ℕ, q.length = d → (∀ s ∈ q, s = 1 ∨ s = 2) →
      ∀ a b : ℕ, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) →
        let u := q.foldr expand [a, b]
        k * Int.natAbs (2 * (u.sum : ℤ) - 3 * (u.length : ℤ)) ≤ u.length) →
    let v := p.foldr expand w
    k * Int.natAbs (2 * (v.sum : ℤ) - 3 * (v.length : ℤ)) ≤ v.length + k * 2 ^ d

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ d : ℕ,
    ∀ q : List ℕ, q.length = d → (∀ s ∈ q, s = 1 ∨ s = 2) →
      ∀ a b : ℕ, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) →
        let u := q.foldr expand [a, b]
        k * Int.natAbs (2 * (u.sum : ℤ) - 3 * (u.length : ℤ)) ≤ u.length

lemma kolList_mem_one_two (k : ℕ) : ∀ x ∈ kolList k, x = 1 ∨ x = 2 := by
  induction k with
  | zero =>
    intro x hx
    simp only [kolList, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | succ k ih =>
    intro x hx
    simp only [kolList, List.mem_append, List.mem_replicate] at hx
    rcases hx with hx | ⟨_, rfl⟩
    · exact ih x hx
    · split_ifs <;> omega

lemma kolList_len_ge (k : ℕ) : k + 3 ≤ (kolList k).length := by
  induction k with
  | zero => simp [kolList]
  | succ k ih =>
    simp only [kolList, List.length_append, List.length_replicate]
    have hlt : k + 2 < (kolList k).length := by omega
    have hget : (kolList k).getD (k + 2) 1 = (kolList k)[k + 2]'hlt :=
      List.getD_eq_getElem (kolList k) 1 hlt
    have hmem : (kolList k)[k + 2]'hlt = 1 ∨ (kolList k)[k + 2]'hlt = 2 :=
      kolList_mem_one_two k _ (List.getElem_mem hlt)
    rw [hget]
    omega

lemma K_mem_one_two (n : ℕ) (hn : 1 ≤ n) : K n = 1 ∨ K n = 2 := by
  unfold K
  have hlt : n - 1 < (kolList n).length := by
    have := kolList_len_ge n
    omega
  rw [List.getD_eq_getElem (kolList n) 0 hlt]
  exact kolList_mem_one_two n _ (List.getElem_mem hlt)

lemma expand_mem_one_two (s : ℕ) (hs : s = 1 ∨ s = 2) (l : List ℕ) :
    ∀ x ∈ expand s l, x = 1 ∨ x = 2 := by
  intro x hx
  simp only [expand, List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
  rcases hx with ⟨_, _, _, rfl⟩
  split_ifs <;> omega

lemma expand_length (s : ℕ) (l : List ℕ) : (expand s l).length = l.sum := by
  unfold expand
  rw [List.length_flatMap]
  have hmap :
      (List.range l.length).map
        (fun i => (List.replicate (l.getD i 0) (if i % 2 = 0 then s else 3 - s)).length) = l := by
    refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
    · simp
    · simp only [List.getElem_map, List.getElem_range, List.length_replicate]
      exact List.getD_eq_getElem l 0 hi2
  simpa only [Function.comp_def] using congrArg List.sum hmap

lemma row_mem_one_two (n : ℕ) (hn : 1 ≤ n) : ∀ x ∈ row n, x = 1 ∨ x = 2 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      intro x hx
      simp only [row, List.mem_singleton] at hx
      exact Or.inl hx
    | succ k =>
      exact expand_mem_one_two (K (k + 2)) (K_mem_one_two (k + 2) (by omega)) (row (k + 1))

lemma row_succ_eq (n : ℕ) (hn : 1 ≤ n) : row (n + 1) = expand (K (n + 1)) (row n) := by
  cases n with
  | zero => omega
  | succ m => rfl

lemma L_succ_eq_sum (n : ℕ) (hn : 1 ≤ n) : L (n + 1) = (row n).sum := by
  unfold L
  rw [row_succ_eq n hn, expand_length]

lemma two_mem_expand_of_len_ge_two (s : ℕ) (hs : s = 1 ∨ s = 2) (l : List ℕ)
    (hl : ∀ x ∈ l, x = 1 ∨ x = 2) (hlen : 2 ≤ l.length) : 2 ∈ expand s l := by
  simp only [expand, List.mem_flatMap, List.mem_range, List.mem_replicate]
  rcases hs with rfl | rfl
  · refine ⟨1, by omega, ?_, by decide⟩
    have hlt : 1 < l.length := by omega
    rw [List.getD_eq_getElem l 0 hlt]
    have h12 := hl _ (List.getElem_mem hlt)
    omega
  · refine ⟨0, by omega, ?_, by decide⟩
    have hlt : 0 < l.length := by omega
    rw [List.getD_eq_getElem l 0 hlt]
    have h12 := hl _ (List.getElem_mem hlt)
    omega

lemma list_length_le_sum (l : List ℕ) (hl : ∀ x ∈ l, x = 1 ∨ x = 2) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a = 1 ∨ a = 2 := hl a List.mem_cons_self
    have ht := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]
    omega

lemma sum_ge_length_add_one (l : List ℕ) (hl : ∀ x ∈ l, x = 1 ∨ x = 2) (h2 : 2 ∈ l) :
    l.length + 1 ≤ l.sum := by
  induction l with
  | nil => simp at h2
  | cons a t ih =>
    have ha : a = 1 ∨ a = 2 := hl a List.mem_cons_self
    have htl : ∀ x ∈ t, x = 1 ∨ x = 2 := fun x hx => hl x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]
    rcases ha with rfl | rfl
    · have h2t : 2 ∈ t := by
        simp only [List.mem_cons] at h2
        rcases h2 with h | h
        · omega
        · exact h
      have := ih htl h2t
      omega
    · have := list_length_le_sum t htl
      omega

lemma row_three_val : row 3 = [2, 2] := by decide

lemma row_two_mem_and_L_ge (n : ℕ) (hn : 3 ≤ n) : 2 ∈ row n ∧ n - 1 ≤ L n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_⟩
    · rw [row_three_val]; decide
    · unfold L; rw [row_three_val]; decide
  | succ m hm ih =>
    rcases ih with ⟨h2m, hLm⟩
    have hlen : 2 ≤ (row m).length := by
      change 2 ≤ L m
      omega
    have hmem : ∀ x ∈ row m, x = 1 ∨ x = 2 := row_mem_one_two m (by omega)
    refine ⟨?_, ?_⟩
    · rw [row_succ_eq m (by omega)]
      exact two_mem_expand_of_len_ge_two (K (m + 1)) (K_mem_one_two (m + 1) (by omega))
        (row m) hmem hlen
    · rw [L_succ_eq_sum m (by omega)]
      have hsum := sum_ge_length_add_one (row m) hmem h2m
      change L m + 1 ≤ (row m).sum at hsum
      omega

lemma row_add_eq_foldr (n d : ℕ) (hn : 1 ≤ n) :
    row (n + d) = ((List.range d).reverse.map fun i => K (n + 1 + i)).foldr expand (row n) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.foldr_cons, ← ih]
    have h1 : n + (d + 1) = (n + d) + 1 := by omega
    have h2 : n + 1 + d = (n + d) + 1 := by omega
    rw [h1, h2, row_succ_eq (n + d) (by omega)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a143586.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt hε
  set k : ℕ := k0 + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_inv : (1 : ℝ) / (k : ℝ) < ε := by
    simpa [k] using hk0
  obtain ⟨d, hd⟩ := h2 k (by omega)
  refine ⟨max (k * 2 ^ d + 2) (max 3 (d + 1)), fun m hm => ?_⟩
  have hm3 : 3 ≤ m := le_trans (le_trans (le_max_left 3 (d + 1)) (le_max_right _ _)) hm
  have hmd : d + 1 ≤ m := le_trans (le_trans (le_max_right 3 (d + 1)) (le_max_right _ _)) hm
  have hmk : k * 2 ^ d + 2 ≤ m := le_trans (le_max_left _ _) hm
  set n : ℕ := m - d
  have hn1 : 1 ≤ n := by omega
  have hnd : n + d = m := by omega
  let p : List ℕ := (List.range d).reverse.map fun i => K (n + 1 + i)
  have hp_len : p.length = d := by
    simp [p]
  have hp_mem : ∀ s ∈ p, s = 1 ∨ s = 2 := by
    intro s hs
    simp only [p, List.mem_map, List.mem_reverse, List.mem_range] at hs
    rcases hs with ⟨i, _, rfl⟩
    exact K_mem_one_two (n + 1 + i) (by omega)
  have hbound := h1 k d p (row n) hp_len hp_mem (row_mem_one_two n hn1) hd
  have hfold : p.foldr expand (row n) = row m := by
    have := row_add_eq_foldr n d hn1
    rw [hnd] at this
    exact this.symm
  dsimp only at hbound
  rw [hfold] at hbound
  have hsum_eq : (row m).sum = L (m + 1) := (L_succ_eq_sum m (by omega)).symm
  have hlen_eq : (row m).length = L m := rfl
  rw [hsum_eq, hlen_eq] at hbound
  have hLm_ge : m - 1 ≤ L m := (row_two_mem_and_L_ge m hm3).2
  have hLm_gt : k * 2 ^ d < L m := by omega
  have hLm_pos : (0 : ℝ) < (L m : ℝ) := by
    have : 0 < L m := by omega
    exact_mod_cast this
  have hbound_R :
      (k : ℝ) * |(2 * (L (m + 1) : ℝ) - 3 * (L m : ℝ))| ≤ (L m : ℝ) + (k * 2 ^ d : ℝ) := by
    have hcast : ((k * Int.natAbs (2 * (L (m + 1) : ℤ) - 3 * (L m : ℤ)) : ℕ) : ℝ) ≤
        ((L m + k * 2 ^ d : ℕ) : ℝ) := by exact_mod_cast hbound
    have habs : ((Int.natAbs (2 * (L (m + 1) : ℤ) - 3 * (L m : ℤ)) : ℕ) : ℝ) =
        |(2 * (L (m + 1) : ℝ) - 3 * (L m : ℝ))| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]
      push_cast
      rfl
    push_cast at hcast
    rw [habs] at hcast
    exact hcast
  have hkd_lt : (k * 2 ^ d : ℝ) < (L m : ℝ) := by
    have : ((k * 2 ^ d : ℕ) : ℝ) < (L m : ℝ) := by exact_mod_cast hLm_gt
    simpa [Nat.cast_mul, Nat.cast_pow] using this
  have hstrict : (k : ℝ) * |(2 * (L (m + 1) : ℝ) - 3 * (L m : ℝ))| < 2 * (L m : ℝ) := by
    linarith
  rw [Real.dist_eq]
  have hrew : (L (m + 1) : ℝ) / (L m : ℝ) - 3 / 2 =
      (2 * (L (m + 1) : ℝ) - 3 * (L m : ℝ)) / (2 * (L m : ℝ)) := by
    field_simp [ne_of_gt hLm_pos]
  rw [hrew, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * (L m : ℝ))]
  have hdiv : |2 * (L (m + 1) : ℝ) - 3 * (L m : ℝ)| / (2 * (L m : ℝ)) < 1 / (k : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (L m : ℝ)) hk_pos]
    linarith
  exact lt_trans hdiv hk_inv

end OMA.R_oeis_a143586_R2
