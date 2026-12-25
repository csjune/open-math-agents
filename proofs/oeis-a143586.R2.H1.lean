import OMAReductions.R_oeis_a143586_R2

-- Proof of oeis-a143586.R2.H1: Chvatal pair-block discrepancy propagation for iterated expand
-- Credit: @csjune

namespace OeisA143586R2H1

open OMA.S_oeis_a143586

private lemma expand_mem_one_two (s : ℕ) (hs : s = 1 ∨ s = 2) (l : List ℕ) :
    ∀ x ∈ expand s l, x = 1 ∨ x = 2 := by
  intro x hx
  simp only [expand, List.mem_flatMap, List.mem_range, List.mem_replicate] at hx
  rcases hx with ⟨_, _, _, rfl⟩
  split_ifs <;> omega

private lemma expand_length (s : ℕ) (l : List ℕ) : (expand s l).length = l.sum := by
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

private lemma expand_nil (s : ℕ) : expand s [] = [] := by
  simp [expand]

private lemma expand_append (s : ℕ) (hs : s = 1 ∨ s = 2) (w1 w2 : List ℕ) :
    expand s (w1 ++ w2) =
      expand s w1 ++ expand (if w1.length % 2 = 0 then s else 3 - s) w2 := by
  unfold expand
  rw [List.length_append, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    have hlt : i < (w1 ++ w2).length := by rw [List.length_append]; omega
    rw [List.getD_eq_getElem (w1 ++ w2) 0 hlt, List.getD_eq_getElem w1 0 hi,
      List.getElem_append_left hi]
  · refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    have hlt : w1.length + j < (w1 ++ w2).length := by rw [List.length_append]; omega
    have hget : (w1 ++ w2).getD (w1.length + j) 0 = w2.getD j 0 := by
      rw [List.getD_eq_getElem (w1 ++ w2) 0 hlt, List.getD_eq_getElem w2 0 hj,
        List.getElem_append_right (Nat.le_add_right w1.length j)]
      simp
    have hval :
        (if (w1.length + j) % 2 = 0 then s else 3 - s) =
          (if j % 2 = 0 then (if w1.length % 2 = 0 then s else 3 - s)
            else 3 - (if w1.length % 2 = 0 then s else 3 - s)) := by
      split_ifs <;> omega
    simp only [hget, hval]

private lemma foldr_expand_nil (p : List ℕ) : p.foldr expand [] = [] := by
  induction p with
  | nil => rfl
  | cons s ps ih => simp only [List.foldr_cons, ih, expand_nil]

private lemma foldr_expand_mem_one_two (p w : List ℕ)
    (hp : ∀ s ∈ p, s = 1 ∨ s = 2) (hw : ∀ x ∈ w, x = 1 ∨ x = 2) :
    ∀ x ∈ p.foldr expand w, x = 1 ∨ x = 2 := by
  induction p with
  | nil => exact hw
  | cons s ps ih =>
    have hs : s = 1 ∨ s = 2 := hp s List.mem_cons_self
    exact expand_mem_one_two s hs _

private lemma foldr_expand_append (p w1 w2 : List ℕ) (hp : ∀ s ∈ p, s = 1 ∨ s = 2) :
    ∃ p' : List ℕ, p'.length = p.length ∧ (∀ s ∈ p', s = 1 ∨ s = 2) ∧
      p.foldr expand (w1 ++ w2) = p.foldr expand w1 ++ p'.foldr expand w2 := by
  induction p with
  | nil => exact ⟨[], rfl, fun _ h => by simp at h, rfl⟩
  | cons s ps ih =>
    have hs : s = 1 ∨ s = 2 := hp s List.mem_cons_self
    have hps : ∀ x ∈ ps, x = 1 ∨ x = 2 := fun x hx => hp x (List.mem_cons_of_mem s hx)
    obtain ⟨ps', hlen', hmem', hsplit⟩ := ih hps
    let u1 := ps.foldr expand w1
    let s' := if u1.length % 2 = 0 then s else 3 - s
    have hs' : s' = 1 ∨ s' = 2 := by
      dsimp only [s']
      split_ifs <;> omega
    refine ⟨s' :: ps', by simp [hlen'], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs'
      · exact hmem' x hx
    · simp only [List.foldr_cons, hsplit]
      exact expand_append s hs u1 (ps'.foldr expand w2)

private lemma list_sum_bounds (l : List ℕ) (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    l.length ≤ l.sum ∧ l.sum ≤ 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a = 1 ∨ a = 2 := hl a List.mem_cons_self
    have ht := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
    simp only [List.length_cons, List.sum_cons]
    omega

private lemma foldr_expand_length_le (p w : List ℕ)
    (hp : ∀ s ∈ p, s = 1 ∨ s = 2) (hw : ∀ x ∈ w, x = 1 ∨ x = 2) :
    (p.foldr expand w).length ≤ w.length * 2 ^ p.length := by
  induction p with
  | nil => simp
  | cons s ps ih =>
    have hps : ∀ x ∈ ps, x = 1 ∨ x = 2 := fun x hx => hp x (List.mem_cons_of_mem s hx)
    have hih := ih hps
    have hmem := foldr_expand_mem_one_two ps w hps hw
    have hsum := (list_sum_bounds (ps.foldr expand w) hmem).2
    simp only [List.foldr_cons, List.length_cons, expand_length]
    calc
      (ps.foldr expand w).sum ≤ 2 * (ps.foldr expand w).length := hsum
      _ ≤ 2 * (w.length * 2 ^ ps.length) := Nat.mul_le_mul_left 2 hih
      _ = w.length * 2 ^ (ps.length + 1) := by ring

private lemma natAbs_disc_le_length (l : List ℕ) (hl : ∀ x ∈ l, x = 1 ∨ x = 2) :
    Int.natAbs (2 * (l.sum : ℤ) - 3 * (l.length : ℤ)) ≤ l.length := by
  have ⟨h1, h2⟩ := list_sum_bounds l hl
  omega

private lemma main_aux (k d : ℕ)
    (hpairs : ∀ q : List ℕ, q.length = d → (∀ s ∈ q, s = 1 ∨ s = 2) →
      ∀ a b : ℕ, (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) →
        let u := q.foldr expand [a, b]
        k * Int.natAbs (2 * (u.sum : ℤ) - 3 * (u.length : ℤ)) ≤ u.length) :
    ∀ n : ℕ, ∀ w p : List ℕ, w.length = n → p.length = d →
      (∀ s ∈ p, s = 1 ∨ s = 2) → (∀ x ∈ w, x = 1 ∨ x = 2) →
      let v := p.foldr expand w
      k * Int.natAbs (2 * (v.sum : ℤ) - 3 * (v.length : ℤ)) ≤ v.length + k * 2 ^ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w p hwlen hplen hp hw
    cases w with
    | nil =>
      dsimp only
      rw [foldr_expand_nil]
      simp
    | cons a t =>
      cases t with
      | nil =>
        dsimp only
        have hmem := foldr_expand_mem_one_two p [a] hp hw
        have hdisc := natAbs_disc_le_length (p.foldr expand [a]) hmem
        have hlen := foldr_expand_length_le p [a] hp hw
        simp only [List.length_singleton, one_mul, hplen] at hlen
        have hmul : k * Int.natAbs
            (2 * ((p.foldr expand [a]).sum : ℤ) - 3 * ((p.foldr expand [a]).length : ℤ)) ≤
            k * 2 ^ d := Nat.mul_le_mul_left k (le_trans hdisc hlen)
        omega
      | cons b w' =>
        dsimp only
        have ha : a = 1 ∨ a = 2 := hw a List.mem_cons_self
        have hb : b = 1 ∨ b = 2 := hw b (List.mem_cons_of_mem a List.mem_cons_self)
        have hw' : ∀ x ∈ w', x = 1 ∨ x = 2 := fun x hx =>
          hw x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
        have hcons : a :: b :: w' = [a, b] ++ w' := rfl
        rw [hcons]
        obtain ⟨p', hp'len, hp'mem, hsplit⟩ := foldr_expand_append p [a, b] w' hp
        rw [hsplit]
        set u := p.foldr expand [a, b]
        set v' := p'.foldr expand w'
        have hu : k * Int.natAbs (2 * (u.sum : ℤ) - 3 * (u.length : ℤ)) ≤ u.length :=
          hpairs p hplen hp a b ha hb
        have hv' : k * Int.natAbs (2 * (v'.sum : ℤ) - 3 * (v'.length : ℤ)) ≤
            v'.length + k * 2 ^ d := by
          have hlt : w'.length < n := by
            simp only [List.length_cons] at hwlen
            omega
          exact ih w'.length hlt w' p' rfl (by omega) hp'mem hw'
        have hsum_app : ((u ++ v').sum : ℤ) = (u.sum : ℤ) + (v'.sum : ℤ) := by
          rw [List.sum_append, Nat.cast_add]
        have hlen_app : ((u ++ v').length : ℤ) = (u.length : ℤ) + (v'.length : ℤ) := by
          rw [List.length_append, Nat.cast_add]
        have heq :
            2 * ((u ++ v').sum : ℤ) - 3 * ((u ++ v').length : ℤ) =
              (2 * (u.sum : ℤ) - 3 * (u.length : ℤ)) +
              (2 * (v'.sum : ℤ) - 3 * (v'.length : ℤ)) := by
          rw [hsum_app, hlen_app]
          ring
        have htri :
            Int.natAbs (2 * ((u ++ v').sum : ℤ) - 3 * ((u ++ v').length : ℤ)) ≤
              Int.natAbs (2 * (u.sum : ℤ) - 3 * (u.length : ℤ)) +
              Int.natAbs (2 * (v'.sum : ℤ) - 3 * (v'.length : ℤ)) := by
          rw [heq]
          exact Int.natAbs_add_le _ _
        have hmul := Nat.mul_le_mul_left k htri
        rw [Nat.mul_add] at hmul
        refine le_trans hmul ?_
        rw [List.length_append]
        omega

end OeisA143586R2H1

theorem OMA.solution : OMA.R_oeis_a143586_R2.H1 := by
  intro k d p w hplen hp hw hpairs
  exact OeisA143586R2H1.main_aux k d hpairs w.length w p rfl hplen hp hw
