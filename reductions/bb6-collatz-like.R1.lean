import OMAStatements.S_bb6_collatz_like

-- Reduction bb6-collatz-like.R1 of A 6-state machine with Collatz-like rules on a list
-- Credit: @csjune
-- Exact reduction of the 6-state Busy Beaver holdout 1RB1RA_1LC0RC_---0LD_0LE0RF_1RE0RA_0LF1LB
-- to its accelerated pure (Nat x List Bool) Collatz-like list-rewriting system.
-- Starting from the blank tape, 7 steps reach 0^inf 1^3 [E1] 0^inf, encoded as (3, []).
-- Maintaining the invariant a = 3 or 6 <= a, every non-halting step of the accelerated
-- list map advances the raw TM deterministically by >= 5 steps up to trailing zeros.
-- Halting occurs if and only if the orbit hits one of two orthogonal channels:
--   H1: reset halt (a = 3, leading 1^2 followed by 00), halting in 17 TM steps
--   H2: single-zero isolated-one halt (leading 1^b followed by 0 1 0), halting in b + 4 TM steps

namespace OMA.R_bb6_collatz_like_R1

open OMA.S_bb6_collatz_like

private lemma rec_add {α : Type} (f : α → α) (m n : ℕ) (x : α) :
    Nat.rec (motive := fun _ => α) x (fun _ => f) (m + n) =
    Nat.rec (motive := fun _ => α)
      (Nat.rec (motive := fun _ => α) x (fun _ => f) m) (fun _ => f) n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private lemma run_eq_rec (n : ℕ) :
    run n = Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.A, [], .s0, []⟩) (fun _ o => o.bind step) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [run, ih]

private lemma run_add (m k : ℕ) :
    run (m + k) = Nat.rec (motive := fun _ => Option Cfg)
      (run m) (fun _ o => o.bind step) k := by
  rw [run_eq_rec, run_eq_rec, rec_add]

private lemma run_none_mono (n k : ℕ) (h : run n = none) : run (n + k) = none := by
  induction k with
  | zero => exact h
  | succ j ih =>
    rw [← Nat.add_assoc, run, ih]
    rfl

private lemma headD_eq_getD_zero (l : List Symbol) :
    l.headD .s0 = l.getD 0 .s0 := by
  cases l <;> rfl

private lemma tail_getD (l : List Symbol) (i : ℕ) :
    l.tail.getD i .s0 = l.getD (i + 1) .s0 := by
  cases l with
  | nil => rfl
  | cons a t => rfl

private lemma cons_getD_eq {u v : List Symbol} (b : Symbol)
    (h : ∀ i, u.getD i .s0 = v.getD i .s0) :
    ∀ i, (b :: u).getD i .s0 = (b :: v).getD i .s0 := by
  intro i
  cases i with
  | zero => rfl
  | succ j => exact h j

private lemma append_s0_getD (l : List Symbol) (i : ℕ) :
    (l ++ [Symbol.s0]).getD i .s0 = l.getD i .s0 := by
  induction l generalizing i with
  | nil =>
    cases i <;> rfl
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

private lemma append_s0_s0_getD (l : List Symbol) (i : ℕ) :
    (l ++ [Symbol.s0, Symbol.s0]).getD i .s0 = l.getD i .s0 := by
  have h1 : l ++ [Symbol.s0, Symbol.s0] = (l ++ [Symbol.s0]) ++ [Symbol.s0] := by simp
  rw [h1, append_s0_getD, append_s0_getD]

private lemma step_congr {c1 c2 : Cfg}
    (hq : c1.q = c2.q) (hh : c1.h = c2.h)
    (hl : ∀ i, c1.l.getD i .s0 = c2.l.getD i .s0)
    (hr : ∀ i, c1.r.getD i .s0 = c2.r.getD i .s0) :
    match step c1, step c2 with
    | none, none => True
    | some d1, some d2 =>
        d1.q = d2.q ∧ d1.h = d2.h ∧
        (∀ i, d1.l.getD i .s0 = d2.l.getD i .s0) ∧
        (∀ i, d1.r.getD i .s0 = d2.r.getD i .s0)
    | _, _ => False := by
  cases c1 with | mk q1 l1 h1 r1 =>
  cases c2 with | mk q2 l2 h2 r2 =>
  dsimp only at hq hh hl hr
  subst hq; subst hh
  simp only [step]
  cases htab : table q1 h1 with
  | none => trivial
  | some act =>
    cases act with | mk b rest =>
    cases rest with | mk dir nq =>
    cases dir with
    | false =>
      refine ⟨rfl, ?_, ?_, cons_getD_eq b hr⟩
      · rw [headD_eq_getD_zero, headD_eq_getD_zero]; exact hl 0
      · intro i; rw [tail_getD, tail_getD]; exact hl (i + 1)
    | true =>
      refine ⟨rfl, ?_, cons_getD_eq b hl, ?_⟩
      · rw [headD_eq_getD_zero, headD_eq_getD_zero]; exact hr 0
      · intro i; rw [tail_getD, tail_getD]; exact hr (i + 1)

private lemma rec_step_congr (k : ℕ) {c1 c2 d2 : Cfg}
    (hq : c1.q = c2.q) (hh : c1.h = c2.h)
    (hl : ∀ i, c1.l.getD i .s0 = c2.l.getD i .s0)
    (hr : ∀ i, c1.r.getD i .s0 = c2.r.getD i .s0)
    (h2 : Nat.rec (motive := fun _ => Option Cfg) (some c2) (fun _ o => o.bind step) k = some d2) :
    ∃ d1 : Cfg,
      Nat.rec (motive := fun _ => Option Cfg) (some c1) (fun _ o => o.bind step) k = some d1 ∧
      d1.q = d2.q ∧ d1.h = d2.h ∧
      (∀ i, d1.l.getD i .s0 = d2.l.getD i .s0) ∧
      (∀ i, d1.r.getD i .s0 = d2.r.getD i .s0) := by
  induction k generalizing d2 with
  | zero =>
    cases h2
    exact ⟨c1, rfl, hq, hh, hl, hr⟩
  | succ j ih =>
    change (Nat.rec (motive := fun _ => Option Cfg) (some c2) (fun _ o => o.bind step) j).bind step =
      some d2 at h2
    cases hprev : Nat.rec (motive := fun _ => Option Cfg) (some c2) (fun _ o => o.bind step) j with
    | none => rw [hprev] at h2; cases h2
    | some m2 =>
      rw [hprev] at h2
      have ⟨m1, hm1, mq, mh, ml, mr⟩ := ih hprev
      have hsc := step_congr mq mh ml mr
      dsimp only [Option.bind] at h2
      rw [h2] at hsc
      cases hst1 : step m1 with
      | none => rw [hst1] at hsc; exact False.elim hsc
      | some d1 =>
        rw [hst1] at hsc
        refine ⟨d1, ?_, hsc⟩
        change (Nat.rec (motive := fun _ => Option Cfg) (some c1) (fun _ o => o.bind step) j).bind step = some d1
        rw [hm1]
        exact hst1

private lemma sweep_A1 (k : ℕ) (l r : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.A, l, .s1, List.replicate k .s1 ++ r⟩)
      (fun _ o => o.bind step) k =
    some ⟨.A, List.replicate k .s1 ++ l, .s1, r⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ j ih =>
    have h1 : j + 1 = 1 + j := by omega
    refine Eq.trans (congrArg _ h1) ?_
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 1 j _) ?_
    have hs : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.A, l, .s1, .s1 :: (List.replicate j .s1 ++ r)⟩)
        (fun _ o => o.bind step) 1 =
        some ⟨.A, .s1 :: l, .s1, List.replicate j .s1 ++ r⟩ := rfl
    change Nat.rec (motive := fun _ => Option Cfg)
        (Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.A, l, .s1, .s1 :: (List.replicate j .s1 ++ r)⟩)
          (fun _ o => o.bind step) 1)
        (fun _ o => o.bind step) j = _
    rw [hs, ih (.s1 :: l)]
    congr 2
    rw [List.replicate_succ', List.append_assoc]
    rfl

private lemma sweep_C1_left (k : ℕ) (l r : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.C, .s0 :: (List.replicate k .s1 ++ l), .s1, r⟩)
      (fun _ o => o.bind step) (5 * k) =
    some ⟨.C, .s0 :: l, .s1, List.replicate k .s1 ++ r⟩ := by
  induction k generalizing r with
  | zero => rfl
  | succ j ih =>
    have h5 : 5 * (j + 1) = 5 + 5 * j := by omega
    refine Eq.trans (congrArg _ h5) ?_
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 5 (5 * j) _) ?_
    have hs : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.C, .s0 :: .s1 :: (List.replicate j .s1 ++ l), .s1, r⟩)
        (fun _ o => o.bind step) 5 =
        some ⟨.C, .s0 :: (List.replicate j .s1 ++ l), .s1, .s1 :: r⟩ := rfl
    change Nat.rec (motive := fun _ => Option Cfg)
        (Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.C, .s0 :: .s1 :: (List.replicate j .s1 ++ l), .s1, r⟩)
          (fun _ o => o.bind step) 5)
        (fun _ o => o.bind step) (5 * j) = _
    rw [hs, ih (.s1 :: r)]
    congr 2
    rw [List.replicate_succ', List.append_assoc]
    rfl

private lemma sweep_E1_00_loop (a : ℕ) (l w : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate a .s1 ++ l, .s1, .s0 :: .s0 :: w⟩)
      (fun _ o => o.bind step) (5 * a) =
    some ⟨.E, l, .s1, .s0 :: .s0 :: (List.replicate a .s1 ++ w)⟩ := by
  induction a generalizing w with
  | zero => rfl
  | succ j ih =>
    have h5 : 5 * (j + 1) = 5 + 5 * j := by omega
    refine Eq.trans (congrArg _ h5) ?_
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 5 (5 * j) _) ?_
    have hs : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, .s1 :: (List.replicate j .s1 ++ l), .s1, .s0 :: .s0 :: w⟩)
        (fun _ o => o.bind step) 5 =
        some ⟨.E, List.replicate j .s1 ++ l, .s1, .s0 :: .s0 :: .s1 :: w⟩ := rfl
    change Nat.rec (motive := fun _ => Option Cfg)
        (Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.E, .s1 :: (List.replicate j .s1 ++ l), .s1, .s0 :: .s0 :: w⟩)
          (fun _ o => o.bind step) 5)
        (fun _ o => o.bind step) (5 * j) = _
    rw [hs, ih (.s1 :: w)]
    congr 2
    rw [List.replicate_succ', List.append_assoc]
    rfl

private lemma block_E1_00 (a : ℕ) (w : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate a .s1, .s1, .s0 :: .s0 :: w⟩)
      (fun _ o => o.bind step) (5 * a + 8) =
    some ⟨.E, [.s1, .s1, .s1], .s1, List.replicate a .s1 ++ w⟩ := by
  refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) (5 * a) 8 _) ?_
  have h1 := sweep_E1_00_loop a [] w
  simp only [List.append_nil] at h1
  rw [h1]
  rfl

private lemma block_E1_011 (a b : ℕ) (w : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate a .s1, .s1,
        List.replicate b .s1 ++ [.s0, .s1, .s1] ++ w⟩)
      (fun _ o => o.bind step) (6 * b + 13) =
    some ⟨.E, List.replicate (a + 3) .s1, .s1, List.replicate b .s1 ++ w⟩ := by
  cases b with
  | zero =>
    have h : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, List.replicate a .s1, .s1, .s0 :: .s1 :: .s1 :: w⟩)
        (fun _ o => o.bind step) 13 =
        some ⟨.E, .s1 :: .s1 :: .s1 :: List.replicate a .s1, .s1, w⟩ := rfl
    exact h
  | succ b' =>
    have hsp : 6 * (b' + 1) + 13 = (((1 + b') + 3) + 5 * (b' + 2)) + 5 := by omega
    rw [hsp]
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step)
      (((1 + b') + 3) + 5 * (b' + 2)) 5 _) ?_
    have hs1 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, List.replicate a .s1, .s1,
          List.replicate (b' + 1) .s1 ++ [.s0, .s1, .s1] ++ w⟩)
        (fun _ o => o.bind step) (1 + b') =
        some ⟨.A, List.replicate b' .s1 ++ (.s0 :: List.replicate a .s1), .s1,
          .s0 :: .s1 :: .s1 :: w⟩ := by
      refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 1 b' _) ?_
      have h1 : Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.E, List.replicate a .s1, .s1,
            .s1 :: (List.replicate b' .s1 ++ (.s0 :: .s1 :: .s1 :: w))⟩)
          (fun _ o => o.bind step) 1 =
          some ⟨.A, .s0 :: List.replicate a .s1, .s1,
            List.replicate b' .s1 ++ (.s0 :: .s1 :: .s1 :: w)⟩ := rfl
      simp only [List.append_assoc, List.replicate_succ, List.cons_append, List.nil_append]
      rw [h1]
      exact sweep_A1 b' (.s0 :: List.replicate a .s1) (.s0 :: .s1 :: .s1 :: w)
    have hs2 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, List.replicate a .s1, .s1,
          List.replicate (b' + 1) .s1 ++ [.s0, .s1, .s1] ++ w⟩)
        (fun _ o => o.bind step) ((1 + b') + 3) =
        some ⟨.C, .s0 :: (List.replicate (b' + 2) .s1 ++ (.s0 :: List.replicate a .s1)), .s1, w⟩ := by
      refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) (1 + b') 3 _) ?_
      rw [hs1]
      rfl
    have hs3 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, List.replicate a .s1, .s1,
          List.replicate (b' + 1) .s1 ++ [.s0, .s1, .s1] ++ w⟩)
        (fun _ o => o.bind step) (((1 + b') + 3) + 5 * (b' + 2)) =
        some ⟨.C, .s0 :: .s0 :: List.replicate a .s1, .s1, List.replicate (b' + 2) .s1 ++ w⟩ := by
      refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) ((1 + b') + 3) (5 * (b' + 2)) _) ?_
      rw [hs2]
      exact sweep_C1_left (b' + 2) (.s0 :: List.replicate a .s1) w
    rw [hs3]
    rfl

private lemma block_E1_b1 (a : ℕ) (w : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate (a + 3) .s1, .s1, .s1 :: .s0 :: .s0 :: w⟩)
      (fun _ o => o.bind step) (5 * a + 21) =
    some ⟨.E, [.s1, .s1, .s1], .s1,
      List.replicate a .s1 ++ [.s0, .s0, .s0, .s1] ++ w⟩ := by
  have hsp : 5 * a + 21 = 13 + (5 * a + 8) := by omega
  rw [hsp]
  refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 13 (5 * a + 8) _) ?_
  have h13 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, .s1 :: .s1 :: .s1 :: List.replicate a .s1, .s1, .s1 :: .s0 :: .s0 :: w⟩)
      (fun _ o => o.bind step) 13 =
      some ⟨.E, List.replicate a .s1, .s1, .s0 :: .s0 :: .s0 :: .s0 :: .s0 :: .s1 :: w⟩ := rfl
  change Nat.rec (motive := fun _ => Option Cfg)
      (Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, .s1 :: .s1 :: .s1 :: List.replicate a .s1, .s1, .s1 :: .s0 :: .s0 :: w⟩)
        (fun _ o => o.bind step) 13)
      (fun _ o => o.bind step) (5 * a + 8) = _
  rw [h13]
  have hfin := block_E1_00 a (.s0 :: .s0 :: .s0 :: .s1 :: w)
  rw [List.append_assoc]
  exact hfin

private lemma block_E1_b2 (a : ℕ) (w : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate (a + 5) .s1, .s1, .s1 :: .s1 :: .s0 :: .s0 :: w⟩)
      (fun _ o => o.bind step) (5 * a + 27) =
    some ⟨.E, [.s1, .s1, .s1], .s1,
      List.replicate a .s1 ++ [.s0, .s0, .s1, .s1, .s0, .s0, .s1] ++ w⟩ := by
  have hsp : 5 * a + 27 = 19 + (5 * a + 8) := by omega
  rw [hsp]
  refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 19 (5 * a + 8) _) ?_
  have h19 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, .s1 :: .s1 :: .s1 :: .s1 :: .s1 :: List.replicate a .s1, .s1,
        .s1 :: .s1 :: .s0 :: .s0 :: w⟩)
      (fun _ o => o.bind step) 19 =
      some ⟨.E, List.replicate a .s1, .s1,
        .s0 :: .s0 :: .s0 :: .s0 :: .s1 :: .s1 :: .s0 :: .s0 :: .s1 :: w⟩ := rfl
  change Nat.rec (motive := fun _ => Option Cfg)
      (Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, .s1 :: .s1 :: .s1 :: .s1 :: .s1 :: List.replicate a .s1, .s1,
          .s1 :: .s1 :: .s0 :: .s0 :: w⟩)
        (fun _ o => o.bind step) 19)
      (fun _ o => o.bind step) (5 * a + 8) = _
  rw [h19]
  have hfin := block_E1_00 a (.s0 :: .s0 :: .s1 :: .s1 :: .s0 :: .s0 :: .s1 :: w)
  rw [List.append_assoc]
  exact hfin

private lemma block_E1_b3 (a : ℕ) (w : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate a .s1, .s1, .s1 :: .s1 :: .s1 :: .s0 :: .s0 :: w⟩)
      (fun _ o => o.bind step) 19 =
    some ⟨.E, List.replicate (a + 5) .s1, .s1, w⟩ := rfl

private lemma block_E1_bge4 (a b : ℕ) (w : List Symbol) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate a .s1, .s1,
        List.replicate (b + 4) .s1 ++ [.s0, .s0] ++ w⟩)
      (fun _ o => o.bind step) (6 * b + 23) =
    some ⟨.E, List.replicate (a + 3) .s1, .s1,
      List.replicate b .s1 ++ [.s0, .s0, .s1] ++ w⟩ := by
  have hsp : 6 * b + 23 = (((1 + (b + 3)) + 9) + 5 * (b + 1)) + 5 := by omega
  rw [hsp]
  refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step)
    (((1 + (b + 3)) + 9) + 5 * (b + 1)) 5 _) ?_
  have hs1 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate a .s1, .s1,
        List.replicate (b + 4) .s1 ++ [.s0, .s0] ++ w⟩)
      (fun _ o => o.bind step) (1 + (b + 3)) =
      some ⟨.A, List.replicate (b + 3) .s1 ++ (.s0 :: List.replicate a .s1), .s1, .s0 :: .s0 :: w⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 1 (b + 3) _) ?_
    have h1 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, List.replicate a .s1, .s1,
          List.replicate (b + 4) .s1 ++ [.s0, .s0] ++ w⟩)
        (fun _ o => o.bind step) 1 =
        some ⟨.A, .s0 :: List.replicate a .s1, .s1,
          List.replicate (b + 3) .s1 ++ (.s0 :: .s0 :: w)⟩ := by
      have hr : List.replicate (b + 4) Symbol.s1 ++ [Symbol.s0, Symbol.s0] ++ w =
          Symbol.s1 :: (List.replicate (b + 3) Symbol.s1 ++ (Symbol.s0 :: Symbol.s0 :: w)) := by
        rw [List.append_assoc, show b + 4 = (b + 3) + 1 by omega, List.replicate_succ, List.cons_append]
        rfl
      rw [hr]
      rfl
    rw [h1]
    exact sweep_A1 (b + 3) (.s0 :: List.replicate a .s1) (.s0 :: .s0 :: w)
  have hs2 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate a .s1, .s1,
        List.replicate (b + 4) .s1 ++ [.s0, .s0] ++ w⟩)
      (fun _ o => o.bind step) ((1 + (b + 3)) + 9) =
      some ⟨.C, .s0 :: (List.replicate (b + 1) .s1 ++ (.s0 :: List.replicate a .s1)), .s1,
        .s0 :: .s0 :: .s1 :: w⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) (1 + (b + 3)) 9 _) ?_
    rw [hs1]
    rfl
  have hs3 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, List.replicate a .s1, .s1,
        List.replicate (b + 4) .s1 ++ [.s0, .s0] ++ w⟩)
      (fun _ o => o.bind step) (((1 + (b + 3)) + 9) + 5 * (b + 1)) =
      some ⟨.C, .s0 :: .s0 :: List.replicate a .s1, .s1,
        List.replicate (b + 1) .s1 ++ (.s0 :: .s0 :: .s1 :: w)⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) ((1 + (b + 3)) + 9) (5 * (b + 1)) _) ?_
    rw [hs2]
    exact sweep_C1_left (b + 1) (.s0 :: List.replicate a .s1) (.s0 :: .s0 :: .s1 :: w)
  rw [hs3, List.append_assoc]
  rfl

private lemma split_bool_ones (r : List Bool) :
    r = List.replicate (r.takeWhile id).length true ++ r.dropWhile id ∧
    ∀ u : List Bool, r.dropWhile id ≠ true :: u := by
  induction r with
  | nil => exact ⟨rfl, fun u h => by cases h⟩
  | cons b t ih =>
    cases b with
    | false =>
      exact ⟨rfl, fun u h => by cases h⟩
    | true =>
      have ⟨h1, h2⟩ := ih
      refine ⟨?_, h2⟩
      simp only [List.takeWhile_cons, id_eq, ↓reduceIte, List.length_cons,
        List.replicate_succ, List.dropWhile_cons, List.cons_append]
      exact congrArg (true :: ·) h1

private lemma map_replicate_true (n : ℕ) :
    (List.replicate n true).map (fun b => if b then Symbol.s1 else Symbol.s0) =
    List.replicate n .s1 := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (.s1 :: ·) ih

/-- The accelerated (a, r) list-rewriting orbit avoids the reset halt (3, 1^2 00 ...). -/
def H1 : Prop :=
  ∀ n : ℕ,
    let p := Nat.rec (motive := fun _ => ℕ × List Bool) (3, []) (fun _ s =>
      let b := (s.2.takeWhile id).length
      let rest := s.2.dropWhile id
      match rest with
      | false :: true :: true :: w => (s.1 + 3, List.replicate b true ++ w)
      | false :: true :: _ => s
      | _ =>
        let w := rest.tail.tail
        if b = 0 then (3, List.replicate s.1 true ++ w)
        else if b = 1 then (3, List.replicate (s.1 - 3) true ++ [false, false, false, true] ++ w)
        else if b = 2 then
          if s.1 = 3 then s
          else (3, List.replicate (s.1 - 5) true ++ [false, false, true, true, false, false, true] ++ w)
        else if b = 3 then (s.1 + 5, w)
        else (s.1 + 3, List.replicate (b - 4) true ++ [false, false, true] ++ w)) n
    ¬ (p.1 = 3 ∧ (p.2.takeWhile id).length = 2 ∧
        match p.2.dropWhile id with
        | false :: true :: _ => False
        | _ => True)

/-- The accelerated (a, r) list-rewriting orbit avoids the isolated-one halt (1^b 0 1 0 ...). -/
def H2 : Prop :=
  ∀ n : ℕ,
    let p := Nat.rec (motive := fun _ => ℕ × List Bool) (3, []) (fun _ s =>
      let b := (s.2.takeWhile id).length
      let rest := s.2.dropWhile id
      match rest with
      | false :: true :: true :: w => (s.1 + 3, List.replicate b true ++ w)
      | false :: true :: _ => s
      | _ =>
        let w := rest.tail.tail
        if b = 0 then (3, List.replicate s.1 true ++ w)
        else if b = 1 then (3, List.replicate (s.1 - 3) true ++ [false, false, false, true] ++ w)
        else if b = 2 then
          if s.1 = 3 then s
          else (3, List.replicate (s.1 - 5) true ++ [false, false, true, true, false, false, true] ++ w)
        else if b = 3 then (s.1 + 5, w)
        else (s.1 + 3, List.replicate (b - 4) true ++ [false, false, true] ++ w)) n
    match p.2.dropWhile id with
    | false :: true :: true :: _ => True
    | false :: true :: _ => False
    | _ => True

theorem main : H1 → H2 → type_of% @OMA.S_bb6_collatz_like.main := by
  intro h1 h2
  let enc : List Bool → List Symbol := List.map (fun b => if b then Symbol.s1 else Symbol.s0)
  let f : ℕ × List Bool → ℕ × List Bool := fun s =>
    let b := (s.2.takeWhile id).length
    let rest := s.2.dropWhile id
    match rest with
    | false :: true :: true :: w => (s.1 + 3, List.replicate b true ++ w)
    | false :: true :: _ => s
    | _ =>
      let w := rest.tail.tail
      if b = 0 then (3, List.replicate s.1 true ++ w)
      else if b = 1 then (3, List.replicate (s.1 - 3) true ++ [false, false, false, true] ++ w)
      else if b = 2 then
        if s.1 = 3 then s
        else (3, List.replicate (s.1 - 5) true ++ [false, false, true, true, false, false, true] ++ w)
      else if b = 3 then (s.1 + 5, w)
      else (s.1 + 3, List.replicate (b - 4) true ++ [false, false, true] ++ w)
  have h00_a : ∀ (s : ℕ × List Bool) (b : ℕ) (w : List Bool),
      (s.1 = 3 ∨ 6 ≤ s.1) →
      let q :=
        if b = 0 then (3, List.replicate s.1 true ++ w)
        else if b = 1 then (3, List.replicate (s.1 - 3) true ++ [false, false, false, true] ++ w)
        else if b = 2 then
          if s.1 = 3 then s
          else (3, List.replicate (s.1 - 5) true ++ [false, false, true, true, false, false, true] ++ w)
        else if b = 3 then (s.1 + 5, w)
        else (s.1 + 3, List.replicate (b - 4) true ++ [false, false, true] ++ w)
      q.1 = 3 ∨ 6 ≤ q.1 := by
    intro s b w hs
    dsimp only
    by_cases h0 : b = 0
    · simp only [if_pos h0]; exact Or.inl trivial
    · simp only [if_neg h0]
      by_cases h1b : b = 1
      · simp only [if_pos h1b]; exact Or.inl trivial
      · simp only [if_neg h1b]
        by_cases h2b : b = 2
        · simp only [if_pos h2b]
          by_cases hs3 : s.1 = 3
          · simp only [if_pos hs3]; exact hs
          · simp only [if_neg hs3]; exact Or.inl trivial
        · simp only [if_neg h2b]
          by_cases h3b : b = 3
          · simp only [if_pos h3b]; right; omega
          · simp only [if_neg h3b]; right; omega
  have hinv_a : ∀ n : ℕ,
      let p := Nat.rec (motive := fun _ => ℕ × List Bool) (3, []) (fun _ => f) n
      p.1 = 3 ∨ 6 ≤ p.1 := by
    intro n
    induction n with
    | zero => left; rfl
    | succ k ih =>
      let p := Nat.rec (motive := fun _ => ℕ × List Bool) (3, []) (fun _ => f) k
      have ih' : p.1 = 3 ∨ 6 ≤ p.1 := ih
      change (f p).1 = 3 ∨ 6 ≤ (f p).1
      dsimp only [f]
      cases p.2.dropWhile id with
      | nil => exact h00_a p _ _ ih'
      | cons x xs =>
        cases x with
        | true => exact h00_a p _ _ ih'
        | false =>
          cases xs with
          | nil => exact h00_a p _ _ ih'
          | cons y ys =>
            cases y with
            | false => exact h00_a p _ _ ih'
            | true =>
              cases ys with
              | nil => exact ih'
              | cons z zs =>
                cases z with
                | false => exact ih'
                | true =>
                  dsimp only
                  right; omega
  have hstep_sim : ∀ (k : ℕ) (c : Cfg),
      let p := Nat.rec (motive := fun _ => ℕ × List Bool) (3, []) (fun _ => f) k
      c.q = .E → c.h = .s1 →
      (∀ i, c.l.getD i .s0 = (List.replicate p.1 .s1).getD i .s0) →
      (∀ i, c.r.getD i .s0 = (enc p.2).getD i .s0) →
      ∃ dk c', 1 ≤ dk ∧
        Nat.rec (motive := fun _ => Option Cfg) (some c) (fun _ o => o.bind step) dk = some c' ∧
        c'.q = .E ∧ c'.h = .s1 ∧
        (∀ i, c'.l.getD i .s0 = (List.replicate (f p).1 .s1).getD i .s0) ∧
        (∀ i, c'.r.getD i .s0 = (enc (f p).2).getD i .s0) := by
    intro k c p hq hh hl hr
    have ha : p.1 = 3 ∨ 6 ≤ p.1 := hinv_a k
    have hh1 := h1 k
    have hh2 := h2 k
    have hsp := split_bool_ones p.2
    have hsplit := hsp.1
    have hnot_true := hsp.2
    let b := (p.2.takeWhile id).length
    let rest := p.2.dropWhile id
    have hr_split : ∀ i, c.r.getD i Symbol.s0 = (List.replicate b Symbol.s1 ++ enc rest).getD i Symbol.s0 := by
      intro i
      rw [hr i]
      have hm : enc p.2 = List.replicate b Symbol.s1 ++ enc rest := by
        rw [show enc p.2 = enc (List.replicate b true ++ rest) from congrArg enc hsplit]
        simp only [enc, List.map_append, map_replicate_true]
      rw [hm]
    have h00_case : ∀ (w : List Bool),
        (∀ i, c.r.getD i Symbol.s0 = (List.replicate b Symbol.s1 ++ [Symbol.s0, Symbol.s0] ++ enc w).getD i Symbol.s0) →
        (f p =
          if b = 0 then (3, List.replicate p.1 true ++ w)
          else if b = 1 then (3, List.replicate (p.1 - 3) true ++ [false, false, false, true] ++ w)
          else if b = 2 then
            if p.1 = 3 then p
            else (3, List.replicate (p.1 - 5) true ++ [false, false, true, true, false, false, true] ++ w)
          else if b = 3 then (p.1 + 5, w)
          else (p.1 + 3, List.replicate (b - 4) true ++ [false, false, true] ++ w)) →
        ¬ (p.1 = 3 ∧ b = 2) →
        ∃ dk c', 1 ≤ dk ∧
          Nat.rec (motive := fun _ => Option Cfg) (some c) (fun _ o => o.bind step) dk = some c' ∧
          c'.q = State.E ∧ c'.h = Symbol.s1 ∧
          (∀ i, c'.l.getD i Symbol.s0 = (List.replicate (f p).1 Symbol.s1).getD i Symbol.s0) ∧
          (∀ i, c'.r.getD i Symbol.s0 = (enc (f p).2).getD i Symbol.s0) := by
      intro w hrw hfp hnot32
      rw [hfp]
      by_cases hb0 : b = 0
      · simp only [if_pos hb0]
        have hbl := block_E1_00 p.1 (enc w)
        have ⟨c', hc', c'q, c'h, c'l, c'r⟩ :=
          rec_step_congr (5 * p.1 + 8) hq hh hl
            (by intro i; have hi := hrw i; rw [hb0] at hi; exact hi) hbl
        refine ⟨5 * p.1 + 8, c', by omega, hc', c'q, c'h, c'l, ?_⟩
        intro i
        rw [c'r i]
        simp only [enc, List.map_append, map_replicate_true]
      · simp only [if_neg hb0]
        by_cases hb1 : b = 1
        · simp only [if_pos hb1]
          have ha' : p.1 = (p.1 - 3) + 3 := by omega
          have hbl := block_E1_b1 (p.1 - 3) (enc w)
          have ⟨c', hc', c'q, c'h, c'l, c'r⟩ :=
            rec_step_congr (5 * (p.1 - 3) + 21) hq hh
              (by intro i; rw [hl i]; exact congrArg (fun x => (List.replicate x Symbol.s1).getD i Symbol.s0) ha')
              (by intro i; have hi := hrw i; rw [hb1] at hi; exact hi) hbl
          refine ⟨5 * (p.1 - 3) + 21, c', by omega, hc', c'q, c'h, c'l, ?_⟩
          intro i
          rw [c'r i]
          simp only [enc, List.map_append, map_replicate_true, List.map_cons, List.map_nil]; rfl
        · simp only [if_neg hb1]
          by_cases hb2 : b = 2
          · have hne3 : p.1 ≠ 3 := fun h3 => hnot32 ⟨h3, hb2⟩
            simp only [if_pos hb2, if_neg hne3]
            have ha' : p.1 = (p.1 - 5) + 5 := by omega
            have hbl := block_E1_b2 (p.1 - 5) (enc w)
            have ⟨c', hc', c'q, c'h, c'l, c'r⟩ :=
              rec_step_congr (5 * (p.1 - 5) + 27) hq hh
                (by intro i; rw [hl i]; exact congrArg (fun x => (List.replicate x Symbol.s1).getD i Symbol.s0) ha')
                (by intro i; have hi := hrw i; rw [hb2] at hi; exact hi) hbl
            refine ⟨5 * (p.1 - 5) + 27, c', by omega, hc', c'q, c'h, c'l, ?_⟩
            intro i
            rw [c'r i]
            simp only [enc, List.map_append, map_replicate_true, List.map_cons, List.map_nil]; rfl
          · simp only [if_neg hb2]
            by_cases hb3 : b = 3
            · simp only [if_pos hb3]
              have hbl := block_E1_b3 p.1 (enc w)
              have ⟨c', hc', c'q, c'h, c'l, c'r⟩ :=
                rec_step_congr 19 hq hh hl
                  (by intro i; have hi := hrw i; rw [hb3] at hi; exact hi) hbl
              exact ⟨19, c', by omega, hc', c'q, c'h, c'l, c'r⟩
            · simp only [if_neg hb3]
              have hb' : b = (b - 4) + 4 := by omega
              have hbl := block_E1_bge4 p.1 (b - 4) (enc w)
              have ⟨c', hc', c'q, c'h, c'l, c'r⟩ :=
                rec_step_congr (6 * (b - 4) + 23) hq hh hl
                  (by intro i; rw [hrw i]; exact congrArg (fun x => (List.replicate x Symbol.s1 ++ [Symbol.s0, Symbol.s0] ++ enc w).getD i Symbol.s0) hb') hbl
              refine ⟨6 * (b - 4) + 23, c', by omega, hc', c'q, c'h, c'l, ?_⟩
              intro i
              rw [c'r i]
              simp only [enc, List.map_append, map_replicate_true, List.map_cons, List.map_nil]; rfl
    cases hrc : rest with
    | nil =>
      apply h00_case []
      · intro i
        rw [hr_split i, hrc]
        simp only [enc, List.map_nil, List.append_nil]
        exact (append_s0_s0_getD (List.replicate b Symbol.s1) i).symm
      · change f p = _; simp only [f]; change _ = _; rw [show p.2.dropWhile id = [] from hrc]; rfl
      · intro ⟨h3, h2b⟩
        apply hh1
        refine ⟨h3, h2b, ?_⟩
        rw [show p.2.dropWhile id = [] from hrc]
        trivial
    | cons x xs =>
      cases x with
      | true => exact False.elim (hnot_true xs hrc)
      | false =>
        cases xs with
        | nil =>
          apply h00_case []
          · intro i
            rw [hr_split i, hrc]
            simp only [enc, List.map_cons, List.map_nil, List.append_nil]
            have h1 : (List.replicate b Symbol.s1 ++ [Symbol.s0, Symbol.s0]).getD i Symbol.s0 =
                (List.replicate b Symbol.s1 ++ [Symbol.s0]).getD i Symbol.s0 := by
              rw [append_s0_s0_getD, append_s0_getD]
            exact h1.symm
          · change f p = _; simp only [f]; rw [show p.2.dropWhile id = [false] from hrc]; rfl
          · intro ⟨h3, h2b⟩
            apply hh1
            refine ⟨h3, h2b, ?_⟩
            rw [show p.2.dropWhile id = [false] from hrc]
            trivial
        | cons y ys =>
          cases y with
          | false =>
            apply h00_case ys
            · intro i
              rw [hr_split i, hrc]
              simp only [enc, List.map_cons, List.append_assoc]
              rfl
            · change f p = _; simp only [f]; rw [show p.2.dropWhile id = false :: false :: ys from hrc]; rfl
            · intro ⟨h3, h2b⟩
              apply hh1
              refine ⟨h3, h2b, ?_⟩
              rw [show p.2.dropWhile id = false :: false :: ys from hrc]
              trivial
          | true =>
            cases ys with
            | nil =>
              dsimp only at hh2
              rw [show p.2.dropWhile id = [false, true] from hrc] at hh2
              exact False.elim hh2
            | cons z zs =>
              cases z with
              | false =>
                dsimp only at hh2
                rw [show p.2.dropWhile id = false :: true :: false :: zs from hrc] at hh2
                exact False.elim hh2
              | true =>
                have hfp : f p = (p.1 + 3, List.replicate b true ++ zs) := by
                  simp only [f]
                  rw [show p.2.dropWhile id = false :: true :: true :: zs from hrc]
                rw [hfp]
                have hbl := block_E1_011 p.1 b (enc zs)
                have ⟨c', hc', c'q, c'h, c'l, c'r⟩ :=
                  rec_step_congr (6 * b + 13) hq hh hl
                    (by intro i; rw [hr_split i, hrc]; simp only [enc, List.map_cons, List.append_assoc]; rfl)
                    hbl
                refine ⟨6 * b + 13, c', by omega, hc', c'q, c'h, c'l, ?_⟩
                intro i
                rw [c'r i]
                simp only [enc, List.map_append, map_replicate_true]
  have hreach : ∀ m : ℕ, ∃ s c, m ≤ s ∧ run s = some c ∧
      let p := Nat.rec (motive := fun _ => ℕ × List Bool) (3, []) (fun _ => f) m
      c.q = State.E ∧ c.h = Symbol.s1 ∧
      (∀ i, c.l.getD i Symbol.s0 = (List.replicate p.1 Symbol.s1).getD i Symbol.s0) ∧
      (∀ i, c.r.getD i Symbol.s0 = (enc p.2).getD i Symbol.s0) := by
    intro m
    induction m with
    | zero =>
      refine ⟨7, ⟨.E, [.s1, .s1, .s1], .s1, []⟩, by omega, rfl, rfl, rfl,
        fun _ => rfl, fun _ => rfl⟩
    | succ k ih =>
      have ⟨s, c, hms, hrun, hq, hh, hl, hr⟩ := ih
      have ⟨dk, c', hdk, hstep, c'q, c'h, c'l, c'r⟩ := hstep_sim k c hq hh hl hr
      refine ⟨s + dk, c', by omega, ?_, c'q, c'h, c'l, c'r⟩
      rw [run_add, hrun]
      exact hstep
  intro n hnone
  have ⟨s, c, hns, hrun, _, _, _, _⟩ := hreach n
  have hnone_s : run s = none := by
    have hs : s = n + (s - n) := by omega
    rw [hs]
    exact run_none_mono n (s - n) hnone
  rw [hnone_s] at hrun
  cases hrun

end OMA.R_bb6_collatz_like_R1
