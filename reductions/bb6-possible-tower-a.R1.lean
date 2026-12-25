import OMAStatements.S_bb6_possible_tower_a

-- Reduction bb6-possible-tower-a.R1 of A 6-state overflowing counter that may grow like a tower of powers (first machine)
-- Credit: @csjune
-- Proves a 7-state left-tape regular invariant (no internal 00 and odd lengths for all
-- non-leading 1-runs, together with a 1-bit right-head guard at F0). Under this invariant,
-- the halting state (C, s0) can never be reached internally: the unique entry into the
-- halting chain is the left-boundary trigger 0^inf 1 [E0], which in turn can only be
-- entered from 0^inf 1 0 1 [D0] (H1) or 0^inf 1 0 1 [E1] (H2). Both H1 and H2 are also
-- necessary for non-halting (each deterministically halts in 6 steps).

namespace OMA.R_bb6_possible_tower_a_R1

open OMA.S_bb6_possible_tower_a

/-- No D0 turnaround occurs at the left-boundary trigger 0^inf 1 0 1 [D0]. -/
def H1 : Prop :=
  ∀ (n : ℕ) (l r : List Symbol),
    run n = some ⟨.D, l, .s0, r⟩ →
      l.headD .s0 = .s1 → l.tail.headD .s0 = .s0 → l.tail.tail.headD .s0 = .s1 →
        ∃ x ∈ l.tail.tail.tail, x = .s1

/-- No E1 left-sweep crosses the left-boundary trigger 0^inf 1 0 1 [E1]. -/
def H2 : Prop :=
  ∀ (n : ℕ) (l r : List Symbol),
    run n = some ⟨.E, l, .s1, r⟩ →
      l.headD .s0 = .s1 → l.tail.headD .s0 = .s0 → l.tail.tail.headD .s0 = .s1 →
        ∃ x ∈ l.tail.tail.tail, x = .s1

theorem main : H1 → H2 → type_of% @OMA.S_bb6_possible_tower_a.main := by
  intro h1 h2
  let push : Nat → Symbol → Nat := fun s b =>
    match s, b with
    | 0, .s0 => 0 | 0, .s1 => 1
    | 1, .s0 => 4 | 1, .s1 => 2
    | 2, .s0 => 4 | 2, .s1 => 3
    | 3, .s0 => 4 | 3, .s1 => 2
    | 4, .s0 => 7 | 4, .s1 => 5
    | 5, .s0 => 4 | 5, .s1 => 6
    | 6, .s0 => 7 | 6, .s1 => 5
    | _, _ => 7
  let dfa : List Symbol → Nat := fun l => l.foldr (fun b s => push s b) 0
  let rIsOne : List Symbol → Bool := fun r =>
    match r.headD .s0 with
    | .s1 => true
    | .s0 => false
  let inv : State → Symbol → Bool → Nat → Bool := fun q h r1 s =>
    match q, h, s with
    | .A, _, 0 | .A, _, 1 | .A, _, 2 | .A, _, 3 | .A, _, 4 | .A, _, 6 => true
    | .B, .s0, 1 | .B, .s0, 2 | .B, .s0, 3 | .B, .s0, 5 => true
    | .B, .s1, 0 | .B, .s1, 1 | .B, .s1, 2 | .B, .s1, 3 | .B, .s1, 5 => true
    | .C, .s1, 0 | .C, .s1, 1 | .C, .s1, 2 | .C, .s1, 3 | .C, .s1, 4 | .C, .s1, 6 => true
    | .D, _, 0 | .D, _, 1 | .D, _, 2 | .D, _, 3 | .D, _, 5 => true
    | .E, .s0, 0 | .E, .s0, 2 | .E, .s0, 3 | .E, .s0, 5 => true
    | .E, .s1, 0 | .E, .s1, 1 | .E, .s1, 2 | .E, .s1, 3 | .E, .s1, 4 | .E, .s1, 5 | .E, .s1, 6 => true
    | .F, .s0, 0 => r1
    | .F, .s1, 1 | .F, .s1, 2 | .F, .s1, 3 | .F, .s1, 4 | .F, .s1, 6 => true
    | _, _, _ => false
  have h_dfa_split : ∀ l : List Symbol, push (dfa l.tail) (l.headD .s0) = dfa l := by
    intro l
    cases l with
    | nil => rfl
    | cons b tl => rfl
  have h_push_zero : ∀ (s : Nat) (b : Symbol), push s b = 0 → s = 0 ∧ b = .s0 := by
    intro s b h
    cases b <;> rcases s with _ | _ | _ | _ | _ | _ | _ | s <;>
      first | exact ⟨rfl, rfl⟩ | (cases h; done)
  have h_push_one : ∀ (s : Nat) (b : Symbol), push s b = 1 → s = 0 ∧ b = .s1 := by
    intro s b h
    cases b <;> rcases s with _ | _ | _ | _ | _ | _ | _ | s <;>
      first | exact ⟨rfl, rfl⟩ | (cases h; done)
  have h_dfa_zero : ∀ l : List Symbol, dfa l = 0 → ∀ x ∈ l, x = .s0 := by
    intro l
    induction l with
    | nil => intro _ x hx; cases hx
    | cons b tl ih =>
      intro h x hx
      have h0 := h_push_zero (dfa tl) b h
      cases hx with
      | head => exact h0.2
      | tail _ hmem => exact ih h0.1 x hmem
  have h_dfa_one : ∀ l : List Symbol, dfa l = 1 →
      l.headD .s0 = .s1 ∧ ∀ x ∈ l.tail, x = .s0 := by
    intro l h
    rw [← h_dfa_split l] at h
    have h1 := h_push_one (dfa l.tail) (l.headD .s0) h
    exact ⟨h1.2, h_dfa_zero l.tail h1.1⟩
  have h_right : ∀ (q : State) (h nh : Symbol) (r1 nr1 : Bool) (s : Nat),
      inv q h r1 s = true →
      ∀ (w : Symbol) (q' : State), table q h = some (w, true, q') →
      (r1 = true → nh = .s1) →
      inv q' nh nr1 (push s w) = true := by
    intro q h nh r1 nr1 s hinv w q' htab hr1
    cases q <;> cases h <;> cases htab <;> cases r1 <;> cases nh <;>
      rcases s with _ | _ | _ | _ | _ | _ | _ | s <;>
        first | rfl | (have h := hr1 rfl; cases h; done) | (cases hinv; done)
  have h_left : ∀ (q : State) (h b : Symbol) (r1 : Bool) (s : Nat),
      inv q h r1 (push s b) = true →
      ∀ (w : Symbol) (q' : State), table q h = some (w, false, q') →
      inv q' b (match w with | .s1 => true | .s0 => false) s = true ∨
        (q = .E ∧ h = .s1 ∧ b = .s0 ∧ s = 1) := by
    intro q h b r1 s hinv w q' htab
    cases q <;> cases h <;> cases htab <;> cases b <;>
      rcases s with _ | _ | _ | _ | _ | _ | _ | s <;>
        first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl, rfl, rfl⟩ | cases hinv
  have h_step_ok : ∀ (c : Cfg), inv c.q c.h (rIsOne c.r) (dfa c.l) = true →
      ∃ c' : Cfg, step c = some c' ∧
        (inv c'.q c'.h (rIsOne c'.r) (dfa c'.l) = true ∨
          (c.q = .E ∧ c.h = .s1 ∧ c.l.headD .s0 = .s0 ∧ dfa c.l.tail = 1)) := by
    intro ⟨q, l, h, r⟩ hinv
    cases htab : table q h with
    | none =>
      cases q <;> cases h <;> cases htab
      cases hinv
    | some act =>
      rcases act with ⟨w, dir, q'⟩
      cases dir with
      | true =>
        refine ⟨⟨q', w :: l, r.headD .s0, r.tail⟩, by simp [step, htab], Or.inl ?_⟩
        exact h_right q h (r.headD .s0) (rIsOne r) (rIsOne r.tail) (dfa l) hinv w q' htab
          (fun hr => by dsimp only [rIsOne] at hr; cases hh : r.headD .s0 <;> rw [hh] at hr <;> first | rfl | cases hr)
      | false =>
        refine ⟨⟨q', l.tail, l.headD .s0, w :: r⟩, by simp [step, htab], ?_⟩
        rw [← h_dfa_split l] at hinv
        exact h_left q h (l.headD .s0) (rIsOne r) (dfa l.tail) hinv w q' htab
  have h_inv : ∀ n : ℕ, ∃ c : Cfg, run n = some c ∧ inv c.q c.h (rIsOne c.r) (dfa c.l) = true := by
    intro n
    induction n with
    | zero => exact ⟨⟨.A, [], .s0, []⟩, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨c, hrun, hinv⟩ := ih
      obtain ⟨c', hstep, hnext⟩ := h_step_ok c hinv
      refine ⟨c', by simp [run, hrun, hstep], ?_⟩
      rcases hnext with hok | ⟨hq, hh, hl0, hl1⟩
      · exact hok
      · exfalso
        cases n with
        | zero =>
          simp [run] at hrun
          rw [← hrun] at hq
          cases hq
        | succ m =>
          cases hm : run m with
          | none =>
            simp [run, hm] at hrun
          | some c0 =>
            simp [run, hm] at hrun
            rcases c0 with ⟨q0, l0, h0, r0⟩
            rcases c with ⟨q, l, h, r⟩
            dsimp only at hq hh hl0 hl1
            subst hq; subst hh
            have hpred : (q0 = .D ∧ h0 = .s0 ∨ q0 = .E ∧ h0 = .s1) ∧
                l0.headD .s0 = .s1 ∧ l0.tail = l := by
              cases q0 <;> cases h0 <;>
                simp only [step, table, Option.some.injEq, Cfg.mk.injEq, reduceCtorEq, false_and] at hrun
              · exact ⟨Or.inl ⟨rfl, rfl⟩, hrun.2.2.1, hrun.2.1⟩
              · exact ⟨Or.inr ⟨rfl, rfl⟩, hrun.2.2.1, hrun.2.1⟩
            obtain ⟨hmode, hhead1, htail⟩ := hpred
            have htail0 : l0.tail.headD .s0 = .s0 := by rw [htail]; exact hl0
            have hrest := h_dfa_one l.tail hl1
            have htail1 : l0.tail.tail.headD .s0 = .s1 := by rw [htail]; exact hrest.1
            have hall0 : ∀ x ∈ l0.tail.tail.tail, x = .s0 := by rw [htail]; exact hrest.2
            rcases hmode with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · obtain ⟨x, hxmem, hx1⟩ := h1 m l0 r0 hm hhead1 htail0 htail1
              have hx0 := hall0 x hxmem
              rw [hx1] at hx0
              cases hx0
            · obtain ⟨x, hxmem, hx1⟩ := h2 m l0 r0 hm hhead1 htail0 htail1
              have hx0 := hall0 x hxmem
              rw [hx1] at hx0
              cases hx0
  intro n
  obtain ⟨c, hrun, _⟩ := h_inv n
  rw [hrun]
  intro h
  cases h

end OMA.R_bb6_possible_tower_a_R1
