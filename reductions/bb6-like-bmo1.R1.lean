import OMAStatements.S_bb6_like_bmo1

-- Reduction bb6-like-bmo1.R1 of A 6-state machine that resembles Beaver Olympiad problem 1
-- Credit: @csjune
-- Exact reduction of the 6-state Busy Beaver holdout 1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE
-- to reset-avoidance for its accelerated 2-counter arithmetic dynamical system.
-- Starting from the blank tape, 14 steps reach T(0, 0, 2), where T(a, b, c) encodes
-- 0^inf (10)^a [E1] (10)^b 1^c 0^inf. The 3-counter block rules accelerate to a 2-counter map g
-- on (a, c) starting at (0, 2), which halts iff c = 2*a + 3. Every halting state (a, 2*a + 3)
-- arises from an odd-c cascade starting at (0, 12*2^m - 2*m - 9) for m >= 1, partitioned into:
--   H1 (m = 2*k + 1, c0 = 1 mod 4): even-entry reset channel 24*4^k - 4*k - 11
--   H2 (m = 2*k + 2, c0 = 3 mod 4): odd-reset channel 48*4^k - 4*k - 13

namespace OMA.R_bb6_like_bmo1_R1

open OMA.S_bb6_like_bmo1

private lemma rec_add {α : Type} (f : α → α) (m n : ℕ) (x : α) :
    Nat.rec (motive := fun _ => α) x (fun _ => f) (m + n) =
    Nat.rec (motive := fun _ => α)
      (Nat.rec (motive := fun _ => α) x (fun _ => f) m) (fun _ => f) n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private lemma rec_succ_inner {α : Type} (f : α → α) (n : ℕ) (x : α) :
    Nat.rec (motive := fun _ => α) (f x) (fun _ => f) n =
    f (Nat.rec (motive := fun _ => α) x (fun _ => f) n) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg f ih

private lemma run_eq_rec (n : ℕ) :
    run n = Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.A, [], false, []⟩) (fun _ o => o.bind step) n := by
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

private lemma headD_allFalse (z : List Bool) (hz : ∀ x ∈ z, x = false) :
    z.headD false = false := by
  cases z with
  | nil => rfl
  | cons b bs =>
    simp only [List.headD_cons]
    exact hz b (by simp)

private lemma tail_allFalse (z : List Bool) (hz : ∀ x ∈ z, x = false) :
    ∀ x ∈ z.tail, x = false := by
  cases z with
  | nil => intro x hx; cases hx
  | cons b bs =>
    intro x hx
    exact hz x (List.mem_cons_of_mem b hx)

private lemma cons_false_allFalse (z : List Bool) (hz : ∀ x ∈ z, x = false) :
    ∀ x ∈ false :: z, x = false := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · rfl
  · exact hz x hx

private lemma sweep_A0 (b : ℕ) (l r : List Bool) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.A, l, false,
        Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) (2 * b) =
    some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (2 * b),
      false, r⟩ := by
  induction b generalizing l with
  | zero => rfl
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [hstep, rec_add]
    have h2 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.A, l, false,
          true :: false :: Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) k⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.A, true :: true :: l, false,
          Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) k⟩ := rfl
    change Nat.rec (motive := fun _ => Option Cfg)
        (Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.A, l, false,
            true :: false :: Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) k⟩)
          (fun _ o => o.bind step) 2)
        (fun _ o => o.bind step) (2 * k) = _
    rw [h2, ih (true :: true :: l)]
    congr 2
    have hiter : Nat.rec (motive := fun _ => List Bool) (true :: true :: l) (fun _ t => true :: t) (2 * k) =
        Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (2 + 2 * k) := by
      rw [rec_add]; rfl
    rw [hiter]

private lemma sweep_C1 (m : ℕ) (l r : List Bool) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.C, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) m, true, r⟩)
      (fun _ o => o.bind step) m =
    some ⟨.C, l, true, Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: t) m⟩ := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih =>
    have h1 : k + 1 = 1 + k := by omega
    refine Eq.trans (congrArg _ h1) ?_
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 1 k _) ?_
    have hs : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.C, true :: Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) k, true, r⟩)
        (fun _ o => o.bind step) 1 =
        some ⟨.C, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) k, true, true :: r⟩ := rfl
    change Nat.rec (motive := fun _ => Option Cfg)
        (Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.C, true :: Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) k, true, r⟩)
          (fun _ o => o.bind step) 1)
        (fun _ o => o.bind step) k = _
    rw [hs, ih (true :: r)]
    congr 2
    exact rec_succ_inner (fun t => true :: t) k r

private lemma sweep_E1 (m : ℕ) (l r : List Bool) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (2 * m), true, r⟩)
      (fun _ o => o.bind step) (2 * m) =
    some ⟨.E, l, true,
      Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) m⟩ := by
  induction m generalizing r with
  | zero => rfl
  | succ k ih =>
    have h2m : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [h2m, rec_add]
    have hl : Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (2 + 2 * k) =
        true :: true :: Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (2 * k) := by
      have hs : 2 + 2 * k = (2 * k + 1) + 1 := by omega
      rw [hs]
    rw [hl]
    have hs : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, true :: true :: Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (2 * k),
          true, r⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.E, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (2 * k),
          true, true :: false :: r⟩ := rfl
    rw [hs, ih (true :: false :: r)]
    congr 2
    exact rec_succ_inner (fun t => true :: false :: t) k r

private lemma sweep_E0 (m : ℕ) (l r : List Bool) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, l, false,
        Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) m⟩)
      (fun _ o => o.bind step) (2 * m) =
    some ⟨.E, Nat.rec (motive := fun _ => List Bool) l (fun _ t => false :: true :: t) m,
      false, r⟩ := by
  induction m generalizing l with
  | zero => rfl
  | succ k ih =>
    have h2m : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [h2m, rec_add]
    have hs : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, l, false,
          true :: false :: Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) k⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.E, false :: true :: l, false,
          Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) k⟩ := rfl
    change Nat.rec (motive := fun _ => Option Cfg)
        (Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.E, l, false,
            true :: false :: Nat.rec (motive := fun _ => List Bool) r (fun _ t => true :: false :: t) k⟩)
          (fun _ o => o.bind step) 2)
        (fun _ o => o.bind step) (2 * k) = _
    rw [hs, ih (false :: true :: l)]
    congr 2
    exact rec_succ_inner (fun t => false :: true :: t) k l

private lemma rec_bind_2 (o : Option Cfg) :
    Nat.rec (motive := fun _ => Option Cfg) o (fun _ x => x.bind step) 2 =
    (o.bind step).bind step := rfl

private lemma rec_bind_4 (o : Option Cfg) :
    Nat.rec (motive := fun _ => Option Cfg) o (fun _ x => x.bind step) 4 =
    (((o.bind step).bind step).bind step).bind step := rfl

private lemma finish_A0_zero (m : ℕ) (l zR : List Bool)
    (hl : l.headD false = false) (hzR : ∀ x ∈ zR, x = false) :
    Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1), false, zR⟩)
      (fun _ o => o.bind step) (m + 7) =
    some ⟨.E, false :: l.tail, true,
      Nat.rec (motive := fun _ => List Bool) (false :: zR.tail) (fun _ t => true :: t) (m + 1)⟩ := by
  have hhead := headD_allFalse zR hzR
  have hsp : m + 7 = (2 + (m + 1)) + 4 := by omega
  rw [hsp]
  refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) (2 + (m + 1)) 4 _) ?_
  have h1 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1), false, zR⟩)
      (fun _ o => o.bind step) (2 + (m + 1)) =
      some ⟨.C, l, true,
        Nat.rec (motive := fun _ => List Bool) (false :: zR.tail) (fun _ t => true :: t) (m + 1)⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 2 (m + 1) _) ?_
    have h1a : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1), false, zR⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.C, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1),
          true, false :: zR.tail⟩ := by
      rw [rec_bind_2]
      simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons, hhead]
    rw [h1a]
    exact sweep_C1 (m + 1) l (false :: zR.tail)
  rw [h1, rec_bind_4]
  simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons, hl]

private lemma finish_A0_small (m c : ℕ) (hc : c < 3) (l zR : List Bool)
    (hl : l.headD false = false) (hzR : ∀ x ∈ zR, x = false) :
    ∃ k zR', 1 ≤ k ∧ (∀ x ∈ zR', x = false) ∧
      Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1), false,
          Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩)
        (fun _ o => o.bind step) k =
      some ⟨.E, false :: l.tail, true,
        Nat.rec (motive := fun _ => List Bool) zR' (fun _ t => true :: t) (m + 1 + 2 * c)⟩ := by
  have hhead := headD_allFalse zR hzR
  have htail := tail_allFalse zR hzR
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
  · refine ⟨m + 7, false :: zR.tail, by omega, cons_false_allFalse _ htail, ?_⟩
    have h0 : m + 1 + 2 * 0 = m + 1 := by omega
    rw [h0]
    exact finish_A0_zero m l zR hl hzR
  · refine ⟨m + 11, false :: zR.tail.tail, by omega,
        cons_false_allFalse _ (tail_allFalse _ htail), ?_⟩
    have hsp : m + 11 = 2 + ((m + 2) + 7) := by omega
    rw [hsp]
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 2 ((m + 2) + 7) _) ?_
    have h1 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1),
          false, true :: zR⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) ((m + 2) + 1),
          false, zR.tail⟩ := by
      rw [rec_bind_2]
      simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons, hhead]
    change Nat.rec (motive := fun _ => Option Cfg)
      (Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1),
          false, true :: zR⟩)
        (fun _ o => o.bind step) 2)
      (fun _ o => o.bind step) ((m + 2) + 7) = _
    rw [h1, finish_A0_zero (m + 2) l zR.tail hl htail]
  · refine ⟨m + 15, false :: zR.tail.tail.tail, by omega,
        cons_false_allFalse _ (tail_allFalse _ (tail_allFalse _ htail)), ?_⟩
    have hhead2 := headD_allFalse zR.tail htail
    have htail2 := tail_allFalse zR.tail htail
    have hsp : m + 15 = 4 + ((m + 4) + 7) := by omega
    rw [hsp]
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 4 ((m + 4) + 7) _) ?_
    have h1 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1),
          false, true :: true :: zR⟩)
        (fun _ o => o.bind step) 4 =
        some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) ((m + 4) + 1),
          false, zR.tail.tail⟩ := by
      rw [rec_bind_4]
      simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons, hhead, hhead2]
    change Nat.rec (motive := fun _ => Option Cfg)
      (Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.A, Nat.rec (motive := fun _ => List Bool) l (fun _ t => true :: t) (m + 1),
          false, true :: true :: zR⟩)
        (fun _ o => o.bind step) 4)
      (fun _ o => o.bind step) ((m + 4) + 7) = _
    rw [h1, finish_A0_zero (m + 4) l zR.tail.tail hl htail2]

private lemma block_T_zero_small (b c : ℕ) (hc : c < 3) (zL zR : List Bool)
    (hzL : ∀ x ∈ zL, x = false) (hzR : ∀ x ∈ zR, x = false) :
    ∃ k zL' zR', 1 ≤ k ∧ (∀ x ∈ zL', x = false) ∧ (∀ x ∈ zR', x = false) ∧
      Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, zL, true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) k =
      some ⟨.E, zL', true,
        Nat.rec (motive := fun _ => List Bool) zR' (fun _ t => true :: t) (2 * b + 2 * c + 1)⟩ := by
  have hheadL := headD_allFalse zL hzL
  have htailL := tail_allFalse zL hzL
  have hpre : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, zL, true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
          (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) (2 + 2 * b) =
      some ⟨.A, Nat.rec (motive := fun _ => List Bool) zL.tail (fun _ t => true :: t) (2 * b + 1),
        false, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩ := by
    rw [rec_add _ 2 (2 * b)]
    have h2 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, zL, true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.A, true :: zL.tail, false,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
            (fun _ t => true :: false :: t) b⟩ := by
      rw [rec_bind_2]
      simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons, hheadL]
    rw [h2, sweep_A0]
    congr 2
    rw [show 2 * b + 1 = 1 + 2 * b by omega, rec_add]
    rfl
  obtain ⟨k, zR', hk, hzR', hfin⟩ :=
    finish_A0_small (2 * b) c hc zL.tail zR (headD_allFalse _ htailL) hzR
  refine ⟨(2 + 2 * b) + k, false :: zL.tail.tail, zR', by omega,
    cons_false_allFalse _ (tail_allFalse _ htailL), hzR', ?_⟩
  rw [rec_add, hpre]
  have heq : 2 * b + 1 + 2 * c = 2 * b + 2 * c + 1 := by omega
  rw [← heq]
  exact hfin

private lemma block_T_zero_ge4 (b c : ℕ) (zL zR : List Bool)
    (hzL : ∀ x ∈ zL, x = false) (hzR : ∀ x ∈ zR, x = false) :
    ∃ k zL' zR', 1 ≤ k ∧ (∀ x ∈ zL', x = false) ∧ (∀ x ∈ zR', x = false) ∧
      Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, zL, true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4))
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) k =
      some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL' (fun _ t => false :: true :: t) (b + 3),
        true, Nat.rec (motive := fun _ => List Bool) zR' (fun _ t => true :: t) c⟩ := by
  have hheadL := headD_allFalse zL hzL
  have htailL := tail_allFalse zL hzL
  have hheadL2 := headD_allFalse zL.tail htailL
  have htailL2 := tail_allFalse zL.tail htailL
  refine ⟨6 * b + 16, zL.tail.tail, zR, by omega, htailL2, hzR, ?_⟩
  have hsp : 6 * b + 16 =
      ((((2 + 2 * b) + 4) + 2 * (b + 1)) + (2 + 2 * (b + 2))) + 2 := by omega
  rw [hsp]
  refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step)
    ((((2 + 2 * b) + 4) + 2 * (b + 1)) + (2 + 2 * (b + 2))) 2 _) ?_
  have hs1 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, zL, true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4))
          (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) (2 + 2 * b) =
      some ⟨.A, Nat.rec (motive := fun _ => List Bool) (true :: zL.tail) (fun _ t => true :: t) (2 * b),
        false, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4)⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 2 (2 * b) _) ?_
    have h1 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, zL, true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4))
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.A, true :: zL.tail, false,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4))
            (fun _ t => true :: false :: t) b⟩ := by
      rw [rec_bind_2]
      simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons, hheadL]
    rw [h1]
    exact sweep_A0 b (true :: zL.tail) _
  have hs2 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, zL, true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4))
          (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) ((2 + 2 * b) + 4) =
      some ⟨.E, Nat.rec (motive := fun _ => List Bool) (true :: zL.tail) (fun _ t => true :: t) (2 * (b + 1)),
        true, true :: true ::
          Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) (2 + 2 * b) 4 _) ?_
    rw [hs1]
    have hr4 : Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4) =
        true :: true :: true :: true ::
          Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c := rfl
    rw [hr4]
    have hll : true :: true ::
        Nat.rec (motive := fun _ => List Bool) (true :: zL.tail) (fun _ t => true :: t) (2 * b) =
        Nat.rec (motive := fun _ => List Bool) (true :: zL.tail) (fun _ t => true :: t) (2 * (b + 1)) := by
      rw [show 2 * (b + 1) = (2 * b + 1) + 1 by omega]
    rw [rec_bind_4]
    simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons]
    rw [hll]
  have hs3 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, zL, true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4))
          (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) (((2 + 2 * b) + 4) + 2 * (b + 1)) =
      some ⟨.E, true :: zL.tail, true,
        Nat.rec (motive := fun _ => List Bool)
          (true :: true :: Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
          (fun _ t => true :: false :: t) (b + 1)⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) ((2 + 2 * b) + 4) (2 * (b + 1)) _) ?_
    rw [hs2]
    exact sweep_E1 (b + 1) (true :: zL.tail) _
  have hs4 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, zL, true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 4))
          (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) ((((2 + 2 * b) + 4) + 2 * (b + 1)) + (2 + 2 * (b + 2))) =
      some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL.tail.tail (fun _ t => false :: true :: t) (b + 2),
        false, true :: true :: Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) (((2 + 2 * b) + 4) + 2 * (b + 1)) (2 + 2 * (b + 2)) _) ?_
    rw [hs3]
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 2 (2 * (b + 2)) _) ?_
    have h3 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, true :: zL.tail, true,
          Nat.rec (motive := fun _ => List Bool)
            (true :: true :: Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
            (fun _ t => true :: false :: t) (b + 1)⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.E, zL.tail.tail, false,
          Nat.rec (motive := fun _ => List Bool)
            (true :: true :: Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
            (fun _ t => true :: false :: t) (b + 2)⟩ := by
      rw [show b + 2 = (b + 1) + 1 by omega, rec_bind_2]
      simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons, hheadL2]
    rw [h3]
    exact sweep_E0 (b + 2) zL.tail.tail _
  rw [hs4, show b + 3 = (b + 2) + 1 by omega]
  rfl

private lemma block_T_succ_small (a b c : ℕ) (hc : c < 3) (zL zR : List Bool)
    (hzL : ∀ x ∈ zL, x = false) (hzR : ∀ x ∈ zR, x = false) :
    ∃ k zL' zR', 1 ≤ k ∧ (∀ x ∈ zL', x = false) ∧ (∀ x ∈ zR', x = false) ∧
      Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a + 1),
          true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) k =
      some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL' (fun _ t => false :: true :: t) a,
        true, Nat.rec (motive := fun _ => List Bool) zR' (fun _ t => true :: t) (2 * b + 2 * c + 2)⟩ := by
  have hpre : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a + 1),
        true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
          (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) (2 + 2 * b) =
      some ⟨.A,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a)
          (fun _ t => true :: t) (2 * b + 2),
        false, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩ := by
    rw [rec_add]
    have h2 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, false :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
          true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.A, true :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
          false,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
            (fun _ t => true :: false :: t) b⟩ := rfl
    change Nat.rec (motive := fun _ => Option Cfg)
        (Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.E, false :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
            true,
            Nat.rec (motive := fun _ => List Bool)
              (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c)
              (fun _ t => true :: false :: t) b⟩)
          (fun _ o => o.bind step) 2)
        (fun _ o => o.bind step) (2 * b) = _
    rw [h2, sweep_A0]
    congr 2
    rw [show 2 * b + 2 = 2 + 2 * b by omega, rec_add]
    rfl
  cases a with
  | zero =>
    obtain ⟨k, zR', hk, hzR', hfin⟩ :=
      finish_A0_small (2 * b + 1) c hc zL zR (headD_allFalse _ hzL) hzR
    refine ⟨(2 + 2 * b) + k, false :: zL.tail, zR', by omega,
      cons_false_allFalse _ (tail_allFalse _ hzL), hzR', ?_⟩
    rw [rec_add, hpre]
    have heq : 2 * b + 1 + 1 + 2 * c = 2 * b + 2 * c + 2 := by omega
    rw [← heq]
    exact hfin
  | succ a' =>
    have hhl : (Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a' + 1)).headD false = false := rfl
    have htl : false :: (Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a' + 1)).tail =
        Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a' + 1) := rfl
    obtain ⟨k, zR', hk, hzR', hfin⟩ :=
      finish_A0_small (2 * b + 1) c hc
        (Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a' + 1)) zR hhl hzR
    refine ⟨(2 + 2 * b) + k, zL, zR', by omega, hzL, hzR', ?_⟩
    rw [rec_add, hpre]
    have heq : 2 * b + 1 + 1 + 2 * c = 2 * b + 2 * c + 2 := by omega
    rw [← heq, ← htl]
    exact hfin

private lemma block_T_succ_ge3 (a b c : ℕ) (zL zR : List Bool)
    (hzL : ∀ x ∈ zL, x = false) (hzR : ∀ x ∈ zR, x = false) :
    ∃ k zL' zR', 1 ≤ k ∧ (∀ x ∈ zL', x = false) ∧ (∀ x ∈ zR', x = false) ∧
      Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a + 1),
          true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 3))
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) k =
      some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL' (fun _ t => false :: true :: t) a,
        true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR' (fun _ t => true :: t) (c + 1))
          (fun _ t => true :: false :: t) (b + 2)⟩ := by
  refine ⟨4 * b + 10, zL, zR, by omega, hzL, hzR, ?_⟩
  have hsp : 4 * b + 10 = ((2 + 2 * b) + 4) + 2 * (b + 2) := by omega
  rw [hsp]
  refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) ((2 + 2 * b) + 4) (2 * (b + 2)) _) ?_
  have hs1 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a + 1),
        true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 3))
          (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) (2 + 2 * b) =
      some ⟨.A,
        Nat.rec (motive := fun _ => List Bool)
          (true :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a)
          (fun _ t => true :: t) (2 * b),
        false, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 3)⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) 2 (2 * b) _) ?_
    have h1 : Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, false :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
          true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 3))
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) 2 =
        some ⟨.A, true :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
          false,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 3))
            (fun _ t => true :: false :: t) b⟩ := rfl
    change Nat.rec (motive := fun _ => Option Cfg)
        (Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.E, false :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
            true,
            Nat.rec (motive := fun _ => List Bool)
              (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 3))
              (fun _ t => true :: false :: t) b⟩)
          (fun _ o => o.bind step) 2)
        (fun _ o => o.bind step) (2 * b) = _
    rw [h1]
    exact sweep_A0 b _ _
  have hs2 : Nat.rec (motive := fun _ => Option Cfg)
      (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a + 1),
        true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 3))
          (fun _ t => true :: false :: t) b⟩)
      (fun _ o => o.bind step) ((2 + 2 * b) + 4) =
      some ⟨.E,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a)
          (fun _ t => true :: t) (2 * (b + 2)),
        true, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 1)⟩ := by
    refine Eq.trans (rec_add (fun o : Option Cfg => o.bind step) (2 + 2 * b) 4 _) ?_
    rw [hs1]
    have hr3 : Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 3) =
        true :: true :: true :: Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c := rfl
    rw [hr3]
    have hll : true :: true ::
        Nat.rec (motive := fun _ => List Bool)
          (true :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a)
          (fun _ t => true :: t) (2 * b) =
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a)
          (fun _ t => true :: t) (2 * (b + 2)) := by
      have hsub : Nat.rec (motive := fun _ => List Bool)
          (true :: true :: Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a)
          (fun _ t => true :: t) (2 * b) =
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a)
            (fun _ t => true :: t) (2 * b + 2) := by
        rw [show 2 * b + 2 = 2 + 2 * b by omega, rec_add]; rfl
      rw [hsub, show 2 * (b + 2) = ((2 * b + 2) + 1) + 1 by omega]
    rw [rec_bind_4]
    simp only [step, table, Option.bind_some, List.headD_cons, List.tail_cons]
    rw [hll]
  rw [hs2]
  exact sweep_E1 (b + 2) _ _

private lemma accel_chain (t a b c : ℕ) (zL zR : List Bool)
    (hzL : ∀ x ∈ zL, x = false) (hzR : ∀ x ∈ zR, x = false) :
    ∃ k zL' zR', (∀ x ∈ zL', x = false) ∧ (∀ x ∈ zR', x = false) ∧
      Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) (a + t),
          true,
          Nat.rec (motive := fun _ => List Bool)
            (Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) (c + 2 * t + 1))
            (fun _ t => true :: false :: t) b⟩)
        (fun _ o => o.bind step) k =
      some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL' (fun _ t => false :: true :: t) a,
        true,
        Nat.rec (motive := fun _ => List Bool)
          (Nat.rec (motive := fun _ => List Bool) zR' (fun _ t => true :: t) (c + 1))
          (fun _ t => true :: false :: t) (b + 2 * t)⟩ := by
  induction t generalizing b zL zR with
  | zero =>
    exact ⟨0, zL, zR, hzL, hzR, rfl⟩
  | succ t' ih =>
    have ha : a + (t' + 1) = (a + t') + 1 := by omega
    have hc : c + 2 * (t' + 1) + 1 = (c + 2 * t') + 3 := by omega
    rw [ha, hc]
    obtain ⟨k1, zL1, zR1, _, hzL1, hzR1, h1⟩ :=
      block_T_succ_ge3 (a + t') b (c + 2 * t') zL zR hzL hzR
    obtain ⟨k2, zL2, zR2, hzL2, hzR2, h2⟩ := ih (b + 2) zL1 zR1 hzL1 hzR1
    refine ⟨k1 + k2, zL2, zR2, hzL2, hzR2, ?_⟩
    rw [rec_add, h1]
    have hb : b + 2 + 2 * t' = b + 2 * (t' + 1) := by omega
    rw [← hb]
    exact h2

private lemma block_2c_step (a c : ℕ) (hnh : c ≠ 2 * a + 3) (zL zR : List Bool)
    (hzL : ∀ x ∈ zL, x = false) (hzR : ∀ x ∈ zR, x = false) :
    ∃ k zL' zR', 1 ≤ k ∧ (∀ x ∈ zL', x = false) ∧ (∀ x ∈ zR', x = false) ∧
      let p : ℕ × ℕ :=
        if 0 < a ∧ c ≤ 2 * a then (a - 1 - (c - 1) / 2, 2 * c + 2)
        else if c ≤ 2 * a + 2 then (0, 2 * c + 1)
        else if c = 2 * a + 3 then (a, c)
        else (2 * a + 3, c - 2 * a - 4)
      Nat.rec (motive := fun _ => Option Cfg)
        (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
          true, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩)
        (fun _ o => o.bind step) k =
      some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL' (fun _ t => false :: true :: t) p.1,
        true, Nat.rec (motive := fun _ => List Bool) zR' (fun _ t => true :: t) p.2⟩ := by
  by_cases h1 : 0 < a ∧ c ≤ 2 * a
  · by_cases hc0 : c = 0
    · subst hc0
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨k, zL', zR', hk, hzL', hzR', hstep⟩ :=
        block_T_succ_small a' 0 0 (by omega) zL zR hzL hzR
      refine ⟨k, zL', zR', hk, hzL', hzR', ?_⟩
      dsimp only
      simp only [if_pos h1]
      have ha1 : a' + 1 - 1 - (0 - 1) / 2 = a' := by omega
      rw [ha1]
      exact hstep
    · let t := (c - 1) / 2
      let r := c - 2 * t
      have ha_eq : a = (a - 1 - t + 1) + t := by omega
      have hc_eq : c = (r - 1) + 2 * t + 1 := by omega
      obtain ⟨k1, zL1, zR1, hzL1, hzR1, hch⟩ :=
        accel_chain t (a - 1 - t + 1) 0 (r - 1) zL zR hzL hzR
      obtain ⟨k2, zL2, zR2, hk2, hzL2, hzR2, hsm⟩ :=
        block_T_succ_small (a - 1 - t) (2 * t) r (by omega) zL1 zR1 hzL1 hzR1
      refine ⟨k1 + k2, zL2, zR2, by omega, hzL2, hzR2, ?_⟩
      dsimp only
      simp only [if_pos h1]
      rw [rec_add]
      have hch' : Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
            true, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩)
          (fun _ o => o.bind step) k1 =
          some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL1 (fun _ t => false :: true :: t) (a - 1 - t + 1),
            true,
            Nat.rec (motive := fun _ => List Bool)
              (Nat.rec (motive := fun _ => List Bool) zR1 (fun _ t => true :: t) r)
              (fun _ t => true :: false :: t) (2 * t)⟩ := by
        have hrr : r - 1 + 1 = r := by omega
        rw [Nat.zero_add, hrr, ← ha_eq, ← hc_eq] at hch
        exact hch
      rw [hch']
      have hc2 : 2 * (2 * t) + 2 * r + 2 = 2 * c + 2 := by omega
      rw [hc2] at hsm
      exact hsm
  · by_cases h2 : c ≤ 2 * a + 2
    · by_cases ha0 : a = 0
      · subst ha0
        obtain ⟨k, zL', zR', hk, hzL', hzR', hstep⟩ :=
          block_T_zero_small 0 c (by omega) zL zR hzL hzR
        refine ⟨k, zL', zR', hk, hzL', hzR', ?_⟩
        dsimp only
        simp only [if_neg h1, if_pos h2]
        have hc1 : 2 * 0 + 2 * c + 1 = 2 * c + 1 := by omega
        rw [hc1] at hstep
        exact hstep
      · let r := c - 2 * a
        have hc_eq : c = (r - 1) + 2 * a + 1 := by omega
        obtain ⟨k1, zL1, zR1, hzL1, hzR1, hch⟩ :=
          accel_chain a 0 0 (r - 1) zL zR hzL hzR
        obtain ⟨k2, zL2, zR2, hk2, hzL2, hzR2, hsm⟩ :=
          block_T_zero_small (2 * a) r (by omega) zL1 zR1 hzL1 hzR1
        refine ⟨k1 + k2, zL2, zR2, by omega, hzL2, hzR2, ?_⟩
        dsimp only
        simp only [if_neg h1, if_pos h2]
        rw [rec_add]
        have hch' : Nat.rec (motive := fun _ => Option Cfg)
            (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
              true, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩)
            (fun _ o => o.bind step) k1 =
            some ⟨.E, zL1, true,
              Nat.rec (motive := fun _ => List Bool)
                (Nat.rec (motive := fun _ => List Bool) zR1 (fun _ t => true :: t) r)
                (fun _ t => true :: false :: t) (2 * a)⟩ := by
          have hrr : r - 1 + 1 = r := by omega
          rw [Nat.zero_add, Nat.zero_add, hrr] at hch
          rw [hc_eq]
          exact hch
        rw [hch']
        have hc2 : 2 * (2 * a) + 2 * r + 1 = 2 * c + 1 := by omega
        rw [hc2] at hsm
        exact hsm
    · let r := c - 2 * a - 4
      have hc_eq : c = (r + 3) + 2 * a + 1 := by omega
      obtain ⟨k1, zL1, zR1, hzL1, hzR1, hch⟩ :=
        accel_chain a 0 0 (r + 3) zL zR hzL hzR
      obtain ⟨k2, zL2, zR2, hk2, hzL2, hzR2, hg4⟩ :=
        block_T_zero_ge4 (2 * a) r zL1 zR1 hzL1 hzR1
      refine ⟨k1 + k2, zL2, zR2, by omega, hzL2, hzR2, ?_⟩
      dsimp only
      simp only [if_neg h1, if_neg h2, if_neg hnh]
      rw [rec_add]
      have hch' : Nat.rec (motive := fun _ => Option Cfg)
          (some ⟨.E, Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t) a,
            true, Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t) c⟩)
          (fun _ o => o.bind step) k1 =
          some ⟨.E, zL1, true,
            Nat.rec (motive := fun _ => List Bool)
              (Nat.rec (motive := fun _ => List Bool) zR1 (fun _ t => true :: t) (r + 4))
              (fun _ t => true :: false :: t) (2 * a)⟩ := by
        have hrr : r + 3 + 1 = r + 4 := by omega
        rw [Nat.zero_add, Nat.zero_add, hrr] at hch
        rw [hc_eq]
        exact hch
      rw [hch']
      exact hg4

private lemma pow2_two_mul (k : ℕ) : 2 ^ (2 * k) = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    omega

private lemma odd_cascade_step (pa pc d c0 m : ℕ)
    (hd : pc = 2 * pa + 4 + d)
    (ha : pa + 3 = 3 * 2 ^ m)
    (hc : c0 + 2 * m + 6 = pc + 6 * 2 ^ m) :
    (2 * pa + 3) + 3 = 3 * 2 ^ (m + 1) ∧
    c0 + 2 * (m + 1) + 6 = d + 6 * 2 ^ (m + 1) := by
  rw [Nat.pow_succ]
  omega

private lemma odd_cascade_halt (pa d c0 m : ℕ)
    (hhalt : d = 2 * (2 * pa + 3) + 3)
    (ha : (2 * pa + 3) + 3 = 3 * 2 ^ m)
    (hc : c0 + 2 * m + 6 = d + 6 * 2 ^ m) :
    1 ≤ m ∧ c0 + 2 * m + 9 = 12 * 2 ^ m := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    simp at ha
  exact ⟨hm, by omega⟩

private lemma ge4_of_branch (a c : ℕ) (hb2 : ¬ c ≤ 2 * a + 2) (hnh : c ≠ 2 * a + 3) :
    ∃ d : ℕ, c = 2 * a + 4 + d ∧ c - 2 * a - 4 = d :=
  ⟨c - (2 * a + 4), by omega, by omega⟩

/-- The 2-counter orbit avoids the even-entry halting reset channel 24*4^k - 4*k - 11. -/
def H1 : Prop :=
  ∀ n k : ℕ,
    Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ p =>
      if 0 < p.1 ∧ p.2 ≤ 2 * p.1 then (p.1 - 1 - (p.2 - 1) / 2, 2 * p.2 + 2)
      else if p.2 ≤ 2 * p.1 + 2 then (0, 2 * p.2 + 1)
      else if p.2 = 2 * p.1 + 3 then p
      else (2 * p.1 + 3, p.2 - 2 * p.1 - 4)) n ≠
    (0, 24 * 4 ^ k - 4 * k - 11)

/-- The 2-counter orbit avoids the odd-reset halting channel 48*4^k - 4*k - 13. -/
def H2 : Prop :=
  ∀ n k : ℕ,
    Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ p =>
      if 0 < p.1 ∧ p.2 ≤ 2 * p.1 then (p.1 - 1 - (p.2 - 1) / 2, 2 * p.2 + 2)
      else if p.2 ≤ 2 * p.1 + 2 then (0, 2 * p.2 + 1)
      else if p.2 = 2 * p.1 + 3 then p
      else (2 * p.1 + 3, p.2 - 2 * p.1 - 4)) n ≠
    (0, 48 * 4 ^ k - 4 * k - 13)

theorem main : H1 → H2 → type_of% @OMA.S_bb6_like_bmo1.main := by
  intro h1 h2
  let g : ℕ × ℕ → ℕ × ℕ := fun p =>
    if 0 < p.1 ∧ p.2 ≤ 2 * p.1 then (p.1 - 1 - (p.2 - 1) / 2, 2 * p.2 + 2)
    else if p.2 ≤ 2 * p.1 + 2 then (0, 2 * p.2 + 1)
    else if p.2 = 2 * p.1 + 3 then p
    else (2 * p.1 + 3, p.2 - 2 * p.1 - 4)
  have hinv : ∀ n : ℕ,
      let p := Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) n
      (p.1 = 0 → p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.2 ≠ 3) ∧
      p.2 ≠ 2 * p.1 + 3 ∧
      (p.2 % 2 = 1 →
        ∃ j c0 m : ℕ,
          Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) j = (0, c0) ∧
          p.1 + 3 = 3 * 2 ^ m ∧
          c0 + 2 * m + 6 = p.2 + 6 * 2 ^ m) := by
    intro n
    induction n with
    | zero =>
      change (0 = 0 → 2 ≠ 0 ∧ 2 ≠ 1 ∧ 2 ≠ 3) ∧ 2 ≠ 2 * 0 + 3 ∧ (2 % 2 = 1 → _)
      refine ⟨by intro _; omega, by omega, by intro h; omega⟩
    | succ k ih =>
      rcases ih with ⟨ih0, ihnh, ihodd⟩
      set p := Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) k with hp
      dsimp only
      rw [← hp]
      by_cases hb1 : 0 < p.1 ∧ p.2 ≤ 2 * p.1
      · have hgp : g p = (p.1 - 1 - (p.2 - 1) / 2, 2 * p.2 + 2) := by
          simp only [g, if_pos hb1]
        rw [hgp]
        refine ⟨by intro _; omega, by omega, by intro h; omega⟩
      · by_cases hb2 : p.2 ≤ 2 * p.1 + 2
        · have hgp : g p = (0, 2 * p.2 + 1) := by
            simp only [g, if_neg hb1, if_pos hb2]
          have hp2 : 2 ≤ p.2 := by
            by_cases ha0 : p.1 = 0
            · have := ih0 ha0; omega
            · omega
          rw [hgp]
          refine ⟨by intro _; omega, by omega, ?_⟩
          intro _
          refine ⟨k + 1, 2 * p.2 + 1, 0, ?_, by simp, by simp⟩
          change g (Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) k) = (0, 2 * p.2 + 1)
          rw [← hp, hgp]
        · have hgp : g p = (2 * p.1 + 3, p.2 - 2 * p.1 - 4) := by
            simp only [g, if_neg hb1, if_neg hb2, if_neg ihnh]
          obtain ⟨d, hd, hsub⟩ := ge4_of_branch p.1 p.2 hb2 ihnh
          clear hb1 hb2 ih0 ihnh
          rw [hgp, hsub]
          have hodd_step :
              d % 2 = 1 →
                ∃ j c0 m : ℕ,
                  Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) j = (0, c0) ∧
                  (2 * p.1 + 3) + 3 = 3 * 2 ^ m ∧
                  c0 + 2 * m + 6 = d + 6 * 2 ^ m := by
            intro hmod
            have hmodp : p.2 % 2 = 1 := by rw [hd]; omega
            obtain ⟨j, c0, m, hj, ha_eq, hc_eq⟩ := ihodd hmodp
            obtain ⟨ha', hc'⟩ := odd_cascade_step p.1 p.2 d c0 m hd ha_eq hc_eq
            exact ⟨j, c0, m + 1, hj, ha', hc'⟩
          refine ⟨(by intro h; cases h), ?_, hodd_step⟩
          intro hhalt
          dsimp only at hhalt
          have hmod : d % 2 = 1 := by rw [hhalt]; omega
          obtain ⟨j, c0, m, hj, ha_eq, hc_eq⟩ := hodd_step hmod
          obtain ⟨hmpos, hlin⟩ := odd_cascade_halt p.1 d c0 m hhalt ha_eq hc_eq
          clear ihodd hodd_step hgp hd hsub hmod ha_eq hc_eq hhalt hp
          by_cases hmpar : m % 2 = 1
          · let q := m / 2
            have hm_eq : m = 2 * q + 1 := by omega
            have hpow : 2 ^ m = 2 * 4 ^ q := by
              rw [hm_eq, Nat.pow_succ, pow2_two_mul]; omega
            have hc0_eq : c0 = 24 * 4 ^ q - 4 * q - 11 := by omega
            rw [hc0_eq] at hj
            exact h1 j q hj
          · let q := m / 2 - 1
            have hm_eq : m = 2 * q + 2 := by omega
            have hpow : 2 ^ m = 4 * 4 ^ q := by
              rw [hm_eq, Nat.pow_succ, Nat.pow_succ, pow2_two_mul]; omega
            have hc0_eq : c0 = 48 * 4 ^ q - 4 * q - 13 := by omega
            rw [hc0_eq] at hj
            exact h2 j q hj
  have hnh : ∀ n : ℕ,
      (Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) n).2 ≠
      2 * (Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) n).1 + 3 :=
    fun n => (hinv n).2.1
  have hreach : ∀ m : ℕ, ∃ s zL zR, m ≤ s ∧ (∀ x ∈ zL, x = false) ∧ (∀ x ∈ zR, x = false) ∧
      run s = some ⟨.E,
        Nat.rec (motive := fun _ => List Bool) zL (fun _ t => false :: true :: t)
          (Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) m).1,
        true,
        Nat.rec (motive := fun _ => List Bool) zR (fun _ t => true :: t)
          (Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) m).2⟩ := by
    intro m
    induction m with
    | zero =>
      refine ⟨14, [false], [false], by omega, by simp, by simp, ?_⟩
      rfl
    | succ k ih =>
      obtain ⟨s, zL, zR, hms, hzL, hzR, hrun⟩ := ih
      set p := Nat.rec (motive := fun _ => ℕ × ℕ) (0, 2) (fun _ => g) k with hp
      obtain ⟨dk, zL', zR', hdk, hzL', hzR', hstep⟩ :=
        block_2c_step p.1 p.2 (hnh k) zL zR hzL hzR
      refine ⟨s + dk, zL', zR', by omega, hzL', hzR', ?_⟩
      rw [run_add, hrun]
      dsimp only
      rw [← hp]
      exact hstep
  intro n hnone
  obtain ⟨s, zL, zR, hns, _, _, hrun⟩ := hreach n
  have hnone_s : run s = none := by
    have hs : s = n + (s - n) := by omega
    rw [hs]
    exact run_none_mono n (s - n) hnone
  rw [hnone_s] at hrun
  cases hrun

end OMA.R_bb6_like_bmo1_R1
