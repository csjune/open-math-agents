import OMAStatements.S_arxiv_2112_10140

-- Problem: On the Hodge--Tate crystals over O_K
-- Upstream: formal-conjectures statements/arxiv-2112.10140.lean:0 (declaration OMA.S_arxiv_2112_10140.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- uses note #1233735

open OMA.S_arxiv_2112_10140

private def seq {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (A : Module.End k V) (α : k) (b : ℕ → V) (v : V) : ℕ → V :=
  Nat.rec v (fun n x => step A α n x + b n)

private lemma step_period {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (p : ℕ) [CharP k p] (A : Module.End k V) (α : k) (q j : ℕ) :
    step A α (q * p + j) = step A α j := by
  simp only [step, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k p, mul_zero, zero_add]

private lemma seq_shift {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (p : ℕ) [CharP k p] (A : Module.End k V) (α : k) (b : ℕ → V) (v : V)
    {B : ℕ} (hB : ∀ n ≥ B, b n = 0) {q : ℕ} (hq : B ≤ q * p) (j : ℕ) :
    seq A α b v (q * p + j) = transition A α j (seq A α b v (q * p)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change step A α (q * p + j) (seq A α b v (q * p + j)) + b (q * p + j) =
      (step A α j * transition A α j) (seq A α b v (q * p))
    rw [step_period, hB _ (le_trans hq (Nat.le_add_right _ _)), add_zero, ih]
    rfl

private lemma seq_block {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (p : ℕ) [CharP k p] (hp : 0 < p) (A : Module.End k V) (α : k) (b : ℕ → V) (v : V)
    {B : ℕ} (hB : ∀ n ≥ B, b n = 0) (t : ℕ) :
    seq A α b v ((B + t) * p) = (transition A α p ^ t) (seq A α b v (B * p)) := by
  induction t with
  | zero =>
    rw [Nat.add_zero, pow_zero]
    rfl
  | succ t ih =>
    have hq : B ≤ (B + t) * p :=
      le_trans (Nat.le_add_right B t) (Nat.le_mul_of_pos_right _ hp)
    change seq A α b v ((B + t + 1) * p) = (transition A α p ^ (t + 1)) (seq A α b v (B * p))
    rw [Nat.add_mul, one_mul, seq_shift p A α b v hB hq p, ih, pow_succ', Module.End.mul_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  refine ⟨seq A α b v, ⟨?_, rfl, fun _ => rfl⟩, ?_⟩
  · obtain ⟨B, hB⟩ := hb
    obtain ⟨r, hr⟩ := hnil
    have hz : seq A α b v ((B + r) * p) = 0 := by
      rw [seq_block p hp A α b v hB r, hr, LinearMap.zero_apply]
    have hcut : B ≤ (B + r) * p :=
      le_trans (Nat.le_add_right B r) (Nat.le_mul_of_pos_right _ hp)
    have htail (t : ℕ) : seq A α b v ((B + r) * p + t) = 0 := by
      induction t with
      | zero => exact hz
      | succ t ih =>
        change step A α ((B + r) * p + t) (seq A α b v ((B + r) * p + t)) +
          b ((B + r) * p + t) = 0
        rw [ih, map_zero, hB _ (le_trans hcut (Nat.le_add_right _ _)), add_zero]
    refine ⟨(B + r) * p, fun n hn => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact htail t
  · rintro a' ⟨_, h0, hs⟩
    funext n
    induction n with
    | zero => exact h0
    | succ n ih =>
      change a' (n + 1) = step A α n (seq A α b v n) + b n
      rw [hs, ih]
