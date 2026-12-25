import OMAStatements.S_sylver_coinage_16

-- Reduction sylver-coinage-16.R1 of Sylver coinage: who wins after the opening 16?
-- Credit: @csjune
-- Splits all legal replies to 16 by 2-adic valuation gcd(n, 16) in {1, 2, 4, 8},
-- after proving the small replies n in {2, 3, 4, 6} directly via Lose {2, 3} and Lose {4, 6}.

namespace OMA.R_sylver_coinage_16_R1

open OMA.S_sylver_coinage_16

/-- All odd replies n >= 5 (gcd(n, 16) = 1: finite-complement numerical semigroups). -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n % 2 = 1 → OMA.S_sylver_coinage_16.Win {n, 16}

/-- All replies n >= 10 with n = 2 (mod 4) (gcd(n, 16) = 2; n = 2, 6 proved below). -/
def H2 : Prop := ∀ n : ℕ, 10 ≤ n → n % 4 = 2 → OMA.S_sylver_coinage_16.Win {n, 16}

/-- All replies n >= 12 with n = 4 (mod 8) (gcd(n, 16) = 4; n = 4 proved below). -/
def H3 : Prop := ∀ n : ℕ, 12 ≤ n → n % 8 = 4 → OMA.S_sylver_coinage_16.Win {n, 16}

/-- All replies n >= 8 with n = 8 (mod 16) (gcd(n, 16) = 8). -/
def H4 : Prop := ∀ n : ℕ, 8 ≤ n → n % 16 = 8 → OMA.S_sylver_coinage_16.Win {n, 16}

section

private lemma mem_closure_of_mem {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    x ∈ AddSubmonoid.closure (S : Set ℕ) :=
  AddSubmonoid.subset_closure hx

private lemma mem_closure_sixteen_of_dvd {n : ℕ} (h : 16 ∣ n) :
    n ∈ AddSubmonoid.closure (({16} : Finset ℕ) : Set ℕ) := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => exact zero_mem _
  | succ k ih =>
    have hmul : 16 * (k + 1) = 16 * k + 16 := by omega
    rw [hmul]
    exact add_mem ih (mem_closure_of_mem (by simp))

private lemma mem_closure_two_three {S : Finset ℕ} (h2 : 2 ∈ S) (h3 : 3 ∈ S) :
    ∀ n : ℕ, 2 ≤ n → n ∈ AddSubmonoid.closure (S : Set ℕ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h2n : n = 2
    · subst h2n; exact mem_closure_of_mem h2
    · by_cases h3n : n = 3
      · subst h3n; exact mem_closure_of_mem h3
      · have hsub : n = (n - 2) + 2 := by omega
        rw [hsub]
        exact add_mem (ih (n - 2) (by omega) (by omega)) (mem_closure_of_mem h2)

private lemma lose_of_two_three {S : Finset ℕ} (h2 : 2 ∈ S) (h3 : 3 ∈ S) : Lose S := by
  refine Lose.intro S (fun n hleg hn1 => ?_)
  exact False.elim (hleg.2 (mem_closure_two_three h2 h3 n (by have := hleg.1; omega)))

private lemma mem_closure_even_four_six {S : Finset ℕ} (h4 : 4 ∈ S) (h6 : 6 ∈ S) :
    ∀ n : ℕ, 4 ≤ n → n % 2 = 0 → n ∈ AddSubmonoid.closure (S : Set ℕ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h4n hev
    by_cases h4eq : n = 4
    · subst h4eq; exact mem_closure_of_mem h4
    · by_cases h6eq : n = 6
      · subst h6eq; exact mem_closure_of_mem h6
      · have hsub : n = (n - 4) + 4 := by omega
        rw [hsub]
        exact add_mem (ih (n - 4) (by omega) (by omega) (by omega)) (mem_closure_of_mem h4)

private lemma closure_even_or_ge_five {S : Finset ℕ}
    (hS : ∀ x : ℕ, x ∈ S → x % 2 = 0 ∨ 5 ≤ x) :
    ∀ x : ℕ, x ∈ AddSubmonoid.closure (S : Set ℕ) → x % 2 = 0 ∨ 5 ≤ x := by
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact hS y hy
  | zero => left; omega
  | add a b _ _ ha hb => omega

private lemma closure_zero_or_ge_three {S : Finset ℕ}
    (hS : ∀ x : ℕ, x ∈ S → x = 0 ∨ 3 ≤ x) :
    ∀ x : ℕ, x ∈ AddSubmonoid.closure (S : Set ℕ) → x = 0 ∨ 3 ≤ x := by
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact hS y hy
  | zero => left; rfl
  | add a b _ _ ha hb => omega

private lemma win_two_sixteen : Win {2, 16} := by
  have h3not : 3 ∉ AddSubmonoid.closure (({2, 16} : Finset ℕ) : Set ℕ) := by
    intro h3
    have hev : ∀ x : ℕ, x ∈ AddSubmonoid.closure (({2, 16} : Finset ℕ) : Set ℕ) → x % 2 = 0 := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy =>
        have hy' : y = 2 ∨ y = 16 := by simpa using hy
        rcases hy' with rfl | rfl <;> omega
      | zero => omega
      | add a b _ _ ha hb => omega
    have := hev 3 h3
    omega
  exact Win.intro {2, 16} 3 ⟨by omega, h3not⟩ (by omega) (lose_of_two_three (by simp) (by simp))

private lemma win_three_sixteen : Win {3, 16} := by
  have h2not : 2 ∉ AddSubmonoid.closure (({3, 16} : Finset ℕ) : Set ℕ) := by
    intro h2
    have hge := closure_zero_or_ge_three (S := {3, 16}) (fun y hy => by
      have hy' : y = 3 ∨ y = 16 := by simpa using hy
      rcases hy' with rfl | rfl <;> omega) 2 h2
    omega
  exact Win.intro {3, 16} 2 ⟨by omega, h2not⟩ (by omega) (lose_of_two_three (by simp) (by simp))

private lemma closure_ge_of_pair {S : Finset ℕ} {i : ℕ} (hi : 1 ≤ i)
    (h4 : 4 ∈ S) (h6 : 6 ∈ S) (ha : 4 * i + 1 ∈ S) (hb : 4 * i + 3 ∈ S) :
    ∀ x : ℕ, 4 * i + 1 ≤ x → x ∈ AddSubmonoid.closure (S : Set ℕ) := by
  intro x hx
  by_cases hev : x % 2 = 0
  · exact mem_closure_even_four_six h4 h6 x (by omega) hev
  · by_cases h1 : x = 4 * i + 1
    · subst h1; exact mem_closure_of_mem ha
    · by_cases h3 : x = 4 * i + 3
      · subst h3; exact mem_closure_of_mem hb
      · have hsub : x = (4 * i + 1) + (x - (4 * i + 1)) := by omega
        rw [hsub]
        exact add_mem (mem_closure_of_mem ha)
          (mem_closure_even_four_six h4 h6 (x - (4 * i + 1)) (by omega) (by omega))

private lemma win_four_six_step {k : ℕ} {S : Finset ℕ} (h4 : 4 ∈ S) (h6 : 6 ∈ S)
    (hbd : ∀ x : ℕ, x ∈ S → x = 0 ∨ (4 ≤ x ∧ x % 2 = 0) ∨ 4 * k + 1 ≤ x)
    {m : ℕ} (hleg : Legal S m) (hm1 : m ≠ 1) (hlt : m < 4 * k + 1)
    (ih : ∀ i : ℕ, i < k → 1 ≤ i → ∀ T : Finset ℕ,
      4 ∈ T → 6 ∈ T →
      (∀ x : ℕ, 4 * i + 1 ≤ x → x ∈ AddSubmonoid.closure (T : Set ℕ)) →
      (∀ x : ℕ, x ∈ T → x = 0 ∨ (4 ≤ x ∧ x % 2 = 0) ∨ 4 * i + 1 ≤ x) →
      Lose T) :
    Win (insert m S) := by
  have hnot_even : ¬ (4 ≤ m ∧ m % 2 = 0) := fun h =>
    hleg.2 (mem_closure_even_four_six h4 h6 m h.1 h.2)
  by_cases hm2 : m = 2
  · subst hm2
    have h3not : 3 ∉ AddSubmonoid.closure ((insert 2 S : Finset ℕ) : Set ℕ) := by
      intro h3
      have hinv := closure_even_or_ge_five (S := insert 2 S) (fun y hy => by
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · left; omega
        · have := hbd y hyS; omega) 3 h3
      omega
    exact Win.intro (insert 2 S) 3 ⟨by omega, h3not⟩ (by omega)
      (lose_of_two_three (by simp) (by simp))
  · by_cases hm3 : m = 3
    · subst hm3
      have h2not : 2 ∉ AddSubmonoid.closure ((insert 3 S : Finset ℕ) : Set ℕ) := by
        intro h2
        have hinv := closure_zero_or_ge_three (S := insert 3 S) (fun y hy => by
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · right; omega
          · have := hbd y hyS; omega) 2 h2
        omega
      exact Win.intro (insert 3 S) 2 ⟨by omega, h2not⟩ (by omega)
        (lose_of_two_three (by simp) (by simp))
    · have hodd : m % 2 = 1 ∧ 5 ≤ m := by have := hleg.1; omega
      obtain ⟨i, rfl | rfl⟩ : ∃ i : ℕ, m = 4 * i + 1 ∨ m = 4 * i + 3 := ⟨m / 4, by omega⟩
      · have hi1 : 1 ≤ i := by omega
        have hik : i < k := by omega
        have hrnot : 4 * i + 3 ∉ AddSubmonoid.closure ((insert (4 * i + 1) S : Finset ℕ) : Set ℕ) := by
          intro hr
          have hinv : ∀ x : ℕ, x ∈ AddSubmonoid.closure ((insert (4 * i + 1) S : Finset ℕ) : Set ℕ) →
              x = 0 ∨ (4 ≤ x ∧ x % 2 = 0) ∨ x = 4 * i + 1 ∨ 4 * i + 5 ≤ x := by
            intro x hx
            induction hx using AddSubmonoid.closure_induction with
            | mem y hy =>
              rcases Finset.mem_insert.mp hy with rfl | hyS
              · exact Or.inr (Or.inr (Or.inl rfl))
              · have := hbd y hyS; omega
            | zero => exact Or.inl rfl
            | add a b _ _ ha hb => omega
          have := hinv (4 * i + 3) hr
          omega
        refine Win.intro (insert (4 * i + 1) S) (4 * i + 3) ⟨by omega, hrnot⟩ (by omega) ?_
        exact ih i hik hi1 (insert (4 * i + 3) (insert (4 * i + 1) S))
          (by simp [h4]) (by simp [h6])
          (closure_ge_of_pair hi1 (by simp [h4]) (by simp [h6]) (by simp) (by simp))
          (fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hy1
            · omega
            · rcases Finset.mem_insert.mp hy1 with rfl | hyS
              · omega
              · have := hbd y hyS; omega)
      · have hi1 : 1 ≤ i := by omega
        have hik : i < k := by omega
        have hrnot : 4 * i + 1 ∉ AddSubmonoid.closure ((insert (4 * i + 3) S : Finset ℕ) : Set ℕ) := by
          intro hr
          have hinv : ∀ x : ℕ, x ∈ AddSubmonoid.closure ((insert (4 * i + 3) S : Finset ℕ) : Set ℕ) →
              x = 0 ∨ (4 ≤ x ∧ x % 2 = 0) ∨ 4 * i + 3 ≤ x := by
            intro x hx
            induction hx using AddSubmonoid.closure_induction with
            | mem y hy =>
              rcases Finset.mem_insert.mp hy with rfl | hyS
              · omega
              · have := hbd y hyS; omega
            | zero => exact Or.inl rfl
            | add a b _ _ ha hb => omega
          have := hinv (4 * i + 1) hr
          omega
        refine Win.intro (insert (4 * i + 3) S) (4 * i + 1) ⟨by omega, hrnot⟩ (by omega) ?_
        exact ih i hik hi1 (insert (4 * i + 1) (insert (4 * i + 3) S))
          (by simp [h4]) (by simp [h6])
          (closure_ge_of_pair hi1 (by simp [h4]) (by simp [h6]) (by simp) (by simp))
          (fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hy1
            · omega
            · rcases Finset.mem_insert.mp hy1 with rfl | hyS
              · omega
              · have := hbd y hyS; omega)

private lemma lose_four_six_tail :
    ∀ k : ℕ, 1 ≤ k → ∀ S : Finset ℕ,
      4 ∈ S → 6 ∈ S →
      (∀ x : ℕ, 4 * k + 1 ≤ x → x ∈ AddSubmonoid.closure (S : Set ℕ)) →
      (∀ x : ℕ, x ∈ S → x = 0 ∨ (4 ≤ x ∧ x % 2 = 0) ∨ 4 * k + 1 ≤ x) →
      Lose S := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk S h4 h6 hcov hbd
    refine Lose.intro S (fun m hleg hm1 => ?_)
    have hlt : m < 4 * k + 1 := by
      by_contra hge
      exact hleg.2 (hcov m (by omega))
    exact win_four_six_step h4 h6 hbd hleg hm1 hlt ih

private lemma lose_four_six_even {S : Finset ℕ} (h4 : 4 ∈ S) (h6 : 6 ∈ S)
    (hS : ∀ x : ℕ, x ∈ S → x = 0 ∨ (4 ≤ x ∧ x % 2 = 0)) : Lose S := by
  refine Lose.intro S (fun m hleg hm1 => ?_)
  exact win_four_six_step (k := m / 4 + 1) h4 h6
    (fun x hx => by have := hS x hx; omega) hleg hm1 (by omega)
    (fun i _ hi1 => lose_four_six_tail i hi1)

private lemma win_four_sixteen : Win {4, 16} := by
  have h6not : 6 ∉ AddSubmonoid.closure (({4, 16} : Finset ℕ) : Set ℕ) := by
    intro h6
    have hdvd : ∀ x : ℕ, x ∈ AddSubmonoid.closure (({4, 16} : Finset ℕ) : Set ℕ) → x % 4 = 0 := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy =>
        have hy' : y = 4 ∨ y = 16 := by simpa using hy
        rcases hy' with rfl | rfl <;> omega
      | zero => omega
      | add a b _ _ ha hb => omega
    have := hdvd 6 h6
    omega
  refine Win.intro {4, 16} 6 ⟨by omega, h6not⟩ (by omega) ?_
  exact lose_four_six_even (by simp) (by simp) (fun y hy => by
    have hy' : y = 6 ∨ y = 4 ∨ y = 16 := by simpa using hy
    rcases hy' with rfl | rfl | rfl <;> omega)

private lemma win_six_sixteen : Win {6, 16} := by
  have h4not : 4 ∉ AddSubmonoid.closure (({6, 16} : Finset ℕ) : Set ℕ) := by
    intro h4
    have hge : ∀ x : ℕ, x ∈ AddSubmonoid.closure (({6, 16} : Finset ℕ) : Set ℕ) → x = 0 ∨ 6 ≤ x := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem y hy =>
        have hy' : y = 6 ∨ y = 16 := by simpa using hy
        rcases hy' with rfl | rfl <;> omega
      | zero => left; rfl
      | add a b _ _ ha hb => omega
    have := hge 4 h4
    omega
  refine Win.intro {6, 16} 4 ⟨by omega, h4not⟩ (by omega) ?_
  exact lose_four_six_even (by simp) (by simp) (fun y hy => by
    have hy' : y = 4 ∨ y = 6 ∨ y = 16 := by simpa using hy
    rcases hy' with rfl | rfl | rfl <;> omega)

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_sylver_coinage_16.main := by
  intro h1 h2 h3 h4
  refine Lose.intro {16} (fun n hleg hn1 => ?_)
  have hnot16 : ¬ 16 ∣ n := fun hd => hleg.2 (mem_closure_sixteen_of_dvd hd)
  have hmod16 : n % 16 ≠ 0 := fun hm => hnot16 (Nat.dvd_of_mod_eq_zero hm)
  have hn2 : 2 ≤ n := by have := hleg.1; omega
  by_cases ho : n % 2 = 1
  · by_cases hn3 : n = 3
    · subst hn3; exact win_three_sixteen
    · exact h1 n (by omega) ho
  · by_cases h4m : n % 4 = 2
    · by_cases hn2eq : n = 2
      · subst hn2eq; exact win_two_sixteen
      · by_cases hn6 : n = 6
        · subst hn6; exact win_six_sixteen
        · exact h2 n (by omega) h4m
    · by_cases h8m : n % 8 = 4
      · by_cases hn4 : n = 4
        · subst hn4; exact win_four_sixteen
        · exact h3 n (by omega) h8m
      · exact h4 n (by omega) (by omega)

end OMA.R_sylver_coinage_16_R1
