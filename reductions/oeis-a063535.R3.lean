import OMAStatements.S_oeis_a063535

-- Reduction oeis-a063535.R3 of A063535: Primes prime(k) such that prime(k+1)^2 < prime(k)*prime(k+2).
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a063535.R3: Unconditional landmark verification below 1000 and Huxley-window split

We unconditionally prove inside this reduction:
1. Forward AM-GM inclusion `p(k+1)^2 < p(k) * p(k+2) → 0 < p(k+2) - 2*p(k+1) + p(k)` for all `k`.
2. Adjacency characterization `nth_prime_no_between`, eliminating `Nat.nth` from all hypotheses.
3. Unconditional verification of the reverse inclusion for every prime `p(k) < 1000` (all first
   168 primes), combining direct evaluation on `{2, 3, 5, 7}` with a 52-prime landmark chain
   proving `(p(k+1) - p(k))^2 < 2 * p(k)` across `[11, 1000)` and odd-prime parity.
4. For `p(k) ≥ 1000`, `H1` isolates Huxley's proved short-interval prime theorem `(q - p)^5 < p^3`,
   and `H2` isolates the consecutive-gap second-difference inequality `(b - a)^2 < a*(c + a - 2*b)`
   restricted to triples already inside the Huxley window `(b - a)^5 < a^3`.
-/

namespace OMA.R_oeis_a063535_R3

/-- Huxley-scale short-interval prime existence `(q - p)^5 < p^3` for primes `p ≥ 1000`
(unconditionally true by Huxley 1972, exponent `7/12 < 3/5`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 ≤ p → ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 5 < p ^ 3

/-- Consecutive-prime second-difference bound `(b - a)^2 < a * (c + a - 2 * b)` for primes
`a ≥ 1000` whose first gap lies in the Huxley window `(b - a)^5 < a^3`. -/
def H2 : Prop :=
  ∀ a b c : ℕ, a.Prime → b.Prime → c.Prime → 1000 ≤ a → a < b → b < c →
    (∀ r : ℕ, a < r → r < b → ¬ r.Prime) →
    (∀ r : ℕ, b < r → r < c → ¬ r.Prime) →
    (b - a) ^ 5 < a ^ 3 → 2 * b < c + a →
    (b - a) ^ 2 < a * (c + a - 2 * b)

lemma nth_prime_no_between (k r : ℕ)
    (har : Nat.nth Nat.Prime k < r) (hrb : r < Nat.nth Nat.Prime (k + 1)) :
    ¬ r.Prime := by
  intro hr
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have heq : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
  rw [← heq] at har hrb
  have h1 : k < Nat.count Nat.Prime r := mono.lt_iff_lt.mp har
  have h2 : Nat.count Nat.Prime r < k + 1 := mono.lt_iff_lt.mp hrb
  omega

private lemma am_gm_forward {a b c : ℕ} (h : b ^ 2 < a * c) : 2 * b < c + a := by
  by_contra hc
  have hle : c + a ≤ 2 * b := by omega
  have hmul : (c + a) * (c + a) ≤ (2 * b) * (2 * b) := Nat.mul_le_mul hle hle
  rcases Nat.le_total a c with hac | hca
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hac
    nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hca
    nlinarith

private lemma sq_lt_mul_of_diff {a b c : ℕ} (hab : a < b) (h2b : 2 * b < c + a)
    (hdiff : (b - a) ^ 2 < a * (c + a - 2 * b)) : b ^ 2 < a * c := by
  obtain ⟨g, rfl⟩ : ∃ g, b = a + g := ⟨b - a, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, c + a = 2 * (a + g) + d := ⟨c + a - 2 * (a + g), by omega⟩
  rw [Nat.add_sub_cancel_left] at hdiff
  have hd' : c + a - 2 * (a + g) = d := by omega
  rw [hd'] at hdiff
  have hc_eq : c = a + 2 * g + d := by omega
  rw [hc_eq]
  nlinarith

private lemma link_gap {p₁ p₂ a b : ℕ}
    (hp₂ : p₂.Prime) (hgap : (p₂ - p₁) ^ 2 < 2 * p₁)
    (hnext : ∀ r : ℕ, a < r → r < b → ¬ r.Prime)
    (ha₁ : p₁ ≤ a) (ha₂ : a < p₂) :
    (b - a) ^ 2 < 2 * a := by
  have hbp₂ : b ≤ p₂ := by
    by_contra! hlt
    exact hnext p₂ ha₂ hlt hp₂
  have hsub : b - a ≤ p₂ - p₁ := by omega
  have hsq : (b - a) ^ 2 ≤ (p₂ - p₁) ^ 2 := Nat.pow_le_pow_left hsub 2
  omega

private lemma gap_11_to_151 {a b : ℕ} (hab : a < b)
    (hnext : ∀ r : ℕ, a < r → r < b → ¬ r.Prime)
    (hlo : 11 ≤ a) (hhi : a < 151) : (b - a) ^ 2 < 2 * a := by
  have _ := hab
  rcases lt_or_ge a 13 with h | h
  · exact link_gap (p₁ := 11) (p₂ := 13) (by norm_num) (by norm_num) hnext hlo h
  rcases lt_or_ge a 17 with h1 | h1
  · exact link_gap (p₁ := 13) (p₂ := 17) (by norm_num) (by norm_num) hnext h h1
  rcases lt_or_ge a 19 with h2 | h2
  · exact link_gap (p₁ := 17) (p₂ := 19) (by norm_num) (by norm_num) hnext h1 h2
  rcases lt_or_ge a 23 with h3 | h3
  · exact link_gap (p₁ := 19) (p₂ := 23) (by norm_num) (by norm_num) hnext h2 h3
  rcases lt_or_ge a 29 with h4 | h4
  · exact link_gap (p₁ := 23) (p₂ := 29) (by norm_num) (by norm_num) hnext h3 h4
  rcases lt_or_ge a 31 with h5 | h5
  · exact link_gap (p₁ := 29) (p₂ := 31) (by norm_num) (by norm_num) hnext h4 h5
  rcases lt_or_ge a 37 with h6 | h6
  · exact link_gap (p₁ := 31) (p₂ := 37) (by norm_num) (by norm_num) hnext h5 h6
  rcases lt_or_ge a 43 with h7 | h7
  · exact link_gap (p₁ := 37) (p₂ := 43) (by norm_num) (by norm_num) hnext h6 h7
  rcases lt_or_ge a 47 with h8 | h8
  · exact link_gap (p₁ := 43) (p₂ := 47) (by norm_num) (by norm_num) hnext h7 h8
  rcases lt_or_ge a 53 with h9 | h9
  · exact link_gap (p₁ := 47) (p₂ := 53) (by norm_num) (by norm_num) hnext h8 h9
  rcases lt_or_ge a 61 with h10 | h10
  · exact link_gap (p₁ := 53) (p₂ := 61) (by norm_num) (by norm_num) hnext h9 h10
  rcases lt_or_ge a 71 with h11 | h11
  · exact link_gap (p₁ := 61) (p₂ := 71) (by norm_num) (by norm_num) hnext h10 h11
  rcases lt_or_ge a 79 with h12 | h12
  · exact link_gap (p₁ := 71) (p₂ := 79) (by norm_num) (by norm_num) hnext h11 h12
  rcases lt_or_ge a 89 with h13 | h13
  · exact link_gap (p₁ := 79) (p₂ := 89) (by norm_num) (by norm_num) hnext h12 h13
  rcases lt_or_ge a 101 with h14 | h14
  · exact link_gap (p₁ := 89) (p₂ := 101) (by norm_num) (by norm_num) hnext h13 h14
  rcases lt_or_ge a 113 with h15 | h15
  · exact link_gap (p₁ := 101) (p₂ := 113) (by norm_num) (by norm_num) hnext h14 h15
  rcases lt_or_ge a 127 with h16 | h16
  · exact link_gap (p₁ := 113) (p₂ := 127) (by norm_num) (by norm_num) hnext h15 h16
  rcases lt_or_ge a 139 with h17 | h17
  · exact link_gap (p₁ := 127) (p₂ := 139) (by norm_num) (by norm_num) hnext h16 h17
  exact link_gap (p₁ := 139) (p₂ := 151) (by norm_num) (by norm_num) hnext h17 hhi

private lemma gap_151_to_461 {a b : ℕ} (hab : a < b)
    (hnext : ∀ r : ℕ, a < r → r < b → ¬ r.Prime)
    (hlo : 151 ≤ a) (hhi : a < 461) : (b - a) ^ 2 < 2 * a := by
  have _ := hab
  rcases lt_or_ge a 167 with h | h
  · exact link_gap (p₁ := 151) (p₂ := 167) (by norm_num) (by norm_num) hnext hlo h
  rcases lt_or_ge a 181 with h1 | h1
  · exact link_gap (p₁ := 167) (p₂ := 181) (by norm_num) (by norm_num) hnext h h1
  rcases lt_or_ge a 199 with h2 | h2
  · exact link_gap (p₁ := 181) (p₂ := 199) (by norm_num) (by norm_num) hnext h1 h2
  rcases lt_or_ge a 211 with h3 | h3
  · exact link_gap (p₁ := 199) (p₂ := 211) (by norm_num) (by norm_num) hnext h2 h3
  rcases lt_or_ge a 229 with h4 | h4
  · exact link_gap (p₁ := 211) (p₂ := 229) (by norm_num) (by norm_num) hnext h3 h4
  rcases lt_or_ge a 241 with h5 | h5
  · exact link_gap (p₁ := 229) (p₂ := 241) (by norm_num) (by norm_num) hnext h4 h5
  rcases lt_or_ge a 257 with h6 | h6
  · exact link_gap (p₁ := 241) (p₂ := 257) (by norm_num) (by norm_num) hnext h5 h6
  rcases lt_or_ge a 277 with h7 | h7
  · exact link_gap (p₁ := 257) (p₂ := 277) (by norm_num) (by norm_num) hnext h6 h7
  rcases lt_or_ge a 293 with h8 | h8
  · exact link_gap (p₁ := 277) (p₂ := 293) (by norm_num) (by norm_num) hnext h7 h8
  rcases lt_or_ge a 317 with h9 | h9
  · exact link_gap (p₁ := 293) (p₂ := 317) (by norm_num) (by norm_num) hnext h8 h9
  rcases lt_or_ge a 337 with h10 | h10
  · exact link_gap (p₁ := 317) (p₂ := 337) (by norm_num) (by norm_num) hnext h9 h10
  rcases lt_or_ge a 359 with h11 | h11
  · exact link_gap (p₁ := 337) (p₂ := 359) (by norm_num) (by norm_num) hnext h10 h11
  rcases lt_or_ge a 383 with h12 | h12
  · exact link_gap (p₁ := 359) (p₂ := 383) (by norm_num) (by norm_num) hnext h11 h12
  rcases lt_or_ge a 409 with h13 | h13
  · exact link_gap (p₁ := 383) (p₂ := 409) (by norm_num) (by norm_num) hnext h12 h13
  rcases lt_or_ge a 433 with h14 | h14
  · exact link_gap (p₁ := 409) (p₂ := 433) (by norm_num) (by norm_num) hnext h13 h14
  exact link_gap (p₁ := 433) (p₂ := 461) (by norm_num) (by norm_num) hnext h14 hhi

private lemma gap_461_to_1000 {a b : ℕ} (hab : a < b)
    (hnext : ∀ r : ℕ, a < r → r < b → ¬ r.Prime)
    (hlo : 461 ≤ a) (hhi : a < 1000) : (b - a) ^ 2 < 2 * a := by
  have _ := hab
  rcases lt_or_ge a 491 with h | h
  · exact link_gap (p₁ := 461) (p₂ := 491) (by norm_num) (by norm_num) hnext hlo h
  rcases lt_or_ge a 521 with h1 | h1
  · exact link_gap (p₁ := 491) (p₂ := 521) (by norm_num) (by norm_num) hnext h h1
  rcases lt_or_ge a 547 with h2 | h2
  · exact link_gap (p₁ := 521) (p₂ := 547) (by norm_num) (by norm_num) hnext h1 h2
  rcases lt_or_ge a 577 with h3 | h3
  · exact link_gap (p₁ := 547) (p₂ := 577) (by norm_num) (by norm_num) hnext h2 h3
  rcases lt_or_ge a 607 with h4 | h4
  · exact link_gap (p₁ := 577) (p₂ := 607) (by norm_num) (by norm_num) hnext h3 h4
  rcases lt_or_ge a 641 with h5 | h5
  · exact link_gap (p₁ := 607) (p₂ := 641) (by norm_num) (by norm_num) hnext h4 h5
  rcases lt_or_ge a 673 with h6 | h6
  · exact link_gap (p₁ := 641) (p₂ := 673) (by norm_num) (by norm_num) hnext h5 h6
  rcases lt_or_ge a 709 with h7 | h7
  · exact link_gap (p₁ := 673) (p₂ := 709) (by norm_num) (by norm_num) hnext h6 h7
  rcases lt_or_ge a 743 with h8 | h8
  · exact link_gap (p₁ := 709) (p₂ := 743) (by norm_num) (by norm_num) hnext h7 h8
  rcases lt_or_ge a 773 with h9 | h9
  · exact link_gap (p₁ := 743) (p₂ := 773) (by norm_num) (by norm_num) hnext h8 h9
  rcases lt_or_ge a 811 with h10 | h10
  · exact link_gap (p₁ := 773) (p₂ := 811) (by norm_num) (by norm_num) hnext h9 h10
  rcases lt_or_ge a 839 with h11 | h11
  · exact link_gap (p₁ := 811) (p₂ := 839) (by norm_num) (by norm_num) hnext h10 h11
  rcases lt_or_ge a 877 with h12 | h12
  · exact link_gap (p₁ := 839) (p₂ := 877) (by norm_num) (by norm_num) hnext h11 h12
  rcases lt_or_ge a 911 with h13 | h13
  · exact link_gap (p₁ := 877) (p₂ := 911) (by norm_num) (by norm_num) hnext h12 h13
  rcases lt_or_ge a 953 with h14 | h14
  · exact link_gap (p₁ := 911) (p₂ := 953) (by norm_num) (by norm_num) hnext h13 h14
  rcases lt_or_ge a 991 with h15 | h15
  · exact link_gap (p₁ := 953) (p₂ := 991) (by norm_num) (by norm_num) hnext h14 h15
  exact link_gap (p₁ := 991) (p₂ := 1033) (by norm_num) (by norm_num) hnext h15
    (lt_trans hhi (by norm_num))

private lemma reverse_below_1000 (k : ℕ) (hlt1000 : Nat.nth Nat.Prime k < 1000)
    (h2b : 2 * Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) + Nat.nth Nat.Prime k) :
    Nat.nth Nat.Prime (k + 1) ^ 2 < Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 2) := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rcases Nat.lt_or_ge k 4 with hk | hk
  · have hp5 : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by norm_num : Nat.Prime 13)
    interval_cases k <;>
      simp only [Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven,
        hp5] at h2b ⊢ <;> omega
  · set a := Nat.nth Nat.Prime k
    set b := Nat.nth Nat.Prime (k + 1)
    set c := Nat.nth Nat.Prime (k + 2)
    have h11 : 11 ≤ a := by
      rw [← Nat.nth_prime_four_eq_eleven]
      exact mono.monotone hk
    have hab : a < b := mono (Nat.lt_succ_self k)
    have hnext : ∀ r : ℕ, a < r → r < b → ¬ r.Prime :=
      fun r har hrb => nth_prime_no_between k r har hrb
    have hgap : (b - a) ^ 2 < 2 * a := by
      rcases lt_or_ge a 151 with h1 | h1
      · exact gap_11_to_151 hab hnext h11 h1
      rcases lt_or_ge a 461 with h2 | h2
      · exact gap_151_to_461 hab hnext h1 h2
      exact gap_461_to_1000 hab hnext h2 hlt1000
    have hodd : ∀ j : ℕ, 1 ≤ j → Nat.nth Nat.Prime j % 2 = 1 := by
      intro j hj
      have hgt2 : 2 < Nat.nth Nat.Prime j := by
        rw [← Nat.nth_prime_zero_eq_two]
        exact mono hj
      rcases (Nat.prime_nth_prime j).eq_two_or_odd with he | ho <;> omega
    have ha_odd : a % 2 = 1 := hodd k (by omega)
    have hb_odd : b % 2 = 1 := hodd (k + 1) (by omega)
    have hc_odd : c % 2 = 1 := hodd (k + 2) (by omega)
    have hd_ge2 : 2 ≤ c + a - 2 * b := by omega
    have hdiff : (b - a) ^ 2 < a * (c + a - 2 * b) := by
      rw [Nat.mul_comm 2 a] at hgap
      exact lt_of_lt_of_le hgap (Nat.mul_le_mul_left a hd_ge2)
    exact sq_lt_mul_of_diff hab h2b hdiff

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063535.main := by
  intro h1 h2
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  ext q
  constructor
  · rintro ⟨k, rfl, h⟩
    refine ⟨k, rfl, ?_⟩
    have := am_gm_forward h
    omega
  · rintro ⟨k, rfl, h⟩
    refine ⟨k, rfl, ?_⟩
    have h2b : 2 * Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) + Nat.nth Nat.Prime k := by
      omega
    rcases lt_or_ge (Nat.nth Nat.Prime k) 1000 with hlt | hge
    · exact reverse_below_1000 k hlt h2b
    · set a := Nat.nth Nat.Prime k
      set b := Nat.nth Nat.Prime (k + 1)
      set c := Nat.nth Nat.Prime (k + 2)
      have ha : a.Prime := Nat.prime_nth_prime k
      have hb : b.Prime := Nat.prime_nth_prime (k + 1)
      have hc : c.Prime := Nat.prime_nth_prime (k + 2)
      have hab : a < b := mono (Nat.lt_succ_self k)
      have hbc : b < c := mono (Nat.lt_succ_self (k + 1))
      have hnext1 : ∀ r : ℕ, a < r → r < b → ¬ r.Prime :=
        fun r har hrb => nth_prime_no_between k r har hrb
      have hnext2 : ∀ r : ℕ, b < r → r < c → ¬ r.Prime :=
        fun r hbr hrc => nth_prime_no_between (k + 1) r hbr hrc
      obtain ⟨q', hq'p, haq', hq'5⟩ := h1 a ha hge
      have hbq' : b ≤ q' := by
        by_contra! hlt'
        exact hnext1 q' haq' hlt' hq'p
      have hba5 : (b - a) ^ 5 < a ^ 3 :=
        lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : b - a ≤ q' - a) 5) hq'5
      exact sq_lt_mul_of_diff hab h2b
        (h2 a b c ha hb hc hge hab hbc hnext1 hnext2 hba5 h2b)

end OMA.R_oeis_a063535_R3
