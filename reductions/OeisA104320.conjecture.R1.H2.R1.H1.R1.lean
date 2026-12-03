import OMAReductions.R_OeisA104320_conjecture_R1_H2_R1

/-!
# Ternary digits at positive offsets from two period multiples

For an exponent of the form `2 * 3^k * q + r`, the lowest `k` ternary digits of
its power of two come from `2^r`. The next seven digits are computed from
`2^r / 3^k + c * 2^r` modulo `3^7`, with `c = 1992` or `1797` for the two
values of `q`. A block of `k` nonzero ternary digits has precisely `2^k` words.

The original digit at position `k+1` determines which multiples to examine.
When it is nonzero, only one of the two multiples can survive. When it is zero,
the second trit of each translated seven-digit block is fixed and only 64 words
remain for that multiple. In both cases the remaining zero must occur above
these blocks. The final theorem proves the converse implication as well.
-/

namespace OMA.R_OeisA104320_conjecture_R1_H2_R1_H1_R1
open OMA.R_OeisA104320_conjecture_R1_H2_R1

lemma word_sum_succ (k b : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (1 + b / 2 ^ i % 2) * 3 ^ i) =
    3 * (∑ i ∈ Finset.range k, (1 + (b / 2) / 2 ^ i % 2) * 3 ^ i) + (1 + b % 2) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, Nat.div_one, Nat.mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ' 2 i, ←Nat.div_div_eq_div_mul, pow_succ' 3 i]
  ring

lemma digit_congr {w x y j : ℕ} (h : x≡y [MOD 3 ^ w]) (hj : j < w) : x / 3 ^ j % 3 = y / 3 ^ j % 3 := by
  have hh := congrArg (·/3 ^ j) (h.of_dvd (pow_dvd_pow 3 (show j + 1 ≤ w by omega)))
  change (x % 3 ^ (j + 1)) / 3 ^ j = (y % 3 ^ (j + 1)) / 3 ^ j at hh
  simpa only [pow_succ, Nat.mod_mul_right_div_self] using hh

lemma zero_positions (x : ℕ) : 0 ∈ Nat.digits 3 x ↔ ∃ j, 3 ^ j ≤ x ∧ x / 3 ^ j % 3 = 0 := by
  refine ⟨?_, fun ⟨j, hl, hd⟩ => by simpa only [hd] using digit_member j x hl⟩
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro h
    by_cases hz : x = 0
    · subst x; simp at h
    rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hz)] at h
    rcases List.mem_cons.mp h with low | high
    · exact ⟨0, by rw [pow_zero]; omega, by simpa using low.symm⟩
    obtain ⟨j, hj, hd⟩ := ih (x / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)) high
    refine ⟨j + 1, ?_, ?_⟩
    · rw [pow_succ]; exact (Nat.le_div_iff_mul_le (by decide)).mp hj
    · simpa only [pow_succ', ← Nat.div_div_eq_div_mul] using hd

lemma count_zero_iff (n : ℕ) : 0 < OeisA104320.a n ↔ 0 ∈ Nat.digits 3 (2 ^ n) :=
  List.count_pos_iff

lemma powers_two_mod_three (r : ℕ) : 2 ^ r % 3 = 1 ∨ 2 ^ r % 3 = 2 := by
  have nonzero : 2 ^ r % 3 ≠ 0 := fun h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
  omega

/-- The nonzero original boundary digit selects a single period multiple. -/
def H1 : Prop :=
  let word (w b : ℕ) : ℕ := ∑ i ∈ Finset.range w, (1 + b / 2 ^ i % 2) * 3 ^ i
  let offsetIndex (k q r : ℕ) : ℕ := 2 * 3 ^ k * q + r
  let coefficient (q : ℕ) : ℕ := if q = 1 then 1992 else 1797
  let band (k q r : ℕ) : ℕ := (2 ^ r / 3 ^ k + coefficient q * 2 ^ r) % 3 ^ 7
  let remaining (k r : ℕ) : ℕ := if 2 ^ r / 3 ^ (k + 1) % 3 = 2 ^ r % 3 then 1 else 2
  ∀ k r : ℕ, 45 ≤ k → r ≤ 3 ^ k → 3 ^ k ≤ 2 ^ r →
      2 * 3 ^ 45 < offsetIndex k (remaining k r) r → 2 ^ r / 3 ^ (k + 1) % 3 ≠ 0 →
      (∃ b < 2 ^ k, 2 ^ r % 3 ^ k = word k b) →
      (∃ t < 128, band k (remaining k r) r = word 7 t) →
      0 ∈ Nat.digits 3 (2 ^ (offsetIndex k (remaining k r) r) / 3 ^ (k + 7))

/-- A zero original boundary digit fixes the second trit of either translated block. -/
def H2 : Prop :=
  let word (w b : ℕ) : ℕ := ∑ i ∈ Finset.range w, (1 + b / 2 ^ i % 2) * 3 ^ i
  let offsetIndex (k q r : ℕ) : ℕ := 2 * 3 ^ k * q + r
  let coefficient (q : ℕ) : ℕ := if q = 1 then 1992 else 1797
  let band (k q r : ℕ) : ℕ := (2 ^ r / 3 ^ k + coefficient q * 2 ^ r) % 3 ^ 7
  let insertSecond (d e : ℕ) : ℕ := e % 2 + 2 * d + 4 * (e / 2)
  ∀ k q r : ℕ, 45 ≤ k → (q = 1 ∨ q = 2) → r ≤ 3 ^ k → 3 ^ k ≤ 2 ^ r →
      2 * 3 ^ 45 < offsetIndex k q r → 2 ^ r / 3 ^ (k + 1) % 3 = 0 →
      (∃ b < 2 ^ k, 2 ^ r % 3 ^ k = word k b) →
      (∃ e < 64, band k q r = word 7 (insertSecond ((q * 2 ^ r) % 3-1) e)) →
      0 ∈ Nat.digits 3 (2 ^ (offsetIndex k q r) / 3 ^ (k + 7))

/-- The reduction is reversible. The count of words, the fixed-bit count and the two-multiple digit test are included. -/
theorem right_screen :
    (OMA.R_OeisA104320_conjecture_R1_H2_R1.H1 ↔ H1 ∧ H2) ∧
    (∀ k : ℕ, ((Finset.range (2 ^ k)).image (fun b => ∑ i ∈ Finset.range k, (1 + b / 2 ^ i % 2) * 3 ^ i)).card = 2 ^ k) ∧
    (∀ d : ℕ, ((Finset.range 64).image (fun e => e % 2 + 2 * d + 4 * (e / 2))).card = 64) ∧
    (∀ k r : ℕ, 8 ≤ k →
      ((2 ^ (2 * 3 ^ k * 1 + r) / 3 ^ (k + 1) % 3 ≠ 0 ∧ 2 ^ (2 * 3 ^ k * 2 + r) / 3 ^ (k + 1) % 3 ≠ 0) ↔
      2 ^ r / 3 ^ (k + 1) % 3 = 0)) := by
  let word (w b : ℕ) : ℕ := ∑ i ∈ Finset.range w, (1 + b / 2 ^ i % 2) * 3 ^ i
  let clear (w x : ℕ) : Prop := ∀ j < w, x / 3 ^ j % 3 ≠ 0
  let offsetIndex (k q r : ℕ) : ℕ := 2 * 3 ^ k * q + r
  let coefficient (q : ℕ) : ℕ := if q = 1 then 1992 else 1797
  let band (k q r : ℕ) : ℕ := (2 ^ r / 3 ^ k + coefficient q * 2 ^ r) % 3 ^ 7
  let remaining (k r : ℕ) : ℕ := if 2 ^ r / 3 ^ (k + 1) % 3 = 2 ^ r % 3 then 1 else 2
  let insertSecond (d e : ℕ) : ℕ := e % 2 + 2 * d + 4 * (e / 2)
  have word_zero (b : ℕ) : word 0 b = 0 := by simp [word]
  have word_succ (k b : ℕ) : word (k+1) b = 3 * word k (b/2) + (1+b%2) := word_sum_succ k b
  have word_low (k b : ℕ) : word (k + 1) b % 3 = 1 + b % 2 := by
    rw [word_succ, Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have word_high (k b : ℕ) : word (k + 1) b / 3 = word k (b / 2) := by
    have h : 1 + b % 2 < 3 := by omega
    rw [word_succ, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h, Nat.zero_add]
  have word_bound (k b : ℕ) : word k b < 3 ^ k := by
    induction k generalizing b with
    | zero => rw [word_zero]; decide
    | succ k ih => have := ih (b / 2); rw [word_succ, pow_succ']; omega
  have word_inj (k b c : ℕ) (hb : b < 2 ^ k) (hc : c < 2 ^ k) (h : word k b = word k c) : b = c := by
    induction k generalizing b c with
    | zero => simp only [pow_zero] at hb hc; omega
    | succ k ih =>
      have low := congrArg (·%3) h
      rw [word_low, word_low] at low
      have high := congrArg (·/3) h
      rw [word_high, word_high] at high
      rw [pow_succ'] at hb hc
      have := ih (b / 2) (c / 2) (by omega) (by omega) high
      omega
  have word_clear (k b : ℕ) : clear k (word k b) := by
    induction k generalizing b with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      cases j with
      | zero => simp [word_low]
      | succ j =>
        rw [pow_succ', ← Nat.div_div_eq_div_mul, word_high]
        exact ih (b / 2) j (by omega)
  have clear_code (k x : ℕ) (h : clear k x) : ∃ b < 2 ^ k, x % 3 ^ k = word k b := by
    induction k generalizing x with
    | zero => exact ⟨0, by decide, by simpa only [pow_zero, word_zero] using Nat.mod_one x⟩
    | succ k ih =>
      have low : x % 3 ≠ 0 := by simpa using h 0 (by omega)
      have high : clear k (x / 3) := by
        intro j hj
        simpa only [pow_succ', Nat.div_div_eq_div_mul] using h (j + 1) (by omega)
      obtain ⟨b, hb, eqn⟩ := ih (x / 3) high
      let d:=x % 3-1
      have hd : d < 2 := by dsimp [d]; omega
      refine ⟨2 * b + d, by rw [pow_succ']; omega, ?_⟩
      rw [pow_succ', Nat.mod_mul, eqn, word_succ]
      have quo : (2 * b + d) / 2 = b := by omega
      have rem : (2 * b + d) % 2 = d := by omega
      rw [quo, rem]; dsimp [d]; omega
  have clear_iff_code (k x : ℕ) : clear k x ↔ ∃ b < 2 ^ k, x % 3 ^ k = word k b := by
    refine ⟨clear_code k x, ?_⟩
    rintro ⟨b, _, eqn⟩ j hj
    have cong : x ≡ word k b [MOD 3 ^ k] := by
      change x % 3 ^ k = word k b %3 ^ k
      rw [Nat.mod_eq_of_lt (word_bound k b), eqn]
    rw [digit_congr cong hj]; exact word_clear k b j hj
  have count_words (k : ℕ) : ((Finset.range (2 ^ k)).image (word k)).card = 2 ^ k := by
    rw [Finset.card_image_iff.mpr, Finset.card_range]
    intro b hb c hc eqn
    exact word_inj k b c (Finset.mem_range.mp hb) (Finset.mem_range.mp hc) eqn
  have clear_add (w v x : ℕ) : clear (w + v) x ↔ clear w x ∧ clear v (x / 3 ^ w) := by
    constructor
    · intro h
      refine ⟨fun j hj => h j (by omega), ?_⟩
      intro j hj
      rw [Nat.div_div_eq_div_mul, ← pow_add]; exact h (w + j) (by omega)
    · rintro ⟨lo, hi⟩ j hj
      by_cases h : j < w
      · exact lo j h
      · have q := hi (j-w) (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_add, show w + (j-w) = j by omega] at q; exact q
  have clear_congr {w x y : ℕ} (h : x≡y [MOD 3 ^ w]) : clear w x ↔ clear w y := by
    constructor <;> intro hc j hj
    · rw [← digit_congr h hj]; exact hc j hj
    · rw [digit_congr h hj]; exact hc j hj
  have bad_has_zero {w x : ℕ} (hl : 3 ^ w ≤ x) (bad : ¬clear w x) : 0 ∈ Nat.digits 3 x := by
    dsimp only [clear] at bad; push Not at bad
    obtain ⟨j, hj, hd⟩ := bad
    exact (zero_positions x).2 ⟨j, (Nat.pow_le_pow_right (by decide) hj.le).trans hl, hd⟩
  have zero_above {w x : ℕ} (h : clear w x) : 0 ∈ Nat.digits 3 x ↔ 0 ∈ Nat.digits 3 (x / 3 ^ w) := by
    rw [zero_positions, zero_positions]
    constructor
    · rintro ⟨j, hj, hd⟩
      have hw : w ≤ j := by by_contra! he; exact h j he hd
      have idx : w + (j-w) = j := by omega
      refine ⟨j-w, (Nat.le_div_iff_mul_le (by positivity)).mpr ?_, ?_⟩
      · rwa [Nat.mul_comm, ←pow_add, idx]
      · rwa [Nat.div_div_eq_div_mul, ←pow_add, idx]
    · rintro ⟨j, hj, hd⟩
      refine ⟨w + j, ?_, ?_⟩
      · rw [pow_add, Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by positivity)).mp hj
      · rwa [pow_add, ←Nat.div_div_eq_div_mul]
  have coeff_rep (k q : ℕ) (hk : 8 ≤ k) (hq : q = 1 ∨ q = 2) :
      ∃ t, 2 ^ (2 * 3 ^ k * q) = 1 + 3 ^ k * (coefficient q +3 ^ 7 * t) := by
    obtain ⟨u, rfl⟩ : ∃ u, k = u + 8 := ⟨k-8, by omega⟩
    rcases hq with rfl|rfl
    · exact stable_coefficient 1 1992 (initial_coefficient 1 1992 (by decide)) u
    · exact stable_coefficient 2 1797 (initial_coefficient 2 1797 (by decide)) u
  have inherited (k q r : ℕ) : 2 ^ (offsetIndex k q r) ≡ 2 ^ r [MOD 3 ^ k] := by
    have h := (period_one k (2 * 3 ^ k * q) ⟨q, rfl⟩).mul_right (2 ^ r)
    exact (by simpa only [offsetIndex, pow_add, one_mul] using h.of_dvd (pow_dvd_pow 3 (show k ≤ k + 1 by omega)))
  have boundary_band (k q r : ℕ) (hk : 8 ≤ k) (hq : q = 1 ∨ q = 2) :
      (2 ^ (offsetIndex k q r) / 3 ^ k) % 3 ^ 7 = band k q r := by
    obtain ⟨t, ht⟩ := coeff_rep k q hk hq
    dsimp only [offsetIndex]
    rw [pow_add, ht, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    dsimp only [band]
    rw [show 2 ^ r / 3 ^ k + (coefficient q + 3 ^ 7 * t) * 2 ^ r = (2 ^ r / 3 ^ k + coefficient q * 2 ^ r) + 3 ^ 7 * (t * 2 ^ r) by ring,
      Nat.add_mul_mod_self_left]
  have shifted_digit (k q r : ℕ) (hk : 8 ≤ k) (hq : q = 1 ∨ q = 2) :
      2 ^ (offsetIndex k q r) / 3 ^ (k + 1) % 3 = (2 ^ r / 3 ^ (k + 1) + q * 2 ^ r) % 3 := by
    have congr : 2 ^ (offsetIndex k q r) / 3 ^ k ≡ 2 ^ r / 3 ^ k + coefficient q * 2 ^ r [MOD 3 ^ 7] := boundary_band k q r hk hq
    have digit := digit_congr congr (show 1 < 7 by decide)
    simp only [pow_one] at digit
    rw [pow_succ, ←Nat.div_div_eq_div_mul]
    rw [digit]
    rcases hq with rfl|rfl
    · rw [show coefficient 1 * 2 ^ r = 3 * (664 * 2 ^ r) by change 1992 * 2 ^ r = _; ring,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_div_eq_div_mul]
      omega
    · rw [show coefficient 2 * 2 ^ r = 3 * (599 * 2 ^ r) by change 1797 * 2 ^ r = _; ring,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_div_eq_div_mul]
      omega
  have both_survive_iff (k r : ℕ) (hk : 8 ≤ k) :
      (2 ^ (offsetIndex k 1 r) / 3 ^ (k + 1) % 3 ≠ 0 ∧ 2 ^ (offsetIndex k 2 r) / 3 ^ (k + 1) % 3 ≠ 0) ↔
      2 ^ r / 3 ^ (k + 1) % 3 = 0 := by
    rw [shifted_digit _ _ _ hk (Or.inl rfl), shifted_digit _ _ _ hk (Or.inr rfl), one_mul]
    have h := powers_two_mod_three r
    omega
  have length_after (k q r : ℕ) (hk : 45 ≤ k) (hq : 1 ≤ q) : 3 ^ (k + 7) ≤ 2 ^ (offsetIndex k q r) := by
    have gap (u : ℕ) : u + 3 + 7 ≤ 3 ^ (u + 3) := by
      induction u with
      | zero => decide
      | succ u ih => rw [show u + 1 + 3 = u + 3 + 1 by omega, pow_succ]; omega
    have g : k + 7 ≤ 3 ^ k := by simpa only [show k-3 + 3 = k by omega] using gap (k-3)
    have more := Nat.mul_le_mul_left (2 * 3 ^ k) hq
    have e : 2 * (k + 7) ≤ offsetIndex k q r := by dsimp [offsetIndex]; omega
    calc
      3 ^ (k + 7) ≤ (2 ^ 2) ^ (k + 7) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (2 * (k + 7)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (offsetIndex k q r) := Nat.pow_le_pow_right (by decide) e
  have remaining_cases (k r : ℕ) : remaining k r = 1 ∨ remaining k r = 2 := by
    dsimp only [remaining]; split <;> simp
  have only_remaining {k q r : ℕ} (hk : 8 ≤ k) (hq : q = 1 ∨ q = 2)
      (hz : 2 ^ r / 3 ^ (k + 1) % 3 ≠ 0) (survives : 2 ^ (offsetIndex k q r) / 3 ^ (k + 1) % 3 ≠ 0) : q = remaining k r := by
    rw [shifted_digit _ _ _ hk hq] at survives
    have h := powers_two_mod_three r
    dsimp only [remaining]
    rcases hq with rfl|rfl <;> split <;> omega
  have restore_code {t d : ℕ} (ht : t < 128) (hd : t / 2 % 2 = d) : ∃ e < 64, t = insertSecond d e := by
    refine ⟨t % 2 + 2 * (t / 4), by omega, ?_⟩
    dsimp only [insertSecond]; omega
  have insert_bound {d e : ℕ} (hd : d < 2) (he : e < 64) : insertSecond d e <128 := by
    dsimp only [insertSecond]; omega
  have fixed_second_count (d : ℕ) : ((Finset.range 64).image (insertSecond d)).card = 64 := by
    rw [Finset.card_image_iff.mpr, Finset.card_range]
    intro b _ c _ eqn; dsimp only [insertSecond] at eqn; omega
  have word_second (b : ℕ) : word 7 b / 3 % 3 = 1 + b / 2 % 2 := by
    rw [word_high, word_low]
  have band_congr {k q r : ℕ} (hk : 8 ≤ k) (hq : q = 1 ∨ q = 2) :
      2 ^ (offsetIndex k q r) / 3 ^ k ≡ band k q r [MOD 3 ^ 7] := by
    change _ %3 ^ 7 = band k q r % 3 ^ 7
    rw [boundary_band _ _ _ hk hq, Nat.mod_eq_of_lt (show band k q r < 3 ^ 7 from Nat.mod_lt _ (by decide))]
  have clear_low_band {k q r : ℕ} (hk : 8 ≤ k) (hq : q = 1 ∨ q = 2) :
      clear (k + 7) (2 ^ (offsetIndex k q r)) ↔ clear k (2 ^ r) ∧ clear 7 (band k q r) := by
    rw [clear_add, clear_congr (inherited k q r), clear_congr (band_congr hk hq)]
  have clear_band_codes (k q r : ℕ) : clear 7 (band k q r) ↔ ∃ t < 128, band k q r = word 7 t := by
    rw [clear_iff_code, Nat.mod_eq_of_lt (show band k q r < 3 ^ 7 from Nat.mod_lt _ (by decide))]
    rfl
  have phase_mod (q r : ℕ) (hq : q = 1 ∨ q = 2) : (q * 2 ^ r) % 3 = 1 ∨ (q * 2 ^ r) % 3 = 2 := by
    have h := powers_two_mod_three r
    rcases hq with rfl|rfl <;> omega
  have compressed_band {k q r : ℕ} (hk : 8 ≤ k) (hq : q = 1 ∨ q = 2) (hz : 2 ^ r / 3 ^ (k + 1) % 3 = 0)
      (hc : clear 7 (band k q r)) : ∃ e < 64, band k q r = word 7 (insertSecond ((q * 2 ^ r) % 3-1) e) := by
    obtain ⟨t, ht, eqn⟩ := (clear_band_codes k q r).1 hc
    have d := digit_congr (band_congr (r:=r) hk hq) (show 1 < 7 by decide)
    simp only [pow_one, Nat.div_div_eq_div_mul, ← pow_succ] at d
    rw [shifted_digit _ _ _ hk hq, eqn, word_second, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at d
    have fixed : t / 2 % 2 = (q * 2 ^ r) % 3-1 := by omega
    obtain ⟨e, he, hr⟩ := restore_code ht fixed
    exact ⟨e, he, hr ▸ eqn⟩
  have sufficiency : H1 → H2 → OMA.R_OeisA104320_conjecture_R1_H2_R1.H1 := by
    intro single both k q r hk hq hr hlarge hcut
    change 0 < OeisA104320.a (offsetIndex k q r)
    apply (count_zero_iff _).2
    by_cases survive : clear (k + 7) (2 ^ (offsetIndex k q r))
    · obtain ⟨lo, hi⟩ := (clear_low_band (by omega) hq).1 survive
      obtain codes := clear_code _ _ lo
      apply (zero_above survive).2
      by_cases hz : 2 ^ r / 3 ^ (k + 1) % 3 = 0
      · exact both k q r hk hq hr hlarge hcut hz codes (compressed_band (by omega) hq hz hi)
      · have pick := only_remaining (by omega : 8 ≤ k) hq hz (survive (k + 1) (by omega))
        subst q
        exact single k r hk hr hlarge hcut hz codes ((clear_band_codes _ _ _).1 hi)
    · exact bad_has_zero (length_after k q r hk (by rcases hq with rfl|rfl <;> decide)) survive
  have higher_of_parent (h : OMA.R_OeisA104320_conjecture_R1_H2_R1.H1)
      {k q r : ℕ} (hk : 45 ≤ k) (hq : q = 1 ∨ q = 2) (hr : r ≤ 3 ^ k) (hlarge : 3 ^ k ≤ 2 ^ r)
      (cut : 2 * 3 ^ 45 < offsetIndex k q r) (lo : ∃ b < 2 ^ k, 2 ^ r % 3 ^ k = word k b)
      (hi : ∃ t < 128, band k q r = word 7 t) :
      0 ∈ Nat.digits 3 (2 ^ (offsetIndex k q r) / 3 ^ (k + 7)) := by
    have allClear := (clear_low_band (by omega : 8 ≤ k) hq).2 ⟨(clear_iff_code _ _).2 lo, (clear_band_codes _ _ _).2 hi⟩
    exact (zero_above allClear).1 ((count_zero_iff _).1 (h k q r hk hq hr hlarge cut))
  have residuals_iff : OMA.R_OeisA104320_conjecture_R1_H2_R1.H1 ↔ H1 ∧ H2 := by
    refine ⟨?_, fun hh => sufficiency hh.1 hh.2⟩
    intro hp; constructor
    · intro k r hk hr hl cut _ lo hi
      exact higher_of_parent hp hk (remaining_cases k r) hr hl cut lo hi
    · intro k q r hk hq hr hl cut _ lo hi
      obtain ⟨e, he, word_eq⟩ := hi
      exact higher_of_parent hp hk hq hr hl cut lo ⟨_, insert_bound (by omega) he, word_eq⟩
  exact ⟨residuals_iff, count_words, fixed_second_count, both_survive_iff⟩

theorem main : H1 → H2 → OMA.R_OeisA104320_conjecture_R1_H2_R1.H1 :=
  fun single both => right_screen.1.2 ⟨single, both⟩

theorem residuals_iff : OMA.R_OeisA104320_conjecture_R1_H2_R1.H1 ↔ H1 ∧ H2 := right_screen.1

end OMA.R_OeisA104320_conjecture_R1_H2_R1_H1_R1
