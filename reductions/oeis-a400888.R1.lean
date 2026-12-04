import OMAStatements.S_oeis_a400888

/-!
# Reduction oeis-a400888.R1: Gosper-Lafitte block family and resultant analysis

For every `m ≥ 1` and `s ≥ 1`, let `n(m, s) = (4 ^ s - 1) * 2 ^ (m - 1) - 2`.
- `H1` states the combinatorial column-word evaluation of the Gosper-Lafitte triangle at `n(m, s)`:
  `V (n(m, s))` consists of `s - 1` blocks `0^m 1^m` followed by `0^m 1^(m - 1)`.
- `H2` isolates the remaining Stern-vector coprimality claim on the sparse congruence class
  `m ≡ 1717 (mod 2710)`.

In `main`, we prove symbolic `sternVector` and `List.count` formulas for `s = 1, 2, 4` and use
explicit polynomial Bezout identities over `ℤ[m]` (with resultants `2`, `10`, and `1084 = 4 * 271`)
to resolve unconditionally from `H1` every positive integer `m` outside `m ≡ 1717 (mod 2710)`
(2709 out of every 2710 positive integers, including `m = 1`, all even `m ≥ 2`, all odd
`m ≢ 7 (mod 10)`, and all odd `m ≡ 7 (mod 10)` with `m ≢ 91 (mod 271)`).
-/

-- Credit: @csjune

namespace OMA.R_oeis_a400888_R1

/-- Combinatorial Gosper-Lafitte column-word evaluation on `n(m, s) = (4 ^ s - 1) * 2 ^ (m - 1) - 2`. -/
def H1 : Prop :=
  ∀ m s : ℕ, 1 ≤ m → 1 ≤ s →
    OMA.S_oeis_a400888.V ((4 ^ s - 1) * 2 ^ (m - 1) - 2) =
      (List.replicate (s - 1) (List.replicate m 0 ++ List.replicate m 1)).flatten ++
        (List.replicate m 0 ++ List.replicate (m - 1) 1)

/-- Stern-vector coprimality on the sparse exceptional congruence class `m ≡ 1717 (mod 2710)`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 2710 = 1717 →
    ∃ s : ℕ, 1 ≤ s ∧
      let w :=
        (List.replicate (s - 1) (List.replicate m 0 ++ List.replicate m 1)).flatten ++
          (List.replicate m 0 ++ List.replicate (m - 1) 1)
      Int.gcd
        (((OMA.S_oeis_a400888.sternVector w).1 : ℤ) - (w.count 0 : ℤ))
        (((OMA.S_oeis_a400888.sternVector w).2 : ℤ) + (w.count 1 : ℤ)) = m

lemma foldl_rep_zero (m p q : ℕ) :
    List.foldl (fun (pq : ℕ × ℕ) (b : ℕ) => if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2))
      (p, q) (List.replicate m 0) = (p, q + m * p) := by
  induction m generalizing p q with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [Nat.zero_ne_one, ↓reduceIte]
    rw [ih]
    simp only [Prod.mk.injEq, true_and]
    ring

lemma foldl_rep_one (m p q : ℕ) :
    List.foldl (fun (pq : ℕ × ℕ) (b : ℕ) => if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2))
      (p, q) (List.replicate m 1) = (p + m * q, q) := by
  induction m generalizing p q with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    simp only [↓reduceIte]
    rw [ih]
    simp only [Prod.mk.injEq, and_true]
    ring

lemma foldl_block (m p q : ℕ) :
    List.foldl (fun (pq : ℕ × ℕ) (b : ℕ) => if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2))
      (p, q) (List.replicate m 0 ++ List.replicate m 1) =
      (p + m * (q + m * p), q + m * p) := by
  rw [List.foldl_append, foldl_rep_zero, foldl_rep_one]

lemma foldl_tail (m p q : ℕ) :
    List.foldl (fun (pq : ℕ × ℕ) (b : ℕ) => if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2))
      (p, q) (List.replicate m 0 ++ List.replicate (m - 1) 1) =
      (p + (m - 1) * (q + m * p), q + m * p) := by
  rw [List.foldl_append, foldl_rep_zero, foldl_rep_one]

lemma count_zero_block (m : ℕ) :
    (List.replicate m (0 : ℕ) ++ List.replicate m 1).count 0 = m := by
  rw [List.count_append, List.count_replicate, List.count_replicate]
  simp

lemma count_one_block (m : ℕ) :
    (List.replicate m (0 : ℕ) ++ List.replicate m 1).count 1 = m := by
  rw [List.count_append, List.count_replicate, List.count_replicate]
  simp

lemma count_zero_tail (m : ℕ) :
    (List.replicate m (0 : ℕ) ++ List.replicate (m - 1) 1).count 0 = m := by
  rw [List.count_append, List.count_replicate, List.count_replicate]
  simp

lemma count_one_tail (m : ℕ) :
    (List.replicate m (0 : ℕ) ++ List.replicate (m - 1) 1).count 1 = m - 1 := by
  rw [List.count_append, List.count_replicate, List.count_replicate]
  simp

lemma odd_pow_emod (x : ℤ) (hx : x % 2 = 1) (k : ℕ) : (x ^ k) % 2 = 1 := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, Int.mul_emod, ih, hx]
    norm_num

lemma gcd_eq_one_of_dvd_prime_check {U V : ℤ} (hV : V ≠ 0)
    (hno : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ U → (p : ℤ) ∣ V → False) :
    Int.gcd U V = 1 := by
  have _hpos : 0 < Int.gcd U V := Int.gcd_pos_of_ne_zero_right U hV
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpz : (p : ℤ) ∣ (Int.gcd U V : ℤ) := Int.natCast_dvd_natCast.mpr hpd
  exact hno p hp (dvd_trans hpz (Int.gcd_dvd_left U V)) (dvd_trans hpz (Int.gcd_dvd_right U V))

lemma gcd_s1_even (m : ℕ) (heven : m % 2 = 0) :
    Int.gcd ((m : ℤ) * ((m : ℤ) - 1)) ((m : ℤ) * 2) = m := by
  rw [Int.gcd_mul_left, Int.natAbs_natCast]
  have hg : Int.gcd ((m : ℤ) - 1) 2 = 1 := by
    refine gcd_eq_one_of_dvd_prime_check (by norm_num) fun p hp hpU hpV => ?_
    have hp2 : p ∣ 2 := Int.natCast_dvd_natCast.mp hpV
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    have hge2 : 2 ≤ p := hp.two_le
    obtain rfl : p = 2 := by omega
    obtain ⟨c, hc⟩ := hpU
    omega
  rw [hg, mul_one]

lemma gcd_s2_odd (m : ℕ) (hodd : m % 2 = 1) (hmod5 : m % 5 ≠ 2) :
    Int.gcd ((m : ℤ) * ((m : ℤ) ^ 3 + 2 * (m : ℤ) - 2))
      ((m : ℤ) * ((m : ℤ) ^ 2 + (m : ℤ) + 4)) = m := by
  rw [Int.gcd_mul_left, Int.natAbs_natCast]
  set x : ℤ := (m : ℤ)
  set U : ℤ := x ^ 3 + 2 * x - 2
  set V : ℤ := x ^ 2 + x + 4
  have hVpos : V ≠ 0 := by positivity
  have hg : Int.gcd U V = 1 := by
    refine gcd_eq_one_of_dvd_prime_check hVpos fun p hp hpU hpV => ?_
    have hbez10 : (3 + x) * U + (4 - 2 * x - x ^ 2) * V = 10 := by
      dsimp only [U, V]
      ring
    have hdvd10z : (p : ℤ) ∣ 10 := by
      rw [← hbez10]
      exact dvd_add (dvd_mul_of_dvd_right hpU _) (dvd_mul_of_dvd_right hpV _)
    have hp10 : p ∣ 2 * 5 := Int.natCast_dvd_natCast.mp hdvd10z
    rcases hp.dvd_mul.mp hp10 with hp2 | hp5
    · have hp_eq : p = 2 := ((by norm_num : Nat.Prime 2).dvd_iff_eq hp.ne_one).mp hp2 |>.symm
      subst hp_eq
      have hx2 : x % 2 = 1 := by omega
      have h3 : (x ^ 3) % 2 = 1 := odd_pow_emod x hx2 3
      obtain ⟨c, hc⟩ := hpU
      have hU2 : U = x ^ 3 + 2 * x - 2 := rfl
      omega
    · have hp_eq : p = 5 := ((by norm_num : Nat.Prime 5).dvd_iff_eq hp.ne_one).mp hp5 |>.symm
      subst hp_eq
      have hbezlin : (-1 : ℤ) * U + (x - 1) * V = x - 2 := by
        dsimp only [U, V]
        ring
      have hdvd5 : (5 : ℤ) ∣ x - 2 := by
        rw [← hbezlin]
        exact dvd_add (dvd_mul_of_dvd_right hpU _) (dvd_mul_of_dvd_right hpV _)
      obtain ⟨c, hc⟩ := hdvd5
      omega
  rw [hg, mul_one]

lemma gcd_s4_odd (m : ℕ) (hodd : m % 2 = 1) (hmod271 : m % 271 ≠ 91) :
    Int.gcd
      ((m : ℤ) * ((m : ℤ) ^ 7 + 6 * (m : ℤ) ^ 5 + 10 * (m : ℤ) ^ 3 + 4 * (m : ℤ) - 4))
      ((m : ℤ) * ((m : ℤ) ^ 6 + (m : ℤ) ^ 5 + 6 * (m : ℤ) ^ 4 + 5 * (m : ℤ) ^ 3 +
        10 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 8)) = m := by
  rw [Int.gcd_mul_left, Int.natAbs_natCast]
  set x : ℤ := (m : ℤ)
  set U : ℤ := x ^ 7 + 6 * x ^ 5 + 10 * x ^ 3 + 4 * x - 4
  set V : ℤ := x ^ 6 + x ^ 5 + 6 * x ^ 4 + 5 * x ^ 3 + 10 * x ^ 2 + 6 * x + 8
  have hVpos : V ≠ 0 := by positivity
  have hg : Int.gcd U V = 1 := by
    refine gcd_eq_one_of_dvd_prime_check hVpos fun p hp hpU hpV => ?_
    have hbez1084 :
        (237 + 330 * x + 317 * x ^ 2 + 251 * x ^ 3 + 80 * x ^ 4 + 48 * x ^ 5) * U +
          (254 - 144 * x - 216 * x ^ 2 - 146 * x ^ 3 - 219 * x ^ 4 - 32 * x ^ 5 - 48 * x ^ 6) * V =
          1084 := by
      dsimp only [U, V]
      ring
    have hdvd1084z : (p : ℤ) ∣ 1084 := by
      rw [← hbez1084]
      exact dvd_add (dvd_mul_of_dvd_right hpU _) (dvd_mul_of_dvd_right hpV _)
    have hp1084 : p ∣ 4 * 271 := Int.natCast_dvd_natCast.mp hdvd1084z
    rcases hp.dvd_mul.mp hp1084 with hp4 | hp271
    · have hp2 : p ∣ 2 := by
        rcases hp.dvd_mul.mp (show p ∣ 2 * 2 from hp4) with h | h <;> exact h
      have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      have hge2 : 2 ≤ p := hp.two_le
      obtain rfl : p = 2 := by omega
      have hx2 : x % 2 = 1 := by omega
      have h7 := odd_pow_emod x hx2 7
      have h5 := odd_pow_emod x hx2 5
      have h3 := odd_pow_emod x hx2 3
      obtain ⟨c, hc⟩ := hpU
      have hUdef : U = x ^ 7 + 6 * x ^ 5 + 10 * x ^ 3 + 4 * x - 4 := rfl
      omega
    · have hp271_prime : Nat.Prime 271 := by norm_num
      have hp_eq : p = 271 := (hp271_prime.dvd_iff_eq hp.ne_one).mp hp271 |>.symm
      subst hp_eq
      have hbezlin :
          (6 + 3 * x + 4 * x ^ 2 + x ^ 3 + x ^ 4) * U +
            (4 - 6 * x - 4 * x ^ 3 - x ^ 5) * V = -4 * (3 * x - 2) := by
        dsimp only [U, V]
        ring
      have hdvdlin : (271 : ℤ) ∣ -4 * (3 * x - 2) := by
        rw [← hbezlin]
        exact dvd_add (dvd_mul_of_dvd_right hpU _) (dvd_mul_of_dvd_right hpV _)
      obtain ⟨c, hc⟩ := hdvdlin
      have hmod : x % 271 = 91 := by
        have h1 : 272 * (3 * x - 2) = (-68 * c) * 271 := by linarith
        have h2 : 3 * x - 2 = (-68 * c - (3 * x - 2)) * 271 := by linarith
        omega
      omega
  rw [hg, mul_one]

lemma eval_a_s1 (h1 : H1) (m : ℕ) (hm : 1 ≤ m) (heven : m % 2 = 0) :
    OMA.S_oeis_a400888.a ((4 ^ 1 - 1) * 2 ^ (m - 1) - 2) = m := by
  unfold OMA.S_oeis_a400888.a
  rw [h1 m 1 hm (le_refl 1)]
  simp only [Nat.sub_self, List.replicate_zero, List.flatten_nil, List.nil_append]
  unfold OMA.S_oeis_a400888.sternVector
  rw [foldl_tail, count_zero_tail, count_one_tail]
  have hpe : ((1 + (m - 1) * (1 + m * 1) : ℕ) : ℤ) - (m : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    zify [hm]
    ring
  have hqf : ((1 + m * 1 : ℕ) : ℤ) + ((m - 1 : ℕ) : ℤ) = (m : ℤ) * 2 := by
    zify [hm]
    ring
  rw [hpe, hqf]
  exact gcd_s1_even m heven

lemma flatten_rep_one (l : List ℕ) : (List.replicate 1 l).flatten = l := by
  simp

lemma flatten_rep_three (l : List ℕ) : (List.replicate 3 l).flatten = (l ++ l) ++ l := by
  simp [List.replicate_succ, List.append_assoc]

lemma eval_a_s2 (h1 : H1) (m : ℕ) (hm : 1 ≤ m) (hodd : m % 2 = 1) (hmod5 : m % 5 ≠ 2) :
    OMA.S_oeis_a400888.a ((4 ^ 2 - 1) * 2 ^ (m - 1) - 2) = m := by
  unfold OMA.S_oeis_a400888.a
  rw [h1 m 2 hm (by decide), show (2 - 1 : ℕ) = 1 from rfl, flatten_rep_one]
  unfold OMA.S_oeis_a400888.sternVector
  rw [List.foldl_append, foldl_block, foldl_tail]
  rw [List.count_append, count_zero_block, count_zero_tail]
  rw [List.count_append, count_one_block, count_one_tail]
  set p1 := 1 + m * (1 + m * 1)
  set q1 := 1 + m * 1
  have hpe : ((p1 + (m - 1) * (q1 + m * p1) : ℕ) : ℤ) - ((m + m : ℕ) : ℤ) =
      (m : ℤ) * ((m : ℤ) ^ 3 + 2 * (m : ℤ) - 2) := by
    dsimp only [p1, q1]
    zify [hm]
    ring
  have hqf : ((q1 + m * p1 : ℕ) : ℤ) + ((m + (m - 1) : ℕ) : ℤ) =
      (m : ℤ) * ((m : ℤ) ^ 2 + (m : ℤ) + 4) := by
    dsimp only [p1, q1]
    zify [hm]
    ring
  rw [hpe, hqf]
  exact gcd_s2_odd m hodd hmod5

lemma eval_a_s4 (h1 : H1) (m : ℕ) (hm : 1 ≤ m) (hodd : m % 2 = 1)
    (hmod271 : m % 271 ≠ 91) :
    OMA.S_oeis_a400888.a ((4 ^ 4 - 1) * 2 ^ (m - 1) - 2) = m := by
  unfold OMA.S_oeis_a400888.a
  rw [h1 m 4 hm (by decide), show (4 - 1 : ℕ) = 3 from rfl, flatten_rep_three]
  set blk := List.replicate m 0 ++ List.replicate m 1
  set tl := List.replicate m 0 ++ List.replicate (m - 1) 1
  set p1 := 1 + m * (1 + m * 1)
  set q1 := 1 + m * 1
  set p2 := p1 + m * (q1 + m * p1)
  set q2 := q1 + m * p1
  set p3 := p2 + m * (q2 + m * p2)
  set q3 := q2 + m * p2
  let step := fun (pq : ℕ × ℕ) (b : ℕ) => if b = 1 then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2)
  have hf1 : List.foldl step (1, 1) blk = (p1, q1) := foldl_block m 1 1
  have hf2 : List.foldl step (1, 1) (blk ++ blk) = (p2, q2) := by
    rw [List.foldl_append, hf1]
    exact foldl_block m p1 q1
  have hf3 : List.foldl step (1, 1) ((blk ++ blk) ++ blk) = (p3, q3) := by
    rw [List.foldl_append, hf2]
    exact foldl_block m p2 q2
  have hf4 : OMA.S_oeis_a400888.sternVector (((blk ++ blk) ++ blk) ++ tl) =
      (p3 + (m - 1) * (q3 + m * p3), q3 + m * p3) := by
    unfold OMA.S_oeis_a400888.sternVector
    change List.foldl step (1, 1) (((blk ++ blk) ++ blk) ++ tl) = _
    rw [List.foldl_append, hf3]
    exact foldl_tail m p3 q3
  have hc0_2 : (blk ++ blk).count 0 = m + m := by
    rw [List.count_append, count_zero_block]
  have hc0_3 : ((blk ++ blk) ++ blk).count 0 = m + m + m := by
    rw [List.count_append, hc0_2, count_zero_block]
  have hc0 : (((blk ++ blk) ++ blk) ++ tl).count 0 = m + m + m + m := by
    rw [List.count_append, hc0_3, count_zero_tail]
  have hc1_2 : (blk ++ blk).count 1 = m + m := by
    rw [List.count_append, count_one_block]
  have hc1_3 : ((blk ++ blk) ++ blk).count 1 = m + m + m := by
    rw [List.count_append, hc1_2, count_one_block]
  have hc1 : (((blk ++ blk) ++ blk) ++ tl).count 1 = m + m + m + (m - 1) := by
    rw [List.count_append, hc1_3, count_one_tail]
  rw [hf4, hc0, hc1]
  have hpe : ((p3 + (m - 1) * (q3 + m * p3) : ℕ) : ℤ) - ((m + m + m + m : ℕ) : ℤ) =
      (m : ℤ) * ((m : ℤ) ^ 7 + 6 * (m : ℤ) ^ 5 + 10 * (m : ℤ) ^ 3 + 4 * (m : ℤ) - 4) := by
    dsimp only [p3, q3, p2, q2, p1, q1]
    zify [hm]
    ring
  have hqf' : ((q3 + m * p3 : ℕ) : ℤ) + ((m + m + m + (m - 1) : ℕ) : ℤ) =
      (m : ℤ) * ((m : ℤ) ^ 6 + (m : ℤ) ^ 5 + 6 * (m : ℤ) ^ 4 + 5 * (m : ℤ) ^ 3 +
        10 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 8) := by
    dsimp only [p3, q3, p2, q2, p1, q1]
    zify [hm]
    ring
  rw [hpe, hqf']
  exact gcd_s4_odd m hodd hmod271

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400888.main := by
  intro h1 h2 m hmpos
  have hm : 1 ≤ m := hmpos
  by_cases heven : m % 2 = 0
  · exact ⟨(4 ^ 1 - 1) * 2 ^ (m - 1) - 2, eval_a_s1 h1 m hm heven⟩
  · have hodd : m % 2 = 1 := by omega
    by_cases hmod5 : m % 5 = 2
    · by_cases hmod271 : m % 271 = 91
      · have hmod2710 : m % 2710 = 1717 := by omega
        obtain ⟨s, hs, hgs⟩ := h2 m hmod2710
        refine ⟨(4 ^ s - 1) * 2 ^ (m - 1) - 2, ?_⟩
        unfold OMA.S_oeis_a400888.a
        rw [h1 m s hm hs]
        exact hgs
      · exact ⟨(4 ^ 4 - 1) * 2 ^ (m - 1) - 2, eval_a_s4 h1 m hm hodd hmod271⟩
    · exact ⟨(4 ^ 2 - 1) * 2 ^ (m - 1) - 2, eval_a_s2 h1 m hm hodd hmod5⟩

end OMA.R_oeis_a400888_R1
