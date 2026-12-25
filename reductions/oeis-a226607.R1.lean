import OMAStatements.S_oeis_a226607

-- Reduction oeis-a226607.R1 of Lagarias's 3x+k primitive-cycle conjecture (OEIS A226607)
-- Credit: @csjune
-- Proves Lagarias's exact parity-word cycle theorem (1990, Thm. 2.1) and coprimality invariance
-- for T_k, eliminating the dynamical system T_k and PrimPeriodic completely from both hypotheses:
--   H1: For every k > 1 coprime to 6, some binary word w solves the primitive cycle equation.
--   H2: For every k > 0 coprime to 6, the primitive cycle quotients k*c(w)/(2^n - 3^m) are bounded.

namespace OMA.R_oeis_a226607_R1

private lemma coprime_two_of_coprime_six {k : ℕ} (hk6 : Nat.Coprime k 6) : Nat.Coprime k 2 :=
  hk6.coprime_dvd_right (by decide : 2 ∣ 6)

private lemma coprime_three_of_coprime_six {k : ℕ} (hk6 : Nat.Coprime k 6) : Nat.Coprime k 3 :=
  hk6.coprime_dvd_right (by decide : 3 ∣ 6)

private lemma odd_of_coprime_six {k : ℕ} (hk6 : Nat.Coprime k 6) : k % 2 = 1 := by
  have h2 : Nat.Coprime k 2 := coprime_two_of_coprime_six hk6
  have hndvd : ¬ 2 ∣ k := by
    intro h
    have := Nat.dvd_gcd h (dvd_refl 2)
    rw [h2.gcd_eq_one] at this
    omega
  omega

private lemma coprime_T_of_coprime {k x : ℕ} (hk6 : Nat.Coprime k 6) (hxk : Nat.Coprime x k) :
    Nat.Coprime (OMA.S_oeis_a226607.T k x) k := by
  have hk2 : Nat.Coprime 2 k := (coprime_two_of_coprime_six hk6).symm
  have hk3 : Nat.Coprime 3 k := (coprime_three_of_coprime_six hk6).symm
  have hkodd : k % 2 = 1 := odd_of_coprime_six hk6
  unfold OMA.S_oeis_a226607.T
  split_ifs with hev
  · have hmul : 2 * (x / 2) = x := by omega
    have hcop : Nat.Coprime (2 * (x / 2)) k := hmul.symm ▸ hxk
    exact hcop.coprime_dvd_left (dvd_mul_left (x / 2) 2)
  · have hmul : 2 * ((3 * x + k) / 2) = 3 * x + k := by omega
    have h3x : Nat.Coprime (3 * x) k := hk3.mul_left hxk
    have hadd : Nat.Coprime (3 * x + k) k := by
      show (3 * x + k).gcd k = 1
      rw [Nat.gcd_add_self_left]
      exact h3x
    have hcop : Nat.Coprime (2 * ((3 * x + k) / 2)) k := hmul.symm ▸ hadd
    exact hcop.coprime_dvd_left (dvd_mul_left ((3 * x + k) / 2) 2)

private lemma coprime_iter_of_coprime {k x : ℕ} (hk6 : Nat.Coprime k 6) (hxk : Nat.Coprime x k)
    (i : ℕ) : Nat.Coprime ((OMA.S_oeis_a226607.T k)^[i] x) k := by
  induction i with
  | zero => simpa using hxk
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact coprime_T_of_coprime hk6 ih

private lemma foldl_snd (w : List Bool) (c i : ℕ) :
    (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (c, i)).2 =
    i + w.length := by
  induction w generalizing c i with
  | nil => simp
  | cons b ws ih =>
    cases b <;> simp only [List.foldl_cons, List.length_cons, Bool.false_eq_true, ↓reduceIte]
    · rw [ih]; omega
    · rw [ih]; omega

private lemma foldl_fst_shift (w : List Bool) (c i : ℕ) :
    (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (c, i)).1 =
    3 ^ w.count true * c +
      2 ^ i * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
        if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
  induction w generalizing c i with
  | nil => simp
  | cons b ws ih =>
    cases b
    · simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte, List.count_cons,
        beq_iff_eq, add_zero]
      rw [ih c (i + 1), ih 0 1]
      ring
    · simp only [List.foldl_cons, ↓reduceIte, List.count_cons, beq_self_eq_true]
      rw [ih (3 * c + 2 ^ i) (i + 1), ih (3 * 0 + 2 ^ 0) 1]
      ring

private lemma foldl_cons_false (w : List Bool) :
    ((false :: w).foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 =
    2 * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
  simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
  rw [foldl_fst_shift w 0 1]
  ring

private lemma foldl_cons_true (w : List Bool) :
    ((true :: w).foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 =
    3 ^ w.count true +
      2 * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
        if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
  simp only [List.foldl_cons, ↓reduceIte]
  rw [foldl_fst_shift w (3 * 0 + 2 ^ 0) 1]
  ring

private lemma foldl_append_false (w : List Bool) :
    ((w ++ [false]).foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 =
    (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
  simp [List.foldl_append]

private lemma foldl_append_true (w : List Bool) :
    ((w ++ [true]).foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 =
    3 * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 +
      2 ^ w.length := by
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
  rw [foldl_snd w 0 0, zero_add]

private lemma foldl_pos_of_count_pos {w : List Bool} (h : 0 < w.count true) :
    0 < (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
  induction w with
  | nil => simp at h
  | cons b ws ih =>
    cases b
    · rw [foldl_cons_false]
      simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq] at h
      have := ih h
      omega
    · rw [foldl_cons_true]
      have h3 : 0 < 3 ^ ws.count true := by positivity
      omega

private lemma foldl_eq_zero_of_count_zero {w : List Bool} (h : w.count true = 0) :
    (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
      if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 = 0 := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    cases b
    · rw [foldl_cons_false]
      simp only [List.count_cons, Bool.false_eq_true, beq_iff_eq] at h
      rw [ih h, mul_zero]
    · simp at h

private lemma cycle_eq_rotate_step {k x : ℕ} (hk6 : Nat.Coprime k 6) (b : Bool) (w : List Bool)
    (hgt : 3 ^ (b :: w).count true < 2 ^ (b :: w).length)
    (heq : (2 ^ (b :: w).length - 3 ^ (b :: w).count true) * x =
      k * ((b :: w).foldl (fun (p : ℕ × ℕ) (c : Bool) =>
        if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1) :
    (2 ^ (w ++ [b]).length - 3 ^ (w ++ [b]).count true) * OMA.S_oeis_a226607.T k x =
      k * ((w ++ [b]).foldl (fun (p : ℕ × ℕ) (c : Bool) =>
        if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
  have hkodd : k % 2 = 1 := odd_of_coprime_six hk6
  have hlen : (w ++ [b]).length = w.length + 1 := by simp
  have h2pow : 2 ^ (w.length + 1) % 2 = 0 := by
    rw [pow_succ]
    omega
  have h3odd : ∀ m : ℕ, 3 ^ m % 2 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      omega
  cases b
  · have hcnt1 : (false :: w).count true = w.count true := by simp
    have hcnt2 : (w ++ [false]).count true = w.count true := by simp
    rw [List.length_cons, hcnt1] at heq hgt
    rw [foldl_cons_false] at heq
    rw [hlen, hcnt2, foldl_append_false]
    have hdiff_odd : (2 ^ (w.length + 1) - 3 ^ w.count true) % 2 = 1 := by
      have h3 := h3odd (w.count true)
      omega
    have hx_even : x % 2 = 0 := by
      have hmod := congrArg (· % 2) heq
      have hlhs : ((2 ^ (w.length + 1) - 3 ^ w.count true) * x) % 2 = x % 2 := by
        rw [Nat.mul_mod, hdiff_odd, one_mul, Nat.mod_mod]
      have hrhs : (k * (2 * (w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
          if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1)) % 2 = 0 := by
        rw [Nat.mul_mod]
        simp
      omega
    have hT : OMA.S_oeis_a226607.T k x = x / 2 := by
      unfold OMA.S_oeis_a226607.T
      simp [hx_even]
    rw [hT]
    have hmul : 2 * ((2 ^ (w.length + 1) - 3 ^ w.count true) * (x / 2)) =
        2 * (k * (w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
          if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1) := by
      have hx2 : 2 * (x / 2) = x := by omega
      calc 2 * ((2 ^ (w.length + 1) - 3 ^ w.count true) * (x / 2))
          = (2 ^ (w.length + 1) - 3 ^ w.count true) * (2 * (x / 2)) := by ring
        _ = (2 ^ (w.length + 1) - 3 ^ w.count true) * x := by rw [hx2]
        _ = k * (2 * (w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
              if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1) := heq
        _ = 2 * (k * (w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
              if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1) := by ring
    omega
  · have hcnt1 : (true :: w).count true = w.count true + 1 := by simp
    have hcnt2 : (w ++ [true]).count true = w.count true + 1 := by simp
    rw [List.length_cons, hcnt1] at heq hgt
    rw [foldl_cons_true] at heq
    rw [hlen, hcnt2, foldl_append_true]
    have hdiff_odd : (2 ^ (w.length + 1) - 3 ^ (w.count true + 1)) % 2 = 1 := by
      have h3 := h3odd (w.count true + 1)
      omega
    have hx_odd : x % 2 = 1 := by
      have h3 := h3odd (w.count true)
      have hmod := congrArg (· % 2) heq
      have hlhs : ((2 ^ (w.length + 1) - 3 ^ (w.count true + 1)) * x) % 2 = x % 2 := by
        rw [Nat.mul_mod, hdiff_odd, one_mul, Nat.mod_mod]
      have hrhs : (k * (3 ^ w.count true + 2 * (w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
          if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1)) % 2 = 1 := by
        rw [Nat.mul_mod, hkodd, one_mul, Nat.mod_mod]
        omega
      omega
    have hT : OMA.S_oeis_a226607.T k x = (3 * x + k) / 2 := by
      unfold OMA.S_oeis_a226607.T
      simp [hx_odd]
    rw [hT]
    have h2T : 2 * ((3 * x + k) / 2) = 3 * x + k := by omega
    have hmul : 2 * ((2 ^ (w.length + 1) - 3 ^ (w.count true + 1)) * ((3 * x + k) / 2)) =
        2 * (k * (3 * (w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
          if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 +
          2 ^ w.length)) := by
      zify [le_of_lt hgt] at heq ⊢
      have h2Tz : (2 : ℤ) * (((3 * x + k) / 2 : ℕ) : ℤ) = 3 * (x : ℤ) + (k : ℤ) := by
        exact_mod_cast h2T
      have hpow2 : (2 : ℤ) ^ (w.length + 1) = 2 * (2 : ℤ) ^ w.length := by ring
      have hpow3 : (3 : ℤ) ^ (w.count true + 1) = 3 * (3 : ℤ) ^ w.count true := by ring
      calc (2 : ℤ) * (((2 : ℤ) ^ (w.length + 1) - (3 : ℤ) ^ (w.count true + 1)) *
              (((3 * x + k) / 2 : ℕ) : ℤ))
          = ((2 : ℤ) ^ (w.length + 1) - (3 : ℤ) ^ (w.count true + 1)) *
              ((2 : ℤ) * (((3 * x + k) / 2 : ℕ) : ℤ)) := by ring
        _ = ((2 : ℤ) ^ (w.length + 1) - (3 : ℤ) ^ (w.count true + 1)) * (3 * (x : ℤ) + (k : ℤ)) := by
              rw [h2Tz]
        _ = 3 * (((2 : ℤ) ^ (w.length + 1) - (3 : ℤ) ^ (w.count true + 1)) * (x : ℤ)) +
              ((2 : ℤ) ^ (w.length + 1) - (3 : ℤ) ^ (w.count true + 1)) * (k : ℤ) := by ring
        _ = 3 * ((k : ℤ) * ((3 : ℤ) ^ w.count true +
              2 * ((w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
                if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 : ℤ))) +
              ((2 : ℤ) ^ (w.length + 1) - (3 : ℤ) ^ (w.count true + 1)) * (k : ℤ) := by rw [heq]
        _ = (2 : ℤ) * ((k : ℤ) * (3 * ((w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
              if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 : ℤ) +
              (2 : ℤ) ^ w.length)) := by rw [hpow2, hpow3]; ring
    omega

private lemma cycle_eq_rotate_iter {k : ℕ} (hk6 : Nat.Coprime k 6) (u v : List Bool) (x : ℕ)
    (hgt : 3 ^ (u ++ v).count true < 2 ^ (u ++ v).length)
    (heq : (2 ^ (u ++ v).length - 3 ^ (u ++ v).count true) * x =
      k * ((u ++ v).foldl (fun (p : ℕ × ℕ) (c : Bool) =>
        if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1) :
    (2 ^ (v ++ u).length - 3 ^ (v ++ u).count true) *
      (OMA.S_oeis_a226607.T k)^[u.length] x =
      k * ((v ++ u).foldl (fun (p : ℕ × ℕ) (c : Bool) =>
        if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
  induction u generalizing v x with
  | nil => simpa using heq
  | cons b us ih =>
    have hstep := cycle_eq_rotate_step hk6 b (us ++ v) hgt heq
    have hassoc : (us ++ v) ++ [b] = us ++ (v ++ [b]) := List.append_assoc us v [b]
    rw [hassoc] at hstep
    have hgt' : 3 ^ (us ++ (v ++ [b])).count true < 2 ^ (us ++ (v ++ [b])).length := by
      have hlen : (us ++ (v ++ [b])).length = ((b :: us) ++ v).length := by simp; omega
      have hcnt : (us ++ (v ++ [b])).count true = ((b :: us) ++ v).count true := by
        cases b <;> simp [List.count_append, Nat.add_assoc, Nat.add_comm]
      rw [hlen, hcnt]
      exact hgt
    have hres := ih (v ++ [b]) (OMA.S_oeis_a226607.T k x) hgt' hstep
    have hlen_u : (b :: us).length = us.length + 1 := rfl
    rw [hlen_u, Function.iterate_succ_apply]
    simpa [List.append_assoc] using hres

private lemma periodic_of_cycle_eq {k x : ℕ} (hk6 : Nat.Coprime k 6) (w : List Bool)
    (hgt : 3 ^ w.count true < 2 ^ w.length)
    (heq : (2 ^ w.length - 3 ^ w.count true) * x =
      k * (w.foldl (fun (p : ℕ × ℕ) (c : Bool) =>
        if c then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1) :
    (OMA.S_oeis_a226607.T k)^[w.length] x = x := by
  have hrot := cycle_eq_rotate_iter hk6 w [] x (by simpa using hgt) (by simpa using heq)
  simp only [List.nil_append] at hrot
  have hpos : 0 < 2 ^ w.length - 3 ^ w.count true := by omega
  have hmul : (2 ^ w.length - 3 ^ w.count true) * (OMA.S_oeis_a226607.T k)^[w.length] x =
      (2 ^ w.length - 3 ^ w.count true) * x := hrot.trans heq.symm
  exact Nat.eq_of_mul_eq_mul_left hpos hmul

private lemma exists_parity_word {k : ℕ} (hk6 : Nat.Coprime k 6) (x n : ℕ) :
    ∃ w : List Bool, w.length = n ∧
      2 ^ n * (OMA.S_oeis_a226607.T k)^[n] x =
        3 ^ w.count true * x +
          k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
            if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
  have hkodd : k % 2 = 1 := odd_of_coprime_six hk6
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨w, hlen, heq⟩ := ih
    rw [Function.iterate_succ_apply']
    set y := (OMA.S_oeis_a226607.T k)^[n] x
    by_cases hy : y % 2 = 0
    · refine ⟨w ++ [false], by simp [hlen], ?_⟩
      have hT : OMA.S_oeis_a226607.T k y = y / 2 := by
        unfold OMA.S_oeis_a226607.T
        simp [hy]
      rw [hT, foldl_append_false]
      have hcnt : (w ++ [false]).count true = w.count true := by simp
      rw [hcnt]
      have hy2 : 2 * (y / 2) = y := by omega
      calc 2 ^ (n + 1) * (y / 2)
          = 2 ^ n * (2 * (y / 2)) := by ring
        _ = 2 ^ n * y := by rw [hy2]
        _ = 3 ^ w.count true * x +
              k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
                if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := heq
    · refine ⟨w ++ [true], by simp [hlen], ?_⟩
      have hT : OMA.S_oeis_a226607.T k y = (3 * y + k) / 2 := by
        unfold OMA.S_oeis_a226607.T
        simp [hy]
      rw [hT, foldl_append_true, hlen]
      have hcnt : (w ++ [true]).count true = w.count true + 1 := by simp
      rw [hcnt]
      have h2T : 2 * ((3 * y + k) / 2) = 3 * y + k := by omega
      calc 2 ^ (n + 1) * ((3 * y + k) / 2)
          = 2 ^ n * (2 * ((3 * y + k) / 2)) := by ring
        _ = 2 ^ n * (3 * y + k) := by rw [h2T]
        _ = 3 * (2 ^ n * y) + k * 2 ^ n := by ring
        _ = 3 * (3 ^ w.count true * x +
              k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
                if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1) +
              k * 2 ^ n := by rw [heq]
        _ = 3 ^ (w.count true + 1) * x +
              k * (3 * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
                if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 +
                2 ^ n) := by ring

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → Nat.Coprime k 6 →
    ∃ w : List Bool, 0 < w.count true ∧ 3 ^ w.count true < 2 ^ w.length ∧
      (2 ^ w.length - 3 ^ w.count true) ∣
        k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
          if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 ∧
      Nat.Coprime
        (k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
          if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 /
          (2 ^ w.length - 3 ^ w.count true)) k

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Nat.Coprime k 6 →
    ∃ B : ℕ, ∀ w : List Bool, 0 < w.count true → 3 ^ w.count true < 2 ^ w.length →
      (2 ^ w.length - 3 ^ w.count true) ∣
        k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
          if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 →
      Nat.Coprime
        (k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
          if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 /
          (2 ^ w.length - 3 ^ w.count true)) k →
      k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
        if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 /
        (2 ^ w.length - 3 ^ w.count true) ≤ B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226607.main := by
  intro h1 h2 k hkpos hk6
  constructor
  · by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, by omega, ⟨2, by omega, by decide⟩, fun i => by simp⟩
    · obtain ⟨w, hcnt, hgt, hdvd, hcop⟩ := h1 k (by omega) hk6
      let d := 2 ^ w.length - 3 ^ w.count true
      let c := (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
        if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1
      let x := k * c / d
      have hd_pos : 0 < d := by omega
      have hc_pos : 0 < c := foldl_pos_of_count_pos hcnt
      have heq : d * x = k * c := Nat.mul_div_cancel' hdvd
      have hx_pos : 0 < x := by
        by_contra h0
        have hx0 : x = 0 := Nat.eq_zero_of_not_pos h0
        rw [hx0, mul_zero] at heq
        have hkc : 0 < k * c := Nat.mul_pos hkpos hc_pos
        omega
      have hlen_pos : 0 < w.length := by
        have hle := List.count_le_length (l := w) (a := true)
        omega
      have hper : (OMA.S_oeis_a226607.T k)^[w.length] x = x :=
        periodic_of_cycle_eq hk6 w hgt heq
      exact ⟨x, hx_pos, ⟨w.length, hlen_pos, hper⟩, coprime_iter_of_coprime hk6 hcop⟩
  · obtain ⟨B, hB⟩ := h2 k hkpos hk6
    refine (Set.finite_Iic B).subset ?_
    intro x hx
    obtain ⟨hxpos, ⟨n, hnpos, hper⟩, hcop_all⟩ := hx
    have hcop0 : Nat.Coprime x k := by
      simpa using hcop_all 0
    obtain ⟨w, hlen, heq⟩ := exists_parity_word hk6 x n
    rw [hper, ← hlen] at heq
    have hcnt_pos : 0 < w.count true := by
      by_contra h0
      have hcz : w.count true = 0 := by omega
      have hfz := foldl_eq_zero_of_count_zero hcz
      rw [hcz, hfz, pow_zero, one_mul, mul_zero, add_zero] at heq
      have h2n : 2 ≤ 2 ^ w.length := by
        have : 1 ≤ w.length := by omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) this
      nlinarith
    have hc_pos : 0 < (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
        if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 :=
      foldl_pos_of_count_pos hcnt_pos
    have hkc_pos : 0 < k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
        if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 :=
      Nat.mul_pos hkpos hc_pos
    have hgt : 3 ^ w.count true < 2 ^ w.length := by
      by_contra hle
      have hle' : 2 ^ w.length ≤ 3 ^ w.count true := by omega
      have hmul : 2 ^ w.length * x ≤ 3 ^ w.count true * x := Nat.mul_le_mul_right x hle'
      omega
    have hsub : (2 ^ w.length - 3 ^ w.count true) * x =
        k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
          if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 := by
      rw [Nat.sub_mul]
      omega
    have hdvd : (2 ^ w.length - 3 ^ w.count true) ∣
        k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
          if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 :=
      ⟨x, hsub.symm⟩
    have hx_eq : k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
        if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 /
        (2 ^ w.length - 3 ^ w.count true) = x := by
      rw [← hsub, Nat.mul_div_cancel_left x (by omega : 0 < 2 ^ w.length - 3 ^ w.count true)]
    have hcop_div : Nat.Coprime
        (k * (w.foldl (fun (p : ℕ × ℕ) (b : Bool) =>
          if b then (3 * p.1 + 2 ^ p.2, p.2 + 1) else (p.1, p.2 + 1)) (0, 0)).1 /
          (2 ^ w.length - 3 ^ w.count true)) k := by
      rw [hx_eq]
      exact hcop0
    have hleB := hB w hcnt_pos hgt hdvd hcop_div
    rw [hx_eq] at hleB
    exact hleB

end OMA.R_oeis_a226607_R1
