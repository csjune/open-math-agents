import OMAStatements.S_mo_159600

namespace OMA_mo_159600_Proof

open OMA.S_mo_159600
open scoped BigOperators

/-! ### Definitions (hoisted before lemmas for parallel elaboration) -/

private def tileToNat {k : ℕ} (v : Fin k → Bool) : ℕ :=
  ∑ d : Fin k, if v d then 2 ^ d.val else 0

private def tryBranch (next : ℕ → ℕ → ℕ → ℕ) (used smask r c n w : ℕ) (s e : Bool) : ℕ :=
  if (Nat.beq r 3 && s) || (Nat.beq c 3 && e) then 0
  else
    let sv : ℕ := if s then 1 else 0
    let ev : ℕ := if e then 1 else 0
    let t := n + (sv <<< 1) + (w <<< 2) + (ev <<< 3)
    if Nat.beq ((used >>> t) &&& 1) 0 then
      next (used ||| (1 <<< t))
        (if Nat.beq n sv then smask else smask ^^^ (1 <<< c))
        (if Nat.beq c 3 then 0 else ev)
    else 0

private def countBT : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 1
  | rem + 1, pos, used, smask, needW =>
    let r := pos >>> 2
    let c := pos &&& 3
    let n := (smask >>> c) &&& 1
    let w := needW &&& 1
    let next := countBT rem (pos + 1)
    tryBranch next used smask r c n w false false +
    tryBranch next used smask r c n w false true +
    tryBranch next used smask r c n w true false +
    tryBranch next used smask r c n w true true

private def ValidSuffix (pos used smask needW : ℕ) (f : Fin 16 → Fin 16) : Prop :=
  (∀ i : Fin 16, i.val < pos → f i = 0) ∧
  (∀ i : Fin 16, pos ≤ i.val → Nat.testBit used (f i).val = false) ∧
  (∀ i j : Fin 16, pos ≤ i.val → pos ≤ j.val → f i = f j → i = j) ∧
  (∀ i : Fin 16, pos ≤ i.val →
    Nat.testBit (f i).val 0 =
      (if h : i.val < pos + 4 then Nat.testBit smask (i.val % 4)
       else Nat.testBit (f ⟨i.val - 4, by omega⟩).val 1) ∧
    Nat.testBit (f i).val 2 =
      (if i.val = pos then Nat.testBit needW 0
       else if i.val % 4 = 0 then false
       else Nat.testBit (f ⟨i.val - 1, by omega⟩).val 3) ∧
    (i.val / 4 = 3 → Nat.testBit (f i).val 1 = false) ∧
    (i.val % 4 = 3 → Nat.testBit (f i).val 3 = false))

private def cell4Equiv : Cell 4 ≃ Fin 16 where
  toFun p := ⟨4 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩)
  left_inv p := by
    ext <;> dsimp <;> omega
  right_inv i := by
    ext; dsimp; omega

private def slot16 (p : Cell 16) (d : ℕ) : ℕ :=
  257 ^ (256 + 8 * (16 * p.1.val + p.2.val) + d)

private def weight16 (p : Cell 16) (t : Fin 256) : ℕ :=
  257 ^ t.val + (∑ d : Fin 8,
    let bit : ℕ := if Nat.testBit t.val d.val then 1 else 0
    match neighbor p d.val with
    | none => (bit + 1) * slot16 p d.val
    | some q => bit * slot16 p d.val + (1 - bit) * slot16 q (opposite d.val))

private def target16 : ℕ := ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val

private def totalWeight16 (f : Cell 16 → Fin 256) : ℕ :=
  ∑ p : Cell 16, weight16 p (f p)

private def bitVal (t : Fin 256) (d : ℕ) : ℕ :=
  if Nat.testBit t.val d then 1 else 0

private def swapPD (x : Cell 16 × Fin 8) : Cell 16 × Fin 8 :=
  match neighbor x.1 x.2.val with
  | none => x
  | some q => (q, ⟨opposite x.2.val, by
      have hd := x.2.isLt
      unfold opposite
      split_ifs <;> omega⟩)

private def slotEquiv : Fin 256 ⊕ (Cell 16 × Fin 8) ≃ Fin (256 + 8 * 256) where
  toFun
    | Sum.inl t => ⟨t.val, by omega⟩
    | Sum.inr (p, d) => ⟨256 + 8 * (16 * p.1.val + p.2.val) + d.val, by omega⟩
  invFun j :=
    if h : j.val < 256 then Sum.inl ⟨j.val, h⟩
    else
      let m := j.val - 256
      let idx := m / 8
      Sum.inr ((⟨idx / 16, by omega⟩, ⟨idx % 16, by omega⟩), ⟨m % 8, by omega⟩)
  left_inv x := by
    cases x with
    | inl t =>
      dsimp
      rw [dif_pos t.isLt]
    | inr pd =>
      rcases pd with ⟨⟨r, c⟩, d⟩
      dsimp
      rw [dif_neg (by omega)]
      congr 1
      ext <;> dsimp <;> omega
  right_inv j := by
    dsimp
    split_ifs with h
    · ext; rfl
    · ext; dsimp; omega

private def matchDigit (f : Cell 16 → Fin 256) (p : Cell 16) (d : Fin 8) : ℕ :=
  match neighbor p d.val with
  | none => bitVal (f p) d.val + 1
  | some q => bitVal (f p) d.val + (1 - bitVal (f q) (opposite d.val))

private def digitOf (f : Cell 16 → Fin 256) (j : Fin (256 + 8 * 256)) : ℕ :=
  match slotEquiv.symm j with
  | Sum.inl t => (Finset.univ.filter fun p : Cell 16 => f p = t).card
  | Sum.inr (p, d) => matchDigit f p d

private def diagonalCountParam (base : ℕ) : ℕ :=
  let slot (p : Cell 16) (d : ℕ) : ℕ :=
    257 ^ (256 + 8 * (16 * p.1.val + p.2.val) + d)
  let weight (p : Cell 16) (t : Fin 256) : ℕ :=
    257 ^ t.val + (∑ d : Fin 8,
      let bit : ℕ := if Nat.testBit t.val d.val then 1 else 0
      let_mvar% ?m := neighbor p d.val;
      ((by
        exact OMA.S_mo_159600.diagonalCountValue.match_1
          (fun (_ : Option (Cell 16)) => ℕ)
          (neighbor p d.val)
          (fun (_ : Unit) => (bit + 1) * slot p d.val)
          (fun (q : Cell 16) => bit * slot p d.val + (1 - bit) * slot q (opposite d.val))) : ℕ))
  let target : ℕ := ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val
  ((∏ p : Cell 16, ∑ t : Fin 256, base ^ weight p t) / base ^ target) % base

/-! ### Bit-encoding bijection `(Fin k → Bool) ≃ Fin (2 ^ k)` -/

private lemma tileToNat_lt {k : ℕ} (v : Fin k → Bool) : tileToNat v < 2 ^ k := by
  induction k with
  | zero => simp [tileToNat]
  | succ k ih =>
    unfold tileToNat
    rw [Fin.sum_univ_castSucc]
    have hlt : (∑ i : Fin k, if v i.castSucc then 2 ^ i.val else 0) < 2 ^ k :=
      ih (fun i => v i.castSucc)
    have hlast : (if v (Fin.last k) then 2 ^ k else 0) ≤ 2 ^ k := by
      split_ifs <;> omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    dsimp at hlt ⊢
    omega

private lemma testBit_tileToNat {k : ℕ} (v : Fin k → Bool) (j : ℕ) :
    Nat.testBit (tileToNat v) j = if h : j < k then v ⟨j, h⟩ else false := by
  induction k with
  | zero => simp [tileToNat]
  | succ k ih =>
    unfold tileToNat
    rw [Fin.sum_univ_castSucc]
    set s := ∑ i : Fin k, if v i.castSucc then 2 ^ i.val else 0
    have hs_lt : s < 2 ^ k := tileToNat_lt (fun i => v i.castSucc)
    have hs_bit : Nat.testBit s j = if h : j < k then v ⟨j, by omega⟩ else false :=
      ih (fun i => v i.castSucc)
    dsimp
    cases hv : v (Fin.last k)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [hs_bit]
      by_cases hjk : j < k
      · rw [dif_pos hjk, dif_pos (by omega)]
      · rw [dif_neg hjk]
        by_cases hjk1 : j < k + 1
        · rw [dif_pos hjk1]
          have hjeq : (⟨j, hjk1⟩ : Fin (k + 1)) = Fin.last k := by ext; simp [Fin.last]; omega
          rw [hjeq, hv]
        · rw [dif_neg hjk1]
    · simp only [↓reduceIte]
      by_cases hj : j = k
      · subst hj
        rw [dif_pos (by omega)]
        have hjeq : (⟨j, by omega⟩ : Fin (j + 1)) = Fin.last j := rfl
        rw [hjeq, hv, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hs_lt]
        decide
      · by_cases hjk : j < k
        · rw [dif_pos (by omega)]
          have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          have hdiv : (s + 2 ^ k) / 2 ^ j = s / 2 ^ j + 2 ^ (k - j) := by
            rw [hpow, mul_comm (2 ^ j), Nat.add_mul_div_right _ _ (by positivity)]
          have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
          have hmod : (s + 2 ^ k) / 2 ^ j % 2 = s / 2 ^ j % 2 := by
            rw [hdiv]
            obtain ⟨m, hm⟩ := heven
            rw [hm]; omega
          have htb : Nat.testBit (s + 2 ^ k) j = Nat.testBit s j := by
            rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
          rw [htb, hs_bit, dif_pos hjk]
        · rw [dif_neg (by omega)]
          have hlt2 : s + 2 ^ k < 2 ^ j := by
            calc s + 2 ^ k < 2 ^ k + 2 ^ k := by omega
              _ = 2 ^ (k + 1) := by ring
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.testBit_lt_two_pow hlt2

private def tileEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun v := ⟨tileToNat v, tileToNat_lt v⟩
  invFun t d := Nat.testBit t.val d.val
  left_inv v := by
    funext d
    simp [testBit_tileToNat, d.isLt]
  right_inv t := by
    ext
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_tileToNat]
    by_cases hj : j < k
    · rw [dif_pos hj]
    · rw [dif_neg hj]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le t.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

private lemma tileEquiv_symm_apply {k : ℕ} (t : Fin (2 ^ k)) (d : Fin k) :
    (tileEquiv k).symm t d = Nat.testBit t.val d.val := rfl

/-! ### Symmetry of `opposite`, `offset`, and `neighbor` -/

private lemma opposite_lt {d : ℕ} (hd : d < 8) : opposite d < 8 := by
  unfold opposite; split_ifs <;> omega

private lemma opposite_opposite (d : ℕ) : opposite (opposite d) = d := by
  unfold opposite; split_ifs <;> omega

private lemma offset_opposite {d : ℕ} (hd : d < 8) :
    offset (opposite d) = (-(offset d).1, -(offset d).2) := by
  interval_cases d <;> decide

private lemma neighbor_symm {n : ℕ} {p q : Cell n} {d : ℕ} (hd : d < 8) :
    neighbor p d = some q ↔ neighbor q (opposite d) = some p := by
  have hfwd : ∀ {p q : Cell n} {d : ℕ}, d < 8 →
      neighbor p d = some q → neighbor q (opposite d) = some p := by
    intro p q d hd h
    unfold neighbor at h ⊢
    dsimp only at h ⊢
    split_ifs at h with hp
    · simp only [Option.some.injEq] at h
      have hq1 : (q.1.val : ℤ) = (p.1.val : ℤ) + (offset d).1 := by
        have := congrArg (fun x : Cell n => (x.1.val : ℤ)) h
        dsimp at this
        rw [← this, Int.toNat_of_nonneg hp.1]
      have hq2 : (q.2.val : ℤ) = (p.2.val : ℤ) + (offset d).2 := by
        have := congrArg (fun x : Cell n => (x.2.val : ℤ)) h
        dsimp at this
        rw [← this, Int.toNat_of_nonneg hp.2.1]
      have hopp := offset_opposite hd
      have hr : (q.1.val : ℤ) + (offset (opposite d)).1 = (p.1.val : ℤ) := by
        rw [hopp]; dsimp; omega
      have hc : (q.2.val : ℤ) + (offset (opposite d)).2 = (p.2.val : ℤ) := by
        rw [hopp]; dsimp; omega
      have hcond : 0 ≤ (q.1.val : ℤ) + (offset (opposite d)).1 ∧
          0 ≤ (q.2.val : ℤ) + (offset (opposite d)).2 ∧
          ((q.1.val : ℤ) + (offset (opposite d)).1).toNat < n ∧
          ((q.2.val : ℤ) + (offset (opposite d)).2).toNat < n := by
        rw [hr, hc]
        exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, by simp [p.1.isLt],
          by simp [p.2.isLt]⟩
      rw [dif_pos hcond]
      congr 1
      ext <;> dsimp <;> simp [hr, hc]
  constructor
  · exact hfwd hd
  · intro h
    have := hfwd (opposite_lt hd) h
    rwa [opposite_opposite] at this

/-! ### Part 1: `solutionCount 4 4 = 652` -/

private lemma countBT_step (rem pos used smask needW : ℕ) :
    countBT (rem + 1) pos used smask needW =
      tryBranch (countBT rem (pos + 1)) used smask (pos >>> 2) (pos &&& 3)
        ((smask >>> (pos &&& 3)) &&& 1) (needW &&& 1) false false +
      tryBranch (countBT rem (pos + 1)) used smask (pos >>> 2) (pos &&& 3)
        ((smask >>> (pos &&& 3)) &&& 1) (needW &&& 1) false true +
      tryBranch (countBT rem (pos + 1)) used smask (pos >>> 2) (pos &&& 3)
        ((smask >>> (pos &&& 3)) &&& 1) (needW &&& 1) true false +
      tryBranch (countBT rem (pos + 1)) used smask (pos >>> 2) (pos &&& 3)
        ((smask >>> (pos &&& 3)) &&& 1) (needW &&& 1) true true := rfl

private lemma countBT_step0 (next : ℕ → ℕ → ℕ → ℕ) :
    tryBranch next 0 0 (0 >>> 2) (0 &&& 3) ((0 >>> (0 &&& 3)) &&& 1) (0 &&& 1) false false +
    tryBranch next 0 0 (0 >>> 2) (0 &&& 3) ((0 >>> (0 &&& 3)) &&& 1) (0 &&& 1) false true +
    tryBranch next 0 0 (0 >>> 2) (0 &&& 3) ((0 >>> (0 &&& 3)) &&& 1) (0 &&& 1) true false +
    tryBranch next 0 0 (0 >>> 2) (0 &&& 3) ((0 >>> (0 &&& 3)) &&& 1) (0 &&& 1) true true =
      next 1 0 0 + next 256 0 1 + next 4 1 0 + next 1024 1 1 := rfl

private lemma countBT_ff : countBT 15 1 1 0 0 = 103 := by decide +kernel
private lemma countBT_ft : countBT 15 1 256 0 1 = 181 := by decide +kernel
private lemma countBT_tf : countBT 15 1 4 1 0 = 181 := by decide +kernel
private lemma countBT_tt : countBT 15 1 1024 1 1 = 187 := by decide +kernel

private lemma countBT_eval : countBT 16 0 0 0 0 = 652 := by
  have h := (countBT_step 15 0 0 0 0).trans (countBT_step0 (countBT 15 (0 + 1)))
  rw [show (0 + 1 : ℕ) = 1 from rfl] at h
  rw [h, countBT_ff, countBT_ft, countBT_tf, countBT_tt]

private lemma bit_eq_decide_shift (m c : ℕ) :
    Nat.testBit m c = decide (((m >>> c) &&& 1) = 1) := by
  rw [Nat.testBit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  have hmod : (m / 2 ^ c) % 2 = 0 ∨ (m / 2 ^ c) % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private lemma testBit_flipIf (smask c : ℕ) (s : Bool) (j : ℕ) :
    Nat.testBit
      (if Nat.beq ((smask >>> c) &&& 1) (if s then 1 else 0) then smask else smask ^^^ (1 <<< c)) j =
    if j = c then s else Nat.testBit smask j := by
  have h1 : ∀ k, Nat.testBit (1 <<< c) k = decide (k = c) := by
    intro k
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h : c = k <;> simp [h, eq_comm]
  have hn : Nat.testBit smask c = decide (((smask >>> c) &&& 1) = 1) := bit_eq_decide_shift smask c
  have hmod : ((smask >>> c) &&& 1) = 0 ∨ ((smask >>> c) &&& 1) = 1 := by
    rw [Nat.and_one_is_mod]; omega
  cases s <;> rcases hmod with hm | hm <;> by_cases hj : j = c <;>
    simp_all [Nat.testBit_xor]

private lemma testBit_makeTile (n w : ℕ) (hn : n = 0 ∨ n = 1) (hw : w = 0 ∨ w = 1)
    (s e : Bool) :
    let sv : ℕ := if s then 1 else 0
    let ev : ℕ := if e then 1 else 0
    let t := n + (sv <<< 1) + (w <<< 2) + (ev <<< 3)
    t < 16 ∧
    Nat.testBit t 0 = decide (n = 1) ∧
    Nat.testBit t 1 = s ∧
    Nat.testBit t 2 = decide (w = 1) ∧
    Nat.testBit t 3 = e := by
  rcases hn with rfl | rfl <;> rcases hw with rfl | rfl <;> cases s <;> cases e <;> decide

private lemma fin16_eq_of_testBits {x y : Fin 16}
    (h0 : Nat.testBit x.val 0 = Nat.testBit y.val 0)
    (h1 : Nat.testBit x.val 1 = Nat.testBit y.val 1)
    (h2 : Nat.testBit x.val 2 = Nat.testBit y.val 2)
    (h3 : Nat.testBit x.val 3 = Nat.testBit y.val 3) : x = y := by
  ext
  apply Nat.eq_of_testBit_eq
  intro j
  match j with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | j + 4 =>
    have hx : x.val < 2 ^ (j + 4) := lt_of_lt_of_le x.isLt
      (Nat.le_trans (show 16 ≤ 2 ^ 4 by norm_num) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hy : y.val < 2 ^ (j + 4) := lt_of_lt_of_le y.isLt
      (Nat.le_trans (show 16 ≤ 2 ^ 4 by norm_num) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [Nat.testBit_lt_two_pow hx, Nat.testBit_lt_two_pow hy]

private lemma card_validSuffix_eq_countBT :
    ∀ (rem pos used smask needW : ℕ), rem + pos = 16 →
      Nat.card { f : Fin 16 → Fin 16 // ValidSuffix pos used smask needW f } =
        countBT rem pos used smask needW := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro pos used smask needW hsum
    have hpos : pos = 16 := by omega
    subst hpos
    unfold countBT
    rw [Nat.card_eq_fintype_card]
    have huniq : Unique { f : Fin 16 → Fin 16 // ValidSuffix 16 used smask needW f } :=
      { default := ⟨fun _ => 0, ⟨fun _ _ => rfl, fun i hi => by omega,
          fun i _ hi => by omega, fun i hi => by omega⟩⟩
        uniq := fun ⟨f, hf⟩ => by
          ext i
          exact congrArg Fin.val (hf.1 i i.isLt) }
    exact Fintype.card_unique
  | succ rem ih =>
    intro pos used smask needW hsum
    rw [Nat.card_eq_fintype_card]
    have hpos_lt : pos < 16 := by omega
    set r := pos >>> 2
    set c := pos &&& 3
    set n := (smask >>> c) &&& 1
    set w := needW &&& 1
    have hr_eq : r = pos / 4 := by
      show pos >>> 2 = pos / 4
      rw [Nat.shiftRight_eq_div_pow]
    have hc_eq : c = pos % 4 := by
      show pos &&& 3 = pos % 4
      exact Nat.and_two_pow_sub_one_eq_mod pos 2
    have hn_01 : n = 0 ∨ n = 1 := by
      show (smask >>> c) &&& 1 = 0 ∨ (smask >>> c) &&& 1 = 1
      rw [Nat.and_one_is_mod]; omega
    have hw_01 : w = 0 ∨ w = 1 := by
      show needW &&& 1 = 0 ∨ needW &&& 1 = 1
      rw [Nat.and_one_is_mod]; omega
    have hn_bit : Nat.testBit smask c = decide (n = 1) := bit_eq_decide_shift smask c
    have hw_bit : Nat.testBit needW 0 = decide (w = 1) := by
      have h := bit_eq_decide_shift needW 0
      rwa [Nat.shiftRight_zero] at h
    -- Partition by (s, e) = (testBit (f pos) 1, testBit (f pos) 3)
    let P (s e : Bool) : Prop :=
      ((Nat.beq r 3 && s) || (Nat.beq c 3 && e)) = false ∧
      let sv : ℕ := if s then 1 else 0
      let ev : ℕ := if e then 1 else 0
      let t := n + (sv <<< 1) + (w <<< 2) + (ev <<< 3)
      Nat.beq ((used >>> t) &&& 1) 0 = true
    let nextUsed (s e : Bool) : ℕ :=
      let sv : ℕ := if s then 1 else 0
      let ev : ℕ := if e then 1 else 0
      let t := n + (sv <<< 1) + (w <<< 2) + (ev <<< 3)
      used ||| (1 <<< t)
    let nextSmask (s : Bool) : ℕ :=
      let sv : ℕ := if s then 1 else 0
      if Nat.beq n sv then smask else smask ^^^ (1 <<< c)
    let nextNeedW (e : Bool) : ℕ :=
      let ev : ℕ := if e then 1 else 0
      if Nat.beq c 3 then 0 else ev
    let Sub (se : Bool × Bool) :=
      { f : Fin 16 → Fin 16 // ValidSuffix pos used smask needW f ∧
        Nat.testBit (f ⟨pos, hpos_lt⟩).val 1 = se.1 ∧
        Nat.testBit (f ⟨pos, hpos_lt⟩).val 3 = se.2 }
    have hsplit : Fintype.card { f : Fin 16 → Fin 16 // ValidSuffix pos used smask needW f } =
        ∑ se : Bool × Bool, Fintype.card (Sub se) := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun ⟨f, hf⟩ =>
            ⟨(Nat.testBit (f ⟨pos, hpos_lt⟩).val 1, Nat.testBit (f ⟨pos, hpos_lt⟩).val 3),
              ⟨f, hf, rfl, rfl⟩⟩
          invFun := fun ⟨_, ⟨f, hf, _, _⟩⟩ => ⟨f, hf⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨s, e⟩, ⟨f, hf, hs, he⟩⟩ => by
            dsimp only at hs he; subst hs; subst he; rfl }
    have hbranch : ∀ s e : Bool,
        Fintype.card (Sub (s, e)) =
          tryBranch (countBT rem (pos + 1)) used smask r c n w s e := by
      intro s e
      set sv : ℕ := if s then 1 else 0
      set ev : ℕ := if e then 1 else 0
      set t := n + (sv <<< 1) + (w <<< 2) + (ev <<< 3)
      obtain ⟨ht_lt, ht0, ht1, ht2, ht3⟩ := testBit_makeTile n w hn_01 hw_01 s e
      have htb_t : Nat.testBit used t = false ↔ Nat.beq ((used >>> t) &&& 1) 0 = true := by
        have hbit := bit_eq_decide_shift used t
        have hmod : (used >>> t) &&& 1 = 0 ∨ (used >>> t) &&& 1 = 1 := by
          rw [Nat.and_one_is_mod]; omega
        rcases hmod with hm | hm <;> simp [hbit, hm]
      unfold tryBranch
      dsimp only
      by_cases hbd : ((Nat.beq r 3 && s) || (Nat.beq c 3 && e)) = true
      · rw [if_pos hbd]
        refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨f, hf, hs, he⟩ => ?_⟩
        have hfp := hf.2.2.2 ⟨pos, hpos_lt⟩ le_rfl
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hbd
        rcases hbd with ⟨hr3, hs1⟩ | ⟨hc3, he1⟩
        · have := hfp.2.2.1 (by dsimp; omega)
          rw [hs, hs1] at this; exact Bool.noConfusion this
        · have := hfp.2.2.2 (by dsimp; omega)
          rw [he, he1] at this; exact Bool.noConfusion this
      · rw [if_neg hbd]
        have hbd_r : pos / 4 = 3 → s = false := by
          intro hr3; cases s with
          | false => rfl
          | true =>
            exfalso; apply hbd
            simp [hr_eq, hr3]
        have hbd_c : pos % 4 = 3 → e = false := by
          intro hc3; cases e with
          | false => rfl
          | true =>
            exfalso; apply hbd
            simp [hc_eq, hc3]
        by_cases hused : Nat.beq ((used >>> t) &&& 1) 0 = true
        · rw [if_pos hused]
          have hused_f : Nat.testBit used t = false := htb_t.2 hused
          rw [← ih (pos + 1) (nextUsed s e) (nextSmask s) (nextNeedW e) (by omega),
            Nat.card_eq_fintype_card]
          have ht_fin : ∀ f, ValidSuffix pos used smask needW f →
              Nat.testBit (f ⟨pos, hpos_lt⟩).val 1 = s →
              Nat.testBit (f ⟨pos, hpos_lt⟩).val 3 = e →
              f ⟨pos, hpos_lt⟩ = ⟨t, ht_lt⟩ := by
            intro f hf hs he
            have hfp := hf.2.2.2 ⟨pos, hpos_lt⟩ le_rfl
            apply fin16_eq_of_testBits
            · rw [hfp.1, dif_pos (by dsimp; omega)]
              change Nat.testBit smask (pos % 4) = Nat.testBit t 0
              rw [← hc_eq, hn_bit, ht0]
            · rw [hs, ht1]
            · rw [hfp.2.1, if_pos rfl, hw_bit, ht2]
            · rw [he, ht3]
          refine Fintype.card_congr
            (show Sub (s, e) ≃
              { g : Fin 16 → Fin 16 // ValidSuffix (pos + 1) (nextUsed s e) (nextSmask s) (nextNeedW e) g } from
            { toFun := fun ⟨f, hf, hs, he⟩ =>
                ⟨Function.update f ⟨pos, hpos_lt⟩ 0, by
                  have hfpos : f ⟨pos, hpos_lt⟩ = ⟨t, ht_lt⟩ := ht_fin f hf hs he
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · intro i hi
                    by_cases hip : i.val = pos
                    · have : i = ⟨pos, hpos_lt⟩ := Fin.ext hip
                      subst this; simp
                    · rw [Function.update_of_ne (fun h => hip (congrArg Fin.val h))]
                      exact hf.1 i (by omega)
                  · intro i hi
                    have hine : i ≠ ⟨pos, hpos_lt⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega
                    rw [Function.update_of_ne hine]
                    show Nat.testBit (used ||| (1 <<< t)) (f i).val = false
                    rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
                    rw [hf.2.1 i (by omega), Bool.false_or, decide_eq_false_iff_not]
                    intro hteq
                    have hfi : f i = f ⟨pos, hpos_lt⟩ := by
                      rw [hfpos]; exact Fin.ext hteq.symm
                    exact hine (hf.2.2.1 i ⟨pos, hpos_lt⟩ (by omega) le_rfl hfi)
                  · intro i j hi hj hij
                    have hine : i ≠ ⟨pos, hpos_lt⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega
                    have hjne : j ≠ ⟨pos, hpos_lt⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega
                    rw [Function.update_of_ne hine, Function.update_of_ne hjne] at hij
                    exact hf.2.2.1 i j (by omega) (by omega) hij
                  · intro i hi
                    have hine : i ≠ ⟨pos, hpos_lt⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega
                    rw [Function.update_of_ne hine]
                    have hfi := hf.2.2.2 i (by omega)
                    refine ⟨?_, ?_, hfi.2.2.1, hfi.2.2.2⟩
                    · -- N-bit
                      by_cases hi1 : i.val < pos + 4
                      · rw [dif_pos (by omega)]
                        rw [hfi.1, dif_pos hi1]
                        show Nat.testBit smask (i.val % 4) = Nat.testBit (nextSmask s) (i.val % 4)
                        rw [testBit_flipIf]
                        rw [if_neg (by omega)]
                      · by_cases hi2 : i.val = pos + 4
                        · rw [dif_pos (by omega)]
                          rw [hfi.1, dif_neg hi1]
                          have hsub : (⟨i.val - 4, by omega⟩ : Fin 16) = ⟨pos, hpos_lt⟩ :=
                            Fin.ext (by dsimp; omega)
                          rw [hsub, hs]
                          show s = Nat.testBit (nextSmask s) (i.val % 4)
                          rw [testBit_flipIf]
                          rw [if_pos (by omega)]
                        · rw [dif_neg (by omega), hfi.1, dif_neg hi1]
                          have hne4 : (⟨i.val - 4, by omega⟩ : Fin 16) ≠ ⟨pos, hpos_lt⟩ := by
                            intro h; have := congrArg Fin.val h; dsimp at this; omega
                          rw [Function.update_of_ne hne4]
                    · -- W-bit
                      by_cases hi1 : i.val = pos + 1
                      · rw [if_pos hi1, hfi.2.1, if_neg (by omega)]
                        by_cases hc3 : pos % 4 = 3
                        · rw [if_pos (by omega)]
                          show false = Nat.testBit (if Nat.beq c 3 then 0 else ev) 0
                          simp [hc_eq, hc3]
                        · rw [if_neg (by omega)]
                          have hsub : (⟨i.val - 1, by omega⟩ : Fin 16) = ⟨pos, hpos_lt⟩ :=
                            Fin.ext (by dsimp; omega)
                          rw [hsub, he]
                          show e = Nat.testBit (if Nat.beq c 3 then 0 else ev) 0
                          have hbeq : Nat.beq c 3 = false := by
                            cases hb : Nat.beq c 3
                            · rfl
                            · exfalso; have := Nat.eq_of_beq_eq_true hb; omega
                          rw [if_neg (by simp [hbeq])]
                          cases e <;> decide
                      · rw [if_neg hi1, hfi.2.1, if_neg (by omega)]
                        by_cases him : i.val % 4 = 0
                        · rw [if_pos him, if_pos him]
                        · rw [if_neg him, if_neg him]
                          have hne1 : (⟨i.val - 1, by omega⟩ : Fin 16) ≠ ⟨pos, hpos_lt⟩ := by
                            intro h; have := congrArg Fin.val h; dsimp at this; omega
                          rw [Function.update_of_ne hne1]⟩
              invFun := fun ⟨g, hg⟩ =>
                ⟨Function.update g ⟨pos, hpos_lt⟩ ⟨t, ht_lt⟩, by
                  have hpos_set : Function.update g ⟨pos, hpos_lt⟩ ⟨t, ht_lt⟩ ⟨pos, hpos_lt⟩ =
                      ⟨t, ht_lt⟩ := by simp
                  refine ⟨⟨?_, ?_, ?_, ?_⟩, by rw [hpos_set]; exact ht1, by rw [hpos_set]; exact ht3⟩
                  · intro i hi
                    have hine : i ≠ ⟨pos, hpos_lt⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp at this; omega
                    rw [Function.update_of_ne hine]
                    exact hg.1 i (by omega)
                  · intro i hi
                    by_cases hip : i.val = pos
                    · have : i = ⟨pos, hpos_lt⟩ := Fin.ext hip
                      subst this; rw [hpos_set]; exact hused_f
                    · have hine : i ≠ ⟨pos, hpos_lt⟩ := fun h => hip (congrArg Fin.val h)
                      rw [Function.update_of_ne hine]
                      have hgi := hg.2.1 i (by omega)
                      show Nat.testBit used (g i).val = false
                      have : Nat.testBit (used ||| (1 <<< t)) (g i).val = false := hgi
                      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
                      exact this.1
                  · intro i j hi hj hij
                    by_cases hip : i.val = pos
                    · have hi_eq : i = ⟨pos, hpos_lt⟩ := Fin.ext hip
                      subst hi_eq
                      by_cases hjp : j.val = pos
                      · exact Fin.ext hjp.symm
                      · exfalso
                        have hjne : j ≠ ⟨pos, hpos_lt⟩ := fun h => hjp (congrArg Fin.val h)
                        rw [hpos_set, Function.update_of_ne hjne] at hij
                        have hgj := hg.2.1 j (by omega)
                        have : Nat.testBit (used ||| (1 <<< t)) (g j).val = false := hgj
                        rw [← hij, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
                          Nat.testBit_two_pow_self, Bool.or_true] at this
                        exact Bool.noConfusion this
                    · have hine : i ≠ ⟨pos, hpos_lt⟩ := fun h => hip (congrArg Fin.val h)
                      by_cases hjp : j.val = pos
                      · exfalso
                        have hj_eq : j = ⟨pos, hpos_lt⟩ := Fin.ext hjp
                        subst hj_eq
                        rw [hpos_set, Function.update_of_ne hine] at hij
                        have hgi := hg.2.1 i (by omega)
                        have : Nat.testBit (used ||| (1 <<< t)) (g i).val = false := hgi
                        rw [hij, Nat.testBit_or, Nat.shiftLeft_eq, one_mul,
                          Nat.testBit_two_pow_self, Bool.or_true] at this
                        exact Bool.noConfusion this
                      · have hjne : j ≠ ⟨pos, hpos_lt⟩ := fun h => hjp (congrArg Fin.val h)
                        rw [Function.update_of_ne hine, Function.update_of_ne hjne] at hij
                        exact hg.2.2.1 i j (by omega) (by omega) hij
                  · intro i hi
                    by_cases hip : i.val = pos
                    · have hi_eq : i = ⟨pos, hpos_lt⟩ := Fin.ext hip
                      subst hi_eq
                      rw [hpos_set]
                      refine ⟨?_, ?_, ?_, ?_⟩
                      · rw [dif_pos (by dsimp; omega)]
                        change Nat.testBit t 0 = Nat.testBit smask (pos % 4)
                        rw [← hc_eq, hn_bit, ht0]
                      · rw [if_pos rfl, hw_bit, ht2]
                      · intro hr3; rw [ht1]; exact hbd_r hr3
                      · intro hc3; rw [ht3]; exact hbd_c hc3
                    · have hine : i ≠ ⟨pos, hpos_lt⟩ := fun h => hip (congrArg Fin.val h)
                      rw [Function.update_of_ne hine]
                      have hgi := hg.2.2.2 i (by omega)
                      refine ⟨?_, ?_, hgi.2.2.1, hgi.2.2.2⟩
                      · -- N-bit
                        by_cases hi1 : i.val < pos + 4
                        · rw [dif_pos hi1, hgi.1, dif_pos (by omega)]
                          show Nat.testBit (nextSmask s) (i.val % 4) = Nat.testBit smask (i.val % 4)
                          rw [testBit_flipIf, if_neg (by omega)]
                        · rw [dif_neg hi1]
                          by_cases hi2 : i.val = pos + 4
                          · rw [hgi.1, dif_pos (by omega)]
                            have hsub : (⟨i.val - 4, by omega⟩ : Fin 16) = ⟨pos, hpos_lt⟩ :=
                              Fin.ext (by dsimp; omega)
                            rw [hsub, hpos_set, ht1]
                            show Nat.testBit (nextSmask s) (i.val % 4) = s
                            rw [testBit_flipIf, if_pos (by omega)]
                          · rw [hgi.1, dif_neg (by omega)]
                            have hne4 : (⟨i.val - 4, by omega⟩ : Fin 16) ≠ ⟨pos, hpos_lt⟩ := by
                              intro h; have := congrArg Fin.val h; dsimp at this; omega
                            rw [Function.update_of_ne hne4]
                      · -- W-bit
                        rw [if_neg hip]
                        by_cases hi1 : i.val = pos + 1
                        · rw [hgi.2.1, if_pos hi1]
                          by_cases hc3 : pos % 4 = 3
                          · rw [if_pos (by omega)]
                            show Nat.testBit (if Nat.beq c 3 then 0 else ev) 0 = false
                            simp [hc_eq, hc3]
                          · rw [if_neg (by omega)]
                            have hsub : (⟨i.val - 1, by omega⟩ : Fin 16) = ⟨pos, hpos_lt⟩ :=
                              Fin.ext (by dsimp; omega)
                            rw [hsub, hpos_set, ht3]
                            show Nat.testBit (if Nat.beq c 3 then 0 else ev) 0 = e
                            have hbeq : Nat.beq c 3 = false := by
                              cases hb : Nat.beq c 3
                              · rfl
                              · exfalso; have := Nat.eq_of_beq_eq_true hb; omega
                            rw [if_neg (by simp [hbeq])]
                            cases e <;> decide
                        · rw [hgi.2.1, if_neg hi1]
                          by_cases him : i.val % 4 = 0
                          · rw [if_pos him, if_pos him]
                          · rw [if_neg him, if_neg him]
                            have hne1 : (⟨i.val - 1, by omega⟩ : Fin 16) ≠ ⟨pos, hpos_lt⟩ := by
                              intro h; have := congrArg Fin.val h; dsimp at this; omega
                            rw [Function.update_of_ne hne1]⟩
              left_inv := fun ⟨f, hf, hs, he⟩ => by
                ext i
                by_cases hip : i = ⟨pos, hpos_lt⟩
                · subst hip
                  simp [ht_fin f hf hs he]
                · simp [Function.update_of_ne hip]
              right_inv := fun ⟨g, hg⟩ => by
                ext i
                by_cases hip : i = ⟨pos, hpos_lt⟩
                · subst hip
                  simp [hg.1 ⟨pos, hpos_lt⟩ (by dsimp; omega)]
                · simp [Function.update_of_ne hip] })
        · rw [if_neg hused]
          refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨f, hf, hs, he⟩ => ?_⟩
          have hfpos : f ⟨pos, hpos_lt⟩ = ⟨t, ht_lt⟩ := by
            have hfp := hf.2.2.2 ⟨pos, hpos_lt⟩ le_rfl
            apply fin16_eq_of_testBits
            · rw [hfp.1, dif_pos (by dsimp; omega)]
              change Nat.testBit smask (pos % 4) = Nat.testBit t 0
              rw [← hc_eq, hn_bit, ht0]
            · rw [hs, ht1]
            · rw [hfp.2.1, if_pos rfl, hw_bit, ht2]
            · rw [he, ht3]
          have huf := hf.2.1 ⟨pos, hpos_lt⟩ le_rfl
          rw [hfpos] at huf
          exact hused (htb_t.1 huf)
    rw [hsplit]
    have hsum4 : ∑ se : Bool × Bool, Fintype.card (Sub se) =
        Fintype.card (Sub (false, false)) + Fintype.card (Sub (false, true)) +
        Fintype.card (Sub (true, false)) + Fintype.card (Sub (true, true)) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      omega
    rw [hsum4, hbranch, hbranch, hbranch, hbranch]
    rfl

private lemma neighbor_cell4_0 (p : Cell 4) :
    neighbor p 0 = if h : 0 < p.1.val then some (⟨p.1.val - 1, by omega⟩, p.2) else none := by
  rcases p with ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide

private lemma neighbor_cell4_1 (p : Cell 4) :
    neighbor p 1 = if h : p.1.val < 3 then some (⟨p.1.val + 1, by omega⟩, p.2) else none := by
  rcases p with ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide

private lemma neighbor_cell4_2 (p : Cell 4) :
    neighbor p 2 = if h : 0 < p.2.val then some (p.1, ⟨p.2.val - 1, by omega⟩) else none := by
  rcases p with ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide

private lemma neighbor_cell4_3 (p : Cell 4) :
    neighbor p 3 = if h : p.2.val < 3 then some (p.1, ⟨p.2.val + 1, by omega⟩) else none := by
  rcases p with ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide

private lemma isSolution4_iff_validSuffix (b : Cell 4 → Fin 4 → Bool) :
    IsSolution b ↔
      ValidSuffix 0 0 0 0 (Equiv.arrowCongr cell4Equiv (tileEquiv 4) b) := by
  set f := Equiv.arrowCongr cell4Equiv (tileEquiv 4) b
  have hf_bit : ∀ (p : Cell 4) (d : Fin 4),
      Nat.testBit (f (cell4Equiv p)).val d.val = b p d := by
    intro p d
    change Nat.testBit ((tileEquiv 4) (b (cell4Equiv.symm (cell4Equiv p)))).val d.val = b p d
    rw [Equiv.symm_apply_apply]
    exact congrFun ((tileEquiv 4).left_inv (b p)) d
  have hf_bit0 : ∀ q : Cell 4, Nat.testBit (f (cell4Equiv q)).val 0 = b q 0 := fun q => hf_bit q 0
  have hf_bit1 : ∀ q : Cell 4, Nat.testBit (f (cell4Equiv q)).val 1 = b q 1 := fun q => hf_bit q 1
  have hf_bit2 : ∀ q : Cell 4, Nat.testBit (f (cell4Equiv q)).val 2 = b q 2 := fun q => hf_bit q 2
  have hf_bit3 : ∀ q : Cell 4, Nat.testBit (f (cell4Equiv q)).val 3 = b q 3 := fun q => hf_bit q 3
  have hbij : Function.Bijective b ↔ ∀ i j : Fin 16, f i = f j → i = j := by
    have h1 : Function.Bijective b ↔ Function.Bijective f := by
      constructor
      · intro hb
        exact ((tileEquiv 4).bijective.comp hb).comp cell4Equiv.symm.bijective
      · intro hf
        have h := ((tileEquiv 4).symm.bijective.comp hf).comp cell4Equiv.bijective
        convert h using 1
        funext p
        change b p = (tileEquiv 4).symm ((tileEquiv 4) (b (cell4Equiv.symm (cell4Equiv p))))
        simp
    rw [h1, ← Finite.injective_iff_bijective]
    rfl
  constructor
  · rintro ⟨hb, hmatch⟩
    refine ⟨fun i hi => by omega, fun _ _ => by simp,
      fun i j _ _ hij => hbij.1 hb i j hij, fun i _ => ?_⟩
    set p := cell4Equiv.symm i
    have hp_eq : cell4Equiv p = i := cell4Equiv.apply_symm_apply i
    have hp1 : p.1.val = i.val / 4 := rfl
    have hp2 : p.2.val = i.val % 4 := rfl
    have hbit0 : Nat.testBit (f i).val 0 = b p 0 := by rw [← hp_eq, hf_bit0]
    have hbit1 : Nat.testBit (f i).val 1 = b p 1 := by rw [← hp_eq, hf_bit1]
    have hbit2 : Nat.testBit (f i).val 2 = b p 2 := by rw [← hp_eq, hf_bit2]
    have hbit3 : Nat.testBit (f i).val 3 = b p 3 := by rw [← hp_eq, hf_bit3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- N-bit
      rw [hbit0]
      by_cases hi4 : i.val < 4
      · rw [dif_pos (by omega), Nat.zero_testBit]
        have hr0 : p.1.val = 0 := by omega
        cases hbp : b p 0
        · rfl
        · exfalso
          obtain ⟨q, e, hnb, _, _⟩ := (hmatch p 0).1 hbp
          change neighbor p 0 = some q at hnb
          rw [neighbor_cell4_0, dif_neg (by omega)] at hnb
          simp at hnb
      · rw [dif_neg (by omega)]
        have hrpos : 0 < p.1.val := by omega
        have hq_idx : cell4Equiv (⟨p.1.val - 1, by omega⟩, p.2) = ⟨i.val - 4, by omega⟩ := by
          ext; dsimp [cell4Equiv]; omega
        rw [← hq_idx, hf_bit1]
        have hm0 := hmatch p 0
        rw [Bool.eq_iff_iff]
        rw [hm0]
        constructor
        · rintro ⟨q, e, hnb, he, hbq⟩
          change neighbor p 0 = some q at hnb
          rw [neighbor_cell4_0, dif_pos hrpos] at hnb
          simp only [Option.some.injEq] at hnb
          have he1 : e = 1 := by ext; simp [opposite] at he; exact he
          subst hnb; subst he1; exact hbq
        · intro hbq
          refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), 1, ?_, by decide, hbq⟩
          change neighbor p 0 = _
          rw [neighbor_cell4_0, dif_pos hrpos]
    · -- W-bit
      rw [hbit2]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, Nat.zero_testBit]
        cases hbp : b p 2
        · rfl
        · exfalso
          obtain ⟨q, e, hnb, _, _⟩ := (hmatch p 2).1 hbp
          change neighbor p 2 = some q at hnb
          rw [neighbor_cell4_2, dif_neg (by omega)] at hnb
          simp at hnb
      · rw [if_neg hi0]
        by_cases hc0 : i.val % 4 = 0
        · rw [if_pos hc0]
          cases hbp : b p 2
          · rfl
          · exfalso
            obtain ⟨q, e, hnb, _, _⟩ := (hmatch p 2).1 hbp
            change neighbor p 2 = some q at hnb
            rw [neighbor_cell4_2, dif_neg (by omega)] at hnb
            simp at hnb
        · rw [if_neg hc0]
          have hcpos : 0 < p.2.val := by omega
          have hq_idx : cell4Equiv (p.1, ⟨p.2.val - 1, by omega⟩) = ⟨i.val - 1, by omega⟩ := by
            ext; dsimp [cell4Equiv]; omega
          rw [← hq_idx, hf_bit3]
          rw [Bool.eq_iff_iff, hmatch p 2]
          constructor
          · rintro ⟨q, e, hnb, he, hbq⟩
            change neighbor p 2 = some q at hnb
            rw [neighbor_cell4_2, dif_pos hcpos] at hnb
            simp only [Option.some.injEq] at hnb
            have he3 : e = 3 := by ext; simp [opposite] at he; exact he
            subst hnb; subst he3; exact hbq
          · intro hbq
            refine ⟨(p.1, ⟨p.2.val - 1, by omega⟩), 3, ?_, by decide, hbq⟩
            change neighbor p 2 = _
            rw [neighbor_cell4_2, dif_pos hcpos]
    · -- S-bit at r = 3
      intro hr3
      rw [hbit1]
      cases hbp : b p 1
      · rfl
      · exfalso
        obtain ⟨q, e, hnb, _, _⟩ := (hmatch p 1).1 hbp
        change neighbor p 1 = some q at hnb
        rw [neighbor_cell4_1, dif_neg (by omega)] at hnb
        simp at hnb
    · -- E-bit at c = 3
      intro hc3
      rw [hbit3]
      cases hbp : b p 3
      · rfl
      · exfalso
        obtain ⟨q, e, hnb, _, _⟩ := (hmatch p 3).1 hbp
        change neighbor p 3 = some q at hnb
        rw [neighbor_cell4_3, dif_neg (by omega)] at hnb
        simp at hnb
  · intro hv
    refine ⟨hbij.2 fun i j hij => hv.2.2.1 i j (Nat.zero_le _) (Nat.zero_le _) hij, ?_⟩
    intro p d
    set i := cell4Equiv p
    have hi_val : i.val = 4 * p.1.val + p.2.val := rfl
    have hvi := hv.2.2.2 i (Nat.zero_le _)
    match d with
    | ⟨0, _⟩ =>
      change b p 0 = true ↔ ∃ (q : Cell 4) (e : Fin 4),
        neighbor p 0 = some q ∧ e.val = opposite 0 ∧ b q e = true
      rw [← hf_bit0 p]
      change Nat.testBit (f i).val 0 = true ↔ _
      rw [hvi.1]
      by_cases hr0 : p.1.val = 0
      · rw [dif_pos (by omega), Nat.zero_testBit]
        constructor
        · intro h; exact Bool.noConfusion h
        · rintro ⟨q, e, hnb, _, _⟩
          rw [neighbor_cell4_0, dif_neg (by omega)] at hnb
          simp at hnb
      · rw [dif_neg (by omega)]
        have hrpos : 0 < p.1.val := by omega
        have hq_idx : cell4Equiv (⟨p.1.val - 1, by omega⟩, p.2) = ⟨i.val - 4, by omega⟩ := by
          ext; dsimp [cell4Equiv]; omega
        rw [← hq_idx, hf_bit1]
        constructor
        · intro hbq
          refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), 1, ?_, by decide, hbq⟩
          rw [neighbor_cell4_0, dif_pos hrpos]
        · rintro ⟨q, e, hnb, he, hbq⟩
          rw [neighbor_cell4_0, dif_pos hrpos] at hnb
          simp only [Option.some.injEq] at hnb
          have he1 : e = 1 := by ext; simp [opposite] at he; exact he
          subst hnb; subst he1; exact hbq
    | ⟨1, _⟩ =>
      change b p 1 = true ↔ ∃ (q : Cell 4) (e : Fin 4),
        neighbor p 1 = some q ∧ e.val = opposite 1 ∧ b q e = true
      rw [← hf_bit1 p]
      change Nat.testBit (f i).val 1 = true ↔ _
      by_cases hr3 : p.1.val = 3
      · rw [hvi.2.2.1 (by omega)]
        constructor
        · intro h; exact Bool.noConfusion h
        · rintro ⟨q, e, hnb, _, _⟩
          rw [neighbor_cell4_1, dif_neg (by omega)] at hnb
          simp at hnb
      · have hrlt : p.1.val < 3 := by omega
        set q : Cell 4 := (⟨p.1.val + 1, by omega⟩, p.2)
        set j := cell4Equiv q
        have hvj := hv.2.2.2 j (Nat.zero_le _)
        have hj_val : j.val = i.val + 4 := by
          dsimp [j, q, cell4Equiv]; omega
        have hj0 := hvj.1
        rw [dif_neg (by omega)] at hj0
        have hsub : (⟨j.val - 4, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
        rw [hsub] at hj0
        rw [← hj0]
        change Nat.testBit (f (cell4Equiv q)).val 0 = true ↔ _
        rw [hf_bit0 q]
        constructor
        · intro hbq
          refine ⟨q, 0, ?_, by decide, hbq⟩
          rw [neighbor_cell4_1, dif_pos hrlt]
        · rintro ⟨q', e, hnb, he, hbq⟩
          rw [neighbor_cell4_1, dif_pos hrlt] at hnb
          simp only [Option.some.injEq] at hnb
          have he0 : e = 0 := by simp [opposite] at he; exact he
          subst hnb; subst he0; exact hbq
    | ⟨2, _⟩ =>
      change b p 2 = true ↔ ∃ (q : Cell 4) (e : Fin 4),
        neighbor p 2 = some q ∧ e.val = opposite 2 ∧ b q e = true
      rw [← hf_bit2 p]
      change Nat.testBit (f i).val 2 = true ↔ _
      rw [hvi.2.1]
      by_cases hc0 : p.2.val = 0
      · have hzero : (if i.val = 0 then Nat.testBit 0 0 else if i.val % 4 = 0 then false
            else Nat.testBit (f ⟨i.val - 1, by omega⟩).val 3) = false := by
          split_ifs with h1 h2
          · simp
          · rfl
          · omega
        rw [hzero]
        constructor
        · intro h; exact Bool.noConfusion h
        · rintro ⟨q, e, hnb, _, _⟩
          rw [neighbor_cell4_2, dif_neg (by omega)] at hnb
          simp at hnb
      · have hcpos : 0 < p.2.val := by omega
        rw [if_neg (by omega), if_neg (by omega)]
        have hq_idx : cell4Equiv (p.1, ⟨p.2.val - 1, by omega⟩) = ⟨i.val - 1, by omega⟩ := by
          ext; dsimp [cell4Equiv]; omega
        rw [← hq_idx, hf_bit3]
        constructor
        · intro hbq
          refine ⟨(p.1, ⟨p.2.val - 1, by omega⟩), 3, ?_, by decide, hbq⟩
          rw [neighbor_cell4_2, dif_pos hcpos]
        · rintro ⟨q, e, hnb, he, hbq⟩
          rw [neighbor_cell4_2, dif_pos hcpos] at hnb
          simp only [Option.some.injEq] at hnb
          have he3 : e = 3 := by ext; simp [opposite] at he; exact he
          subst hnb; subst he3; exact hbq
    | ⟨3, _⟩ =>
      change b p 3 = true ↔ ∃ (q : Cell 4) (e : Fin 4),
        neighbor p 3 = some q ∧ e.val = opposite 3 ∧ b q e = true
      rw [← hf_bit3 p]
      change Nat.testBit (f i).val 3 = true ↔ _
      by_cases hc3 : p.2.val = 3
      · rw [hvi.2.2.2 (by omega)]
        constructor
        · intro h; exact Bool.noConfusion h
        · rintro ⟨q, e, hnb, _, _⟩
          rw [neighbor_cell4_3, dif_neg (by omega)] at hnb
          simp at hnb
      · have hclt : p.2.val < 3 := by omega
        set q : Cell 4 := (p.1, ⟨p.2.val + 1, by omega⟩)
        set j := cell4Equiv q
        have hvj := hv.2.2.2 j (Nat.zero_le _)
        have hj_val : j.val = i.val + 1 := by
          dsimp [j, q, cell4Equiv]; omega
        have hj2 := hvj.2.1
        rw [if_neg (by omega), if_neg (by omega)] at hj2
        have hsub : (⟨j.val - 1, by omega⟩ : Fin 16) = i := Fin.ext (by dsimp; omega)
        rw [hsub] at hj2
        rw [← hj2]
        change Nat.testBit (f (cell4Equiv q)).val 2 = true ↔ _
        rw [hf_bit2 q]
        constructor
        · intro hbq
          refine ⟨q, 2, ?_, by decide, hbq⟩
          rw [neighbor_cell4_3, dif_pos hclt]
        · rintro ⟨q', e, hnb, he, hbq⟩
          rw [neighbor_cell4_3, dif_pos hclt] at hnb
          simp only [Option.some.injEq] at hnb
          have he2 : e = 2 := by ext; simp [opposite] at he; exact he
          subst hnb; subst he2; exact hbq

private lemma part1 : solutionCount 4 4 = 652 := by
  classical
  unfold solutionCount
  rw [← Nat.card_eq_fintype_card]
  have heq : Nat.card { b : Cell 4 → Fin 4 → Bool // IsSolution b } =
      Nat.card { f : Fin 16 → Fin 16 // ValidSuffix 0 0 0 0 f } :=
    Nat.card_congr
      (Equiv.subtypeEquiv (Equiv.arrowCongr cell4Equiv (tileEquiv 4)) isSolution4_iff_validSuffix)
  rw [heq, card_validSuffix_eq_countBT 16 0 0 0 0 rfl, countBT_eval]

/-! ### Part 2: `solutionCount 16 8 = diagonalCountValue` -/

private lemma swapPD_involutive : Function.Involutive swapPD := by
  intro ⟨p, d⟩
  unfold swapPD
  cases h : neighbor p d.val with
  | none => simp [h]
  | some q =>
    dsimp only
    have hback : neighbor q (opposite d.val) = some p := (neighbor_symm d.isLt).1 h
    rw [hback]
    dsimp only
    congr 1
    ext
    exact opposite_opposite d.val

private lemma sum_digits_unique {b : ℕ} (hb : 2 ≤ b) :
    ∀ {M : ℕ} (c d : Fin M → ℕ),
      (∀ j, c j < b) → (∀ j, d j < b) →
      (∑ j : Fin M, c j * b ^ j.val) = (∑ j : Fin M, d j * b ^ j.val) →
      c = d := by
  intro M
  induction M with
  | zero =>
    intro c d _ _ _
    funext j; exact Fin.elim0 j
  | succ M ih =>
    intro c d hc hd heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    have hpow : ∀ (g : Fin (M + 1) → ℕ),
        (∑ j : Fin M, g j.succ * b ^ (j.val + 1)) = b * ∑ j : Fin M, g j.succ * b ^ j.val := by
      intro g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']; ring
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at heq
    rw [hpow c, hpow d] at heq
    have h0 : c 0 = d 0 := by
      have hmod := congrArg (· % b) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hc 0), Nat.mod_eq_of_lt (hd 0)] at hmod
      exact hmod
    have htail : (∑ j : Fin M, c j.succ * b ^ j.val) = ∑ j : Fin M, d j.succ * b ^ j.val := by
      have hdiv := congrArg (· / b) heq
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (hc 0), Nat.div_eq_of_lt (hd 0), zero_add, zero_add] at hdiv
      exact hdiv
    have hsucc := ih (fun j => c j.succ) (fun j => d j.succ)
      (fun j => hc j.succ) (fun j => hd j.succ) htail
    funext j
    refine Fin.cases h0 (fun j' => congrFun hsucc j') j

private lemma digitOf_lt_257 (f : Cell 16 → Fin 256) (j : Fin (256 + 8 * 256)) :
    digitOf f j < 257 := by
  unfold digitOf
  cases slotEquiv.symm j with
  | inl t =>
    dsimp only
    calc (Finset.univ.filter fun p : Cell 16 => f p = t).card
        ≤ (Finset.univ : Finset (Cell 16)).card := Finset.card_filter_le _ _
      _ = 256 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ < 257 := by omega
  | inr pd =>
    dsimp only
    rcases pd with ⟨p, d⟩
    unfold matchDigit bitVal
    cases neighbor p d.val <;> dsimp only <;> split_ifs <;> omega

private lemma totalWeight16_eq_sum_digits (f : Cell 16 → Fin 256) :
    totalWeight16 f = ∑ j : Fin (256 + 8 * 256), digitOf f j * 257 ^ j.val := by
  unfold totalWeight16 weight16
  rw [Finset.sum_add_distrib]
  -- Part A: inventory terms
  have hInv : (∑ p : Cell 16, (257 : ℕ) ^ (f p).val) =
      ∑ t : Fin 256, (Finset.univ.filter fun p : Cell 16 => f p = t).card * 257 ^ t.val := by
    have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Cell 16)))
      (t := (Finset.univ : Finset (Fin 256))) (g := f) (fun _ _ => Finset.mem_univ _)
      (fun p => (257 : ℕ) ^ (f p).val)
    rw [← h]
    refine Fintype.sum_congr _ _ fun t => ?_
    rw [Finset.sum_congr rfl (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp])]
    simp
  -- Part B: matching terms
  let firstTerm (x : Cell 16 × Fin 8) : ℕ :=
    match neighbor x.1 x.2.val with
    | none => (bitVal (f x.1) x.2.val + 1) * slot16 x.1 x.2.val
    | some _ => bitVal (f x.1) x.2.val * slot16 x.1 x.2.val
  let secondTerm (x : Cell 16 × Fin 8) : ℕ :=
    match neighbor x.1 x.2.val with
    | none => 0
    | some q => (1 - bitVal (f x.1) x.2.val) * slot16 q (opposite x.2.val)
  have hMatch_split :
      (∑ p : Cell 16, ∑ d : Fin 8,
        let bit : ℕ := if Nat.testBit (f p).val d.val then 1 else 0
        match neighbor p d.val with
        | none => (bit + 1) * slot16 p d.val
        | some q => bit * slot16 p d.val + (1 - bit) * slot16 q (opposite d.val)) =
      (∑ x : Cell 16 × Fin 8, firstTerm x) + (∑ x : Cell 16 × Fin 8, secondTerm x) := by
    rw [← Finset.sum_add_distrib,
      Fintype.sum_prod_type (f := fun x : Cell 16 × Fin 8 => firstTerm x + secondTerm x)]
    refine Fintype.sum_congr _ _ fun p => Fintype.sum_congr _ _ fun d => ?_
    dsimp only [firstTerm, secondTerm, bitVal]
    cases neighbor p d.val <;> simp
  have hSwap : (∑ x : Cell 16 × Fin 8, secondTerm x) =
      ∑ x : Cell 16 × Fin 8, secondTerm (swapPD x) := by
    exact (Equiv.sum_comp swapPD_involutive.toPerm secondTerm).symm
  have hMatch :
      (∑ p : Cell 16, ∑ d : Fin 8,
        let bit : ℕ := if Nat.testBit (f p).val d.val then 1 else 0
        match neighbor p d.val with
        | none => (bit + 1) * slot16 p d.val
        | some q => bit * slot16 p d.val + (1 - bit) * slot16 q (opposite d.val)) =
      ∑ x : Cell 16 × Fin 8, matchDigit f x.1 x.2 * slot16 x.1 x.2.val := by
    rw [hMatch_split, hSwap, ← Finset.sum_add_distrib]
    refine Fintype.sum_congr _ _ fun x => ?_
    rcases x with ⟨p, d⟩
    dsimp only [firstTerm, secondTerm, swapPD, matchDigit]
    cases h : neighbor p d.val with
    | none => simp [h]
    | some q =>
      dsimp only
      have hback : neighbor q (opposite d.val) = some p := (neighbor_symm d.isLt).1 h
      rw [hback, opposite_opposite, add_mul]
  rw [hInv, hMatch]
  -- Reindex RHS via slotEquiv
  rw [← Equiv.sum_comp slotEquiv (fun j => digitOf f j * 257 ^ j.val), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Fintype.sum_congr _ _ fun t => ?_
    unfold digitOf
    rw [Equiv.symm_apply_apply]
    rfl
  · refine Fintype.sum_congr _ _ fun x => ?_
    rcases x with ⟨p, d⟩
    unfold digitOf
    rw [Equiv.symm_apply_apply]
    rfl

private lemma totalWeight16_eq_target_iff (f : Cell 16 → Fin 256) :
    totalWeight16 f = target16 ↔ IsSolution (fun p => (tileEquiv 8).symm (f p)) := by
  have htarget : target16 = ∑ j : Fin (256 + 8 * 256), (1 : ℕ) * 257 ^ j.val := by
    unfold target16; simp
  have h1 : totalWeight16 f = target16 ↔ ∀ j : Fin (256 + 8 * 256), digitOf f j = 1 := by
    rw [totalWeight16_eq_sum_digits, htarget]
    constructor
    · intro heq
      have hfun := sum_digits_unique (by norm_num : 2 ≤ 257) (digitOf f) (fun _ => 1)
        (digitOf_lt_257 f) (fun _ => by norm_num) heq
      intro j; exact congrFun hfun j
    · intro hall
      refine Finset.sum_congr rfl fun j _ => by rw [hall j]
  rw [h1]
  have h2 : (∀ j : Fin (256 + 8 * 256), digitOf f j = 1) ↔
      (∀ t : Fin 256, (Finset.univ.filter fun p : Cell 16 => f p = t).card = 1) ∧
      (∀ (p : Cell 16) (d : Fin 8), matchDigit f p d = 1) := by
    constructor
    · intro hall
      refine ⟨fun t => ?_, fun p d => ?_⟩
      · have := hall (slotEquiv (Sum.inl t))
        simpa [digitOf] using this
      · have := hall (slotEquiv (Sum.inr (p, d)))
        simpa [digitOf] using this
    · rintro ⟨hinv, hmat⟩ j
      unfold digitOf
      cases hx : slotEquiv.symm j with
      | inl t => exact hinv t
      | inr pd => exact hmat pd.1 pd.2
  rw [h2]
  -- Relate fiber cardinality 1 to Bijective
  have hbij : (∀ t : Fin 256, (Finset.univ.filter fun p : Cell 16 => f p = t).card = 1) ↔
      Function.Bijective (fun p => (tileEquiv 8).symm (f p)) := by
    have hbi : Function.Bijective f ↔ Function.Bijective (fun p => (tileEquiv 8).symm (f p)) :=
      ⟨fun hf => (tileEquiv 8).symm.bijective.comp hf,
       fun hg => by
         have hcomp : ((tileEquiv 8) ∘ fun p => (tileEquiv 8).symm (f p)) = f := by
           funext p; exact (tileEquiv 8).apply_symm_apply (f p)
         rw [← hcomp]
         exact (tileEquiv 8).bijective.comp hg⟩
    rw [← hbi]
    constructor
    · intro hcard
      have hsurj : Function.Surjective f := fun t => by
        obtain ⟨p, hp⟩ := Finset.card_pos.1 (by rw [hcard t]; omega)
        exact ⟨p, (Finset.mem_filter.1 hp).2⟩
      exact (Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]⟩
    · intro hbf t
      obtain ⟨p, hp⟩ := hbf.2 t
      have hfilt : (Finset.univ.filter fun q : Cell 16 => f q = t) = {p} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hq => hbf.1 (hq.trans hp.symm), fun hq => hq ▸ hp⟩
      rw [hfilt, Finset.card_singleton]
  -- Relate matchDigit = 1 to matching condition
  have hmatch : (∀ (p : Cell 16) (d : Fin 8), matchDigit f p d = 1) ↔
      ∀ (p : Cell 16) (d : Fin 8),
        (tileEquiv 8).symm (f p) d = true ↔
          ∃ (q : Cell 16) (e : Fin 8),
            neighbor p d.val = some q ∧ e.val = opposite d.val ∧ (tileEquiv 8).symm (f q) e = true := by
    refine forall₂_congr fun p d => ?_
    unfold matchDigit bitVal
    change (match neighbor p d.val with
      | none => (if Nat.testBit (f p).val d.val then 1 else 0) + 1
      | some q => (if Nat.testBit (f p).val d.val then 1 else 0) +
          (1 - if Nat.testBit (f q).val (opposite d.val) then 1 else 0)) = 1 ↔ _
    cases hnb : neighbor p d.val with
    | none =>
      simp only [tileEquiv_symm_apply]
      cases hbit : Nat.testBit (f p).val d.val <;> simp
    | some q =>
      simp only [tileEquiv_symm_apply]
      have hd' : opposite d.val < 8 := opposite_lt d.isLt
      have hex : (∃ (q' : Cell 16) (e : Fin 8),
          some q = some q' ∧ e.val = opposite d.val ∧ Nat.testBit (f q').val e.val = true) ↔
          Nat.testBit (f q).val (opposite d.val) = true := by
        constructor
        · rintro ⟨q', e, hq', he, hbq⟩
          simp only [Option.some.injEq] at hq'
          subst hq'; rw [← he]; exact hbq
        · intro hbq
          exact ⟨q, ⟨opposite d.val, hd'⟩, rfl, rfl, hbq⟩
      rw [hex]
      cases Nat.testBit (f p).val d.val <;> cases Nat.testBit (f q).val (opposite d.val) <;> simp
  exact and_congr hbij hmatch

private lemma extract_digit_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {b : ℕ} (hb : Fintype.card (ι → α) < b)
    (w : ι → α → ℕ) (T : ℕ) (hT : 0 < T) :
    ((∏ p : ι, ∑ t : α, b ^ w p t) / b ^ T) % b =
      Nat.card { f : ι → α // (∑ p : ι, w p (f p)) = T } := by
  classical
  let E (f : ι → α) : ℕ := ∑ p : ι, w p (f p)
  have hprod : (∏ p : ι, ∑ t : α, b ^ w p t) = ∑ f : ι → α, b ^ E f := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  let U : Finset (ι → α) := Finset.univ
  let Alt := U.filter fun f => E f < T
  let Aeq := U.filter fun f => E f = T
  let Agt := U.filter fun f => T < E f
  have hU_card : U.card = Fintype.card (ι → α) := Finset.card_univ
  have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hb
  have hb_pow_pos : 0 < b ^ T := pow_pos hb_pos _
  have hpart : (∑ f ∈ U, b ^ E f) =
      (∑ f ∈ Alt, b ^ E f) + (∑ f ∈ Aeq, b ^ E f) + (∑ f ∈ Agt, b ^ E f) := by
    have hdisj1 : Disjoint Alt Aeq :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    have hdisj2 : Disjoint (Alt ∪ Aeq) Agt := by
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      simp only [Finset.mem_union, Alt, Aeq, Agt, Finset.mem_filter] at hf1 hf2
      omega
    have hunion : (Alt ∪ Aeq) ∪ Agt = U := by
      ext f
      simp only [Finset.mem_union, Alt, Aeq, Agt, Finset.mem_filter, U, Finset.mem_univ,
        true_and, iff_true]
      omega
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hSlt_lt : (∑ f ∈ Alt, b ^ E f) < b ^ T := by
    have hle : (∑ f ∈ Alt, b ^ E f) ≤ ∑ _f ∈ Alt, b ^ (T - 1) := by
      refine Finset.sum_le_sum fun f hf => ?_
      have hlt : E f < T := (Finset.mem_filter.1 hf).2
      exact Nat.pow_le_pow_right hb_pos (by omega)
    rw [Finset.sum_const, smul_eq_mul] at hle
    have hcard_lt : Alt.card < b :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans_eq hU_card) hb
    have hmul_lt : Alt.card * b ^ (T - 1) < b * b ^ (T - 1) :=
      Nat.mul_lt_mul_of_pos_right hcard_lt (pow_pos hb_pos _)
    have hpow_eq : b * b ^ (T - 1) = b ^ T := by
      conv_rhs => rw [← Nat.sub_add_cancel hT, pow_succ']
    omega
  have hSeq_eq : (∑ f ∈ Aeq, b ^ E f) = Aeq.card * b ^ T := by
    rw [Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.1 hf).2],
      Finset.sum_const, smul_eq_mul]
  let Q : ℕ := ∑ f ∈ Agt, b ^ (E f - T - 1)
  have hSgt_eq : (∑ f ∈ Agt, b ^ E f) = (Q * b) * b ^ T := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hgt : T < E f := (Finset.mem_filter.1 hf).2
    have hexp : E f = (E f - T - 1) + 1 + T := by omega
    conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
  have hsum_eq : (∑ f : ι → α, b ^ E f) =
      (∑ f ∈ Alt, b ^ E f) + (Aeq.card + Q * b) * b ^ T := by
    change (∑ f ∈ U, b ^ E f) = _
    rw [hpart, hSeq_eq, hSgt_eq, add_assoc, ← add_mul]
  rw [hsum_eq, Nat.add_mul_div_right _ _ hb_pow_pos, Nat.div_eq_of_lt hSlt_lt, zero_add,
    Nat.add_mul_mod_self_right]
  have hAeq_lt : Aeq.card < b :=
    lt_of_le_of_lt ((Finset.card_filter_le _ _).trans_eq hU_card) hb
  rw [Nat.mod_eq_of_lt hAeq_lt, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma diagonalCountValue_eq_param :
    diagonalCountValue = diagonalCountParam (2 ^ 2049) := rfl

private lemma part2_param (base : ℕ) (hcard_lt : Fintype.card (Cell 16 → Fin 256) < base) :
    solutionCount 16 8 = diagonalCountParam base := by
  classical
  have htarget_pos : 0 < ∑ j : Fin (256 + 8 * 256), (257 : ℕ) ^ j.val :=
    Finset.sum_pos (fun j _ => by positivity) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  unfold diagonalCountParam
  dsimp only
  rw [extract_digit_eq hcard_lt _ _ htarget_pos]
  unfold solutionCount
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ?_
  let eBoard : (Cell 16 → Fin 8 → Bool) ≃ (Cell 16 → Fin 256) :=
    Equiv.arrowCongr (Equiv.refl (Cell 16)) (tileEquiv 8)
  refine Equiv.subtypeEquiv eBoard fun b => ?_
  change IsSolution b ↔ totalWeight16 (eBoard b) = target16
  rw [totalWeight16_eq_target_iff]
  have hfun : (fun p => (tileEquiv 8).symm (eBoard b p)) = b := by
    funext p; exact (tileEquiv 8).symm_apply_apply (b p)
  rw [hfun]

private lemma part2 : solutionCount 16 8 = diagonalCountValue := by
  have hcard_lt : Fintype.card (Cell 16 → Fin 256) < 2 ^ 2049 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hpow : (256 : ℕ) ^ (16 * 16) = 2 ^ 2048 := by
      calc (256 : ℕ) ^ (16 * 16) = (2 ^ 8) ^ (16 * 16) := by rw [show (256 : ℕ) = 2 ^ 8 from rfl]
        _ = 2 ^ (8 * (16 * 16)) := (pow_mul 2 8 (16 * 16)).symm
        _ = 2 ^ 2048 := by rw [show 8 * (16 * 16) = 2048 from rfl]
    rw [hpow]
    exact Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : 2048 < 2049)
  exact (part2_param (2 ^ 2049) hcard_lt).trans diagonalCountValue_eq_param.symm

end OMA_mo_159600_Proof

open OMA_mo_159600_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_159600.main :=
  ⟨part1, part2⟩
