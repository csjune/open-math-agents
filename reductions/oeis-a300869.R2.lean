import OMAStatements.S_oeis_a300869

-- Reduction oeis-a300869.R2 of A300869: Odd numbers m such that sigma(x) = m has more than 1 solution.
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a300869_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Mersenne-repunit collisions (`q = 2`), with prime lengths `7 ≤ k < l`,
`k % 4 = 3`, `p % 4 = 1`, `k ∤ l - 1`, and `k ∤ p - 1`. -/
def H1 : Prop :=
  ∀ p k l : ℕ, p.Prime → k.Prime → l.Prime →
    7 ≤ k → k < l → k % 4 = 3 → p % 4 = 1 →
    ¬ k ∣ (l - 1) → ¬ k ∣ (p - 1) →
    ∑ i ∈ Finset.range k, p ^ i = ∑ i ∈ Finset.range l, 2 ^ i →
    ¬ (∑ i ∈ Finset.range k, p ^ i).Prime

/-- Odd prime bases `3 ≤ q < p` with smaller prime length `k = 7 < l`. -/
def H2 : Prop :=
  ∀ p q l : ℕ, p.Prime → q.Prime → l.Prime →
    3 ≤ q → q < p → 7 < l →
    ¬ 7 ∣ (l - 1) → ¬ 7 ∣ (p - 1) → ¬ l ∣ (q - 1) →
    ∑ i ∈ Finset.range 7, p ^ i = ∑ i ∈ Finset.range l, q ^ i →
    ¬ (∑ i ∈ Finset.range 7, p ^ i).Prime

/-- Odd prime bases `3 ≤ q < p` with both prime lengths `11 ≤ k < l`. -/
def H3 : Prop :=
  ∀ p q k l : ℕ, p.Prime → q.Prime → k.Prime → l.Prime →
    3 ≤ q → q < p → 11 ≤ k → k < l →
    ¬ k ∣ (l - 1) → ¬ k ∣ (p - 1) → ¬ l ∣ (q - 1) →
    ∑ i ∈ Finset.range k, p ^ i = ∑ i ∈ Finset.range l, q ^ i →
    ¬ (∑ i ∈ Finset.range k, p ^ i).Prime

section

private lemma sigma_prime_pow_of_prime (x : ℕ) (h : (σ 1 x).Prime) :
    ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ x = p ^ a := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h
    exact Nat.not_prime_zero h
  have hx1 : x ≠ 1 := by
    rintro rfl
    simp at h
    exact Nat.not_prime_one h
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime hx1
  have hcop : Nat.Coprime (p ^ x.factorization p) (x / p ^ x.factorization p) :=
    (Nat.coprime_ordCompl hp hx0).pow_left _
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self x p
  have hσ : σ 1 x = σ 1 (p ^ x.factorization p) * σ 1 (x / p ^ x.factorization p) := by
    conv_lhs => rw [← hsplit]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hpos : 0 < x.factorization p := hp.factorization_pos_of_dvd hx0 (Nat.minFac_dvd x)
  rw [hσ, Nat.prime_mul_iff] at h
  rcases h with ⟨-, h1⟩ | ⟨-, h1⟩
  · rw [sigma_eq_one_iff] at h1
    refine ⟨p, x.factorization p, hp, hpos, ?_⟩
    rw [h1, mul_one] at hsplit
    exact hsplit.symm
  · rw [sigma_eq_one_iff] at h1
    have : x.factorization p = 0 := by
      rcases Nat.pow_eq_one.mp h1 with h | h
      · exact absurd h hp.one_lt.ne'
      · exact h
    omega

private lemma rep_mul_pred_int (q n : ℕ) :
    ((q : ℤ) - 1) * (∑ i ∈ Finset.range n, (q : ℤ) ^ i) = (q : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma rep_mul_pred_nat {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (q - 1) * (∑ i ∈ Finset.range n, q ^ i) = q ^ n - 1 := by
  have h1 : 1 ≤ q ^ n := Nat.one_le_pow n q hq
  have hz := rep_mul_pred_int q n
  zify [hq, h1]
  simpa using hz

private lemma rep_strictMono_len {q : ℕ} (hq : 1 ≤ q) :
    StrictMono (fun k => ∑ i ∈ Finset.range k, q ^ i) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [Finset.sum_range_succ]
  have : 0 < q ^ k := pow_pos hq k
  omega

private lemma rep_strictMono_base {p q k : ℕ} (hqp : q < p) (hk : 2 ≤ k) :
    ∑ i ∈ Finset.range k, q ^ i < ∑ i ∈ Finset.range k, p ^ i := by
  refine Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left hqp.le i) ?_
  exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hqp⟩

private lemma rep_gt_len {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    k < ∑ i ∈ Finset.range k, p ^ i := by
  calc k = ∑ _i ∈ Finset.range k, (1 : ℕ) := by simp
    _ < ∑ i ∈ Finset.range k, p ^ i :=
      Finset.sum_lt_sum (fun i _ => Nat.one_le_pow i p (by omega))
        ⟨1, Finset.mem_range.mpr (by omega), by simp; omega⟩

private lemma rep_mul_factor (p u v : ℕ) (hp : 2 ≤ p) :
    ∑ i ∈ Finset.range (u * v), p ^ i =
      (∑ i ∈ Finset.range u, p ^ i) * (∑ j ∈ Finset.range v, (p ^ u) ^ j) := by
  have hsub : (p : ℤ) - 1 ≠ 0 := by omega
  have hcast : ((∑ i ∈ Finset.range (u * v), p ^ i : ℕ) : ℤ) =
      (((∑ i ∈ Finset.range u, p ^ i) * (∑ j ∈ Finset.range v, (p ^ u) ^ j) : ℕ) : ℤ) := by
    apply mul_left_cancel₀ hsub
    push_cast
    rw [rep_mul_pred_int p (u * v), ← mul_assoc, rep_mul_pred_int p u]
    have hv := rep_mul_pred_int (p ^ u) v
    push_cast at hv
    rw [hv, ← pow_mul]
  exact Int.ofNat.inj hcast

private lemma len_prime_of_rep_prime {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k)
    (hprime : (∑ i ∈ Finset.range k, p ^ i).Prime) : k.Prime := by
  by_contra hnp
  have hk1 : k ≠ 1 := by omega
  let u := k.minFac
  have hu : u.Prime := Nat.minFac_prime hk1
  have hudvd : u ∣ k := Nat.minFac_dvd k
  obtain ⟨v, hv⟩ := hudvd
  have hv2 : 2 ≤ v := by
    by_contra hlt
    have hv1 : v = 0 ∨ v = 1 := by omega
    rcases hv1 with rfl | rfl
    · omega
    · rw [mul_one] at hv
      exact hnp (hv ▸ hu)
  have hfac := rep_mul_factor p u v hp
  rw [← hv] at hfac
  rw [hfac, Nat.prime_mul_iff] at hprime
  have hgu : 1 < ∑ i ∈ Finset.range u, p ^ i := by
    have := hu.two_le
    exact lt_of_le_of_lt (by omega) (rep_gt_len hp hu.two_le)
  have hgv : 1 < ∑ j ∈ Finset.range v, (p ^ u) ^ j := by
    have hpu : 2 ≤ p ^ u := le_trans hp (Nat.le_self_pow hu.ne_zero p)
    exact lt_of_le_of_lt (by omega) (rep_gt_len hpu hv2)
  rcases hprime with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega

private lemma len_not_dvd_pred {p k : ℕ} (hp : 2 ≤ p) (hk : k.Prime)
    (hprime : (∑ i ∈ Finset.range k, p ^ i).Prime) : ¬ k ∣ (p - 1) := by
  intro hdvd
  have hmod : p % k = 1 % k := by
    obtain ⟨c, hc⟩ := hdvd
    have hp1 : p = k * c + 1 := by omega
    rw [hp1, Nat.mul_add_mod]
  have hsum : (∑ i ∈ Finset.range k, p ^ i) % k = 0 := by
    have hpow : ∀ i : ℕ, p ^ i % k = 1 % k := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, Nat.mul_mod, ih, hmod, ← Nat.mul_mod, one_mul]
    have hcongr : (∑ i ∈ Finset.range k, p ^ i) % k =
        (∑ _i ∈ Finset.range k, (1 % k)) % k := by
      rw [Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun i _ => hpow i
    rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_mod_right]
  have hkdvd : k ∣ ∑ i ∈ Finset.range k, p ^ i := Nat.dvd_of_mod_eq_zero hsum
  have hgt : k < ∑ i ∈ Finset.range k, p ^ i := rep_gt_len hp hk.two_le
  rcases hprime.eq_one_or_self_of_dvd k hkdvd with h1 | heq
  · exact hk.ne_one h1
  · omega

private lemma rep_succ_shift (q n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), q ^ i = 1 + q * ∑ i ∈ Finset.range n, q ^ i := by
  rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by rw [pow_succ']

private lemma short_len_not_dvd_long_pred {p q k l : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hk : k.Prime) (hqp : q < p) (hkl : k < l)
    (heq : ∑ i ∈ Finset.range k, p ^ i = ∑ i ∈ Finset.range l, q ^ i)
    (hprime : (∑ i ∈ Finset.range k, p ^ i).Prime) : ¬ k ∣ (l - 1) := by
  intro hdvd
  obtain ⟨a, ha⟩ := hdvd
  have ha1 : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    subst this
    have : l = 1 := by omega
    have := hk.two_le
    omega
  have hkpred : ¬ k ∣ (p - 1) := len_not_dvd_pred hp.two_le hk hprime
  have hshift : p * ∑ i ∈ Finset.range (k - 1), p ^ i =
      q * ∑ i ∈ Finset.range (l - 1), q ^ i := by
    have hk2 := hk.two_le
    have hk1 : k = (k - 1) + 1 := by omega
    have hl1 : l = (l - 1) + 1 := by omega
    have h1 := rep_succ_shift p (k - 1)
    have h2 := rep_succ_shift q (l - 1)
    rw [← hk1] at h1
    rw [← hl1] at h2
    omega
  have hpdvd1 : p ∣ q * (q ^ (l - 1) - 1) := by
    have hq1 : 1 ≤ q := hq.one_lt.le
    rw [← rep_mul_pred_nat hq1 (l - 1)]
    refine ⟨(q - 1) * ∑ i ∈ Finset.range (k - 1), p ^ i, ?_⟩
    calc q * ((q - 1) * ∑ i ∈ Finset.range (l - 1), q ^ i)
        = (q - 1) * (q * ∑ i ∈ Finset.range (l - 1), q ^ i) := by ring
      _ = (q - 1) * (p * ∑ i ∈ Finset.range (k - 1), p ^ i) := by rw [← hshift]
      _ = p * ((q - 1) * ∑ i ∈ Finset.range (k - 1), p ^ i) := by ring
  have hpnq : ¬ p ∣ q := Nat.not_dvd_of_pos_of_lt hq.pos hqp
  have hpdvd2 : p ∣ q ^ (l - 1) - 1 := (hp.dvd_mul.mp hpdvd1).resolve_left hpnq
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hpnq
  have hpow1 : (q : ZMod p) ^ (l - 1) = 1 := by
    have hz : ((q ^ (l - 1) - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hpdvd2
    have hle : 1 ≤ q ^ (l - 1) := Nat.one_le_pow _ _ hq.pos
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hz
    exact hz
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hd_l : orderOf (q : ZMod p) ∣ k * a := by
    rw [← ha]
    exact orderOf_dvd_of_pow_eq_one hpow1
  have hd_p : orderOf (q : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hknd : ¬ k ∣ orderOf (q : ZMod p) := fun h => hkpred (h.trans hd_p)
  have hcop : Nat.Coprime (orderOf (q : ZMod p)) k := (hk.coprime_iff_not_dvd.mpr hknd).symm
  have hd_a : orderOf (q : ZMod p) ∣ a := hcop.dvd_of_dvd_mul_left hd_l
  have hpow_a : (q : ZMod p) ^ a = 1 := by
    obtain ⟨r, hr⟩ := hd_a
    rw [hr, pow_mul, pow_orderOf_eq_one, one_pow]
  have hpdvd_a : p ∣ q ^ a - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hle : 1 ≤ q ^ a := Nat.one_le_pow _ _ hq.pos
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, hpow_a, sub_self]
  have hqa_pos : 0 < q ^ a - 1 := by
    have : 2 ≤ q ^ a := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
    omega
  have hp_lt_qa : p < q ^ a := by
    have hle := Nat.le_of_dvd hqa_pos hpdvd_a
    omega
  have hlt1 : ∑ i ∈ Finset.range k, p ^ i < p ^ k := by
    have hmul := rep_mul_pred_nat hp.one_lt.le k
    have hp2 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have hle : ∑ i ∈ Finset.range k, p ^ i ≤ (p - 1) * ∑ i ∈ Finset.range k, p ^ i :=
      Nat.le_mul_of_pos_left _ hp2
    have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    omega
  have hle2 : p ^ k ≤ q ^ (l - 1) := by
    rw [ha, pow_mul']
    exact Nat.pow_le_pow_left hp_lt_qa.le k
  have hlt3 : q ^ (l - 1) < ∑ i ∈ Finset.range l, q ^ i := by
    have hk2 := hk.two_le
    have hl1 : (l - 1) + 1 = l := by omega
    conv_rhs => rw [← hl1, Finset.sum_range_succ]
    have hpos : 0 < ∑ i ∈ Finset.range (l - 1), q ^ i := by
      have : 0 ∈ Finset.range (l - 1) := Finset.mem_range.mpr (by omega)
      exact Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨0, this, by simp⟩
    omega
  omega

private lemma len_three_case {p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hqp : q < p) (hl3 : 3 < l)
    (heq : ∑ i ∈ Finset.range 3, p ^ i = ∑ i ∈ Finset.range l, q ^ i) :
    ∑ i ∈ Finset.range 3, p ^ i = 31 := by
  have hlodd : Odd l := hl.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hlodd
  have hb2 : 2 ≤ b := by omega
  have hsum3 : ∑ i ∈ Finset.range 3, p ^ i = 1 + p + p ^ 2 := by
    simp [Finset.sum_range_succ]
  have hshift : p * (p + 1) = q * ∑ i ∈ Finset.range (2 * b), q ^ i := by
    have h1 := rep_succ_shift q (2 * b)
    rw [← hb, ← heq, hsum3] at h1
    nlinarith
  have hmul : p * (p + 1) * (q - 1) = q * (q ^ (2 * b) - 1) := by
    have hq1 : 1 ≤ q := hq.one_lt.le
    rw [← rep_mul_pred_nat hq1 (2 * b)]
    calc p * (p + 1) * (q - 1)
        = (q - 1) * (p * (p + 1)) := by ring
      _ = (q - 1) * (q * ∑ i ∈ Finset.range (2 * b), q ^ i) := by rw [hshift]
      _ = q * ((q - 1) * ∑ i ∈ Finset.range (2 * b), q ^ i) := by ring
  have hfact : q ^ (2 * b) - 1 = (q ^ b - 1) * (q ^ b + 1) := by
    have hqb1 : 1 ≤ q ^ b := Nat.one_le_pow _ _ hq.pos
    have hq2b1 : 1 ≤ q ^ (2 * b) := Nat.one_le_pow _ _ hq.pos
    zify [hqb1, hq2b1]
    rw [pow_mul']
    ring
  have hpdvd : p ∣ (q ^ b - 1) * (q ^ b + 1) := by
    have h1 : p ∣ q * ((q ^ b - 1) * (q ^ b + 1)) := by
      rw [← hfact, ← hmul]
      exact ⟨(p + 1) * (q - 1), by ring⟩
    exact (hp.dvd_mul.mp h1).resolve_left (Nat.not_dvd_of_pos_of_lt hq.pos hqp)
  have hqb_ge4 : 4 ≤ q ^ b :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (le_trans (Nat.pow_le_pow_left hq.two_le 2)
      (Nat.pow_le_pow_right hq.pos hb2))
  have hp_le : p ≤ q ^ b + 1 := by
    rcases hp.dvd_mul.mp hpdvd with hd | hd
    · have := Nat.le_of_dvd (by omega) hd
      omega
    · exact Nat.le_of_dvd (by omega) hd
  have hub : ∑ i ∈ Finset.range 3, p ^ i ≤ q ^ (2 * b) + 3 * q ^ b + 3 := by
    rw [hsum3]
    have hsq : q ^ (2 * b) = (q ^ b) ^ 2 := by rw [pow_mul']
    rw [hsq]
    nlinarith
  by_cases hb3 : 3 ≤ b
  · have hqbm1 : 4 ≤ q ^ (b - 1) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (le_trans (Nat.pow_le_pow_left hq.two_le 2)
        (Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ b - 1)))
    have hq2bm1 : 4 * q ^ b ≤ q ^ (2 * b - 1) := by
      have hexp : 2 * b - 1 = (b - 1) + b := by omega
      rw [hexp, pow_add]
      exact Nat.mul_le_mul_right _ hqbm1
    have hlb : 1 + q + q ^ (2 * b - 1) + q ^ (2 * b) ≤ ∑ i ∈ Finset.range l, q ^ i := by
      have hsub : ({0, 1, 2 * b - 1, 2 * b} : Finset ℕ) ⊆ Finset.range l := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      have hsum_sub := Finset.sum_le_sum_of_subset hsub (f := fun i => q ^ i)
      have h01 : (0 : ℕ) ∉ ({1, 2 * b - 1, 2 * b} : Finset ℕ) := by simp; omega
      have h12 : (1 : ℕ) ∉ ({2 * b - 1, 2 * b} : Finset ℕ) := by simp; omega
      have h23 : (2 * b - 1 : ℕ) ∉ ({2 * b} : Finset ℕ) := by simp; omega
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23,
        Finset.sum_singleton] at hsum_sub
      simp only [pow_zero, pow_one] at hsum_sub
      omega
    have := hq.two_le
    omega
  · have hb_eq : b = 2 := by omega
    have hl_eq : l = 5 := by omega
    rw [hl_eq] at heq
    have hsum5 : ∑ i ∈ Finset.range 5, q ^ i = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
      simp [Finset.sum_range_succ]
    rw [heq, hsum5, hb_eq] at hub
    have hq2 : q = 2 := by
      by_contra hne
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hq2_ge : 9 ≤ q ^ 2 := by nlinarith only [hq3]
      have hq3_ge : 3 * q ^ 2 ≤ q ^ 3 := by nlinarith only [hq3, hq2_ge]
      have h22 : q ^ (2 * 2) = q ^ 4 := rfl
      rw [h22] at hub
      nlinarith only [hub, hq3, hq2_ge, hq3_ge]
    rw [heq, hsum5, hq2]
    norm_num

private lemma len_five_impossible {p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hqp : q < p) (hl5 : 5 < l)
    (heq : ∑ i ∈ Finset.range 5, p ^ i = ∑ i ∈ Finset.range l, q ^ i)
    (hprime : (∑ i ∈ Finset.range 5, p ^ i).Prime) : False := by
  have hlodd : Odd l := hl.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hlodd
  have hb3 : 3 ≤ b := by omega
  have hsum5 : ∑ i ∈ Finset.range 5, p ^ i = 1 + p + p ^ 2 + p ^ 3 + p ^ 4 := by
    simp [Finset.sum_range_succ]
  have hXeq : (q : ℤ) * ((q ^ b : ℕ) : ℤ) ^ 2 =
      ((q : ℤ) - 1) * ((p : ℤ) ^ 4 + (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ)) + (q : ℤ) := by
    have hz1 := rep_mul_pred_int q l
    have hz2 : (∑ i ∈ Finset.range l, (q : ℤ) ^ i) =
        1 + (p : ℤ) + (p : ℤ) ^ 2 + (p : ℤ) ^ 3 + (p : ℤ) ^ 4 := by
      have h := congrArg (Nat.cast (R := ℤ)) (heq.symm.trans hsum5)
      simpa using h
    rw [hz2, hb] at hz1
    have hpow : (q : ℤ) ^ (2 * b + 1) = (q : ℤ) * ((q ^ b : ℕ) : ℤ) ^ 2 := by
      push_cast
      rw [pow_succ, pow_mul']
      ring
    linarith only [hz1, hpow]
  by_cases hp2q : p ≤ 2 * q
  · by_cases hq5 : 5 ≤ q
    · have hq7_le : q ^ 7 ≤ q ^ (2 * b + 1) := Nat.pow_le_pow_right hq.pos (by omega)
      have hq7_eq : (q : ℤ) ^ 7 ≤ (q : ℤ) * ((q ^ b : ℕ) : ℤ) ^ 2 := by
        have hcast : (q : ℤ) ^ 7 ≤ (q : ℤ) ^ (2 * b + 1) := by exact_mod_cast hq7_le
        have hpow : (q : ℤ) ^ (2 * b + 1) = (q : ℤ) * ((q ^ b : ℕ) : ℤ) ^ 2 := by
          push_cast
          rw [pow_succ, pow_mul']
          ring
        linarith only [hcast, hpow]
      have hp4_nat : p ^ 4 + p ^ 3 + p ^ 2 + p ≤ 20 * q ^ 4 := by
        have h1 : p ^ 4 ≤ 16 * q ^ 4 := by
          calc p ^ 4 ≤ (2 * q) ^ 4 := Nat.pow_le_pow_left hp2q 4
            _ = 16 * q ^ 4 := by ring
        have h2 : p ^ 3 ≤ 2 * q ^ 4 := by
          have : 8 * q ^ 3 ≤ 2 * q ^ 4 := by
            have : 4 ≤ q := by omega
            calc 8 * q ^ 3 = 2 * (4 * q ^ 3) := by ring
              _ ≤ 2 * (q * q ^ 3) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ this)
              _ = 2 * q ^ 4 := by ring
          calc p ^ 3 ≤ (2 * q) ^ 3 := Nat.pow_le_pow_left hp2q 3
            _ = 8 * q ^ 3 := by ring
            _ ≤ 2 * q ^ 4 := this
        have h3 : p ^ 2 ≤ q ^ 4 := by
          have : 4 * q ^ 2 ≤ q ^ 4 := by
            have : 4 ≤ q ^ 2 := by nlinarith only [hq5]
            calc 4 * q ^ 2 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ this
              _ = q ^ 4 := by ring
          calc p ^ 2 ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left hp2q 2
            _ = 4 * q ^ 2 := by ring
            _ ≤ q ^ 4 := this
        have h4 : p ≤ q ^ 4 := by
          have : 2 * q ≤ q ^ 4 := by
            have : 2 ≤ q ^ 3 := by
              have : 2 ≤ q := by omega
              exact le_trans this (Nat.le_self_pow (by decide) q)
            calc 2 * q ≤ q ^ 3 * q := Nat.mul_le_mul_right _ this
              _ = q ^ 4 := by ring
          omega
        omega
      have hq7_gt : (q - 1) * (20 * q ^ 4) + q < q ^ 7 := by
        have h1 : (q - 1) * (20 * q ^ 4) + q ≤ 20 * q ^ 5 + q := by
          have : (q - 1) * (20 * q ^ 4) ≤ q * (20 * q ^ 4) :=
            Nat.mul_le_mul_right _ (Nat.sub_le q 1)
          have hmul : q * (20 * q ^ 4) = 20 * q ^ 5 := by ring
          omega
        have h2 : q < q ^ 5 := by
          have hq2 : 1 < q := by omega
          calc q = q ^ 1 := (pow_one q).symm
            _ < q ^ 5 := Nat.pow_lt_pow_right hq2 (by decide)
        have h3 : 21 * q ^ 5 ≤ q ^ 7 := by
          have : 21 ≤ q ^ 2 := by nlinarith only [hq5]
          calc 21 * q ^ 5 ≤ q ^ 2 * q ^ 5 := Nat.mul_le_mul_right _ this
            _ = q ^ 7 := by ring
        omega
      have hnat_bound : (q - 1) * (p ^ 4 + p ^ 3 + p ^ 2 + p) + q < q ^ 7 :=
        lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp4_nat) q) hq7_gt
      have hz_bound : ((q : ℤ) - 1) * ((p : ℤ) ^ 4 + (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ)) +
          (q : ℤ) < (q : ℤ) ^ 7 := by
        have hq1 : 1 ≤ q := by omega
        have := Nat.cast_lt (α := ℤ).mpr hnat_bound
        push_cast [hq1] at this
        exact this
      linarith only [hXeq, hq7_eq, hz_bound]
    · have hq23 : q = 2 ∨ q = 3 := by
        have := hq.two_le
        rcases (show q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hq (by decide)
      rcases hq23 with rfl | rfl
      · have hp3 : p = 3 := by
          rcases (show p = 3 ∨ p = 4 by omega) with rfl | rfl
          · rfl
          · exact absurd hp (by decide)
        subst hp3
        rw [hsum5] at hprime
        norm_num at hprime
      · have hp5 : p = 5 := by
          rcases (show p = 4 ∨ p = 5 ∨ p = 6 by omega) with rfl | rfl | rfl
          · exact absurd hp (by decide)
          · rfl
          · exact absurd hp (by decide)
        subst hp5
        rw [hsum5] at hprime
        norm_num at hprime
  · push Not at hp2q
    let X : ℤ := (q ^ b : ℕ)
    have hX_pos : 0 < X := by dsimp only [X]; exact_mod_cast pow_pos hq.pos b
    have hq_ge2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
    have hp_gt2q : 2 * (q : ℤ) < (p : ℤ) := by exact_mod_cast hp2q
    have hq_pos : (0 : ℤ) < (q : ℤ) := by linarith only [hq_ge2]
    have hp_pos : (0 : ℤ) < (p : ℤ) := by linarith only [hq_ge2, hp_gt2q]
    have hpdvdX : (p : ℤ) ∣ (X - 1) * (X + 1) := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hmul : (p : ℤ) ∣ (q : ℤ) * ((X - 1) * (X + 1)) := by
        refine ⟨((q : ℤ) - 1) * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ) + 1), ?_⟩
        dsimp only [X]
        linarith only [hXeq]
      have hpnq : ¬ (p : ℤ) ∣ (q : ℤ) := by
        rw [Int.ofNat_dvd]
        exact Nat.not_dvd_of_pos_of_lt hq.pos hqp
      exact (hp_int.dvd_or_dvd hmul).resolve_left hpnq
    have hXform : ∃ s a : ℤ, (s = 1 ∨ s = -1) ∧ X = s + (p : ℤ) * a := by
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hp_int.dvd_or_dvd hpdvdX with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact ⟨1, a, Or.inl rfl, by linarith only [ha]⟩
      · exact ⟨-1, a, Or.inr rfl, by linarith only [ha]⟩
    obtain ⟨s, a, hs, hXa⟩ := hXform
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hsub1 : (p : ℤ) * (2 * s * (q : ℤ) * a + (q : ℤ) * (p : ℤ) * a ^ 2 -
        ((q : ℤ) - 1) * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ) + 1)) = 0 := by
      have h1 : (q : ℤ) * (s + (p : ℤ) * a) ^ 2 =
          ((q : ℤ) - 1) * ((p : ℤ) ^ 4 + (p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ)) + (q : ℤ) := by
        rw [← hXa]; exact hXeq
      linear_combination h1 - (q : ℤ) * hs2
    have hsub2 : 2 * s * (q : ℤ) * a + (q : ℤ) * (p : ℤ) * a ^ 2 =
        ((q : ℤ) - 1) * ((p : ℤ) ^ 3 + (p : ℤ) ^ 2 + (p : ℤ) + 1) := by
      have hp0 : (p : ℤ) ≠ 0 := ne_of_gt hp_pos
      have h0 := (mul_eq_zero.mp hsub1).resolve_left hp0
      linarith only [h0]
    let t : ℤ := s * ((q : ℤ) - 1) * ((p : ℤ) ^ 2 + (p : ℤ) + 1) - s * (q : ℤ) * a ^ 2
    have h2qa : 2 * (q : ℤ) * a = t * (p : ℤ) + s * ((q : ℤ) - 1) := by
      dsimp only [t]
      linear_combination s * hsub2 - 2 * (q : ℤ) * a * hs2
    let C : ℤ := ((q : ℤ) - 1) * (p : ℤ) + 2 * (q : ℤ)
    have h2qX : 2 * (q : ℤ) * X = t * (p : ℤ) ^ 2 + s * C := by
      dsimp only [C]
      linear_combination 2 * (q : ℤ) * hXa + (p : ℤ) * h2qa
    have hp2_pos : 0 < (p : ℤ) ^ 2 := by positivity
    have hD : (t ^ 2 - 4 * (q : ℤ) * ((q : ℤ) - 1)) * (p : ℤ) ^ 2 +
        2 * ((q : ℤ) - 1) * (s * t - 2 * (q : ℤ)) * (p : ℤ) +
        4 * s * t * (q : ℤ) + ((q : ℤ) - 1) ^ 2 - 4 * (q : ℤ) * ((q : ℤ) - 1) = 0 := by
      apply mul_left_cancel₀ (ne_of_gt hp2_pos)
      rw [mul_zero]
      have hsq : (t * (p : ℤ) ^ 2 + s * C) ^ 2 = 4 * (q : ℤ) * ((q : ℤ) * X ^ 2) := by
        rw [← h2qX]; ring
      rw [hXeq] at hsq
      dsimp only [C] at hsq
      linear_combination hsq - C ^ 2 * hs2
    have hC_pos : 0 < C := by dsimp only [C]; nlinarith only [hq_ge2, hp_gt2q]
    have h2qX_pos : 0 < 2 * (q : ℤ) * X := by positivity
    have hlo_sq : ((2 * (q : ℤ) - 2) * (p : ℤ) ^ 2 + C) ^ 2 < (2 * (q : ℤ) * X) ^ 2 := by
      have hid : ((2 * (q : ℤ) - 2) * (p : ℤ) ^ 2 + C) ^ 2 - (2 * (q : ℤ) * X) ^ 2 =
          (p : ℤ) ^ 2 * (((q : ℤ) - 1) * (-4 * (p : ℤ) ^ 2 - 4 * (p : ℤ) + 5 * (q : ℤ) - 1)) := by
        have h4 : (2 * (q : ℤ) * X) ^ 2 = 4 * (q : ℤ) * ((q : ℤ) * X ^ 2) := by ring
        rw [h4, hXeq]
        dsimp only [C]
        ring
      have hneg : ((q : ℤ) - 1) * (-4 * (p : ℤ) ^ 2 - 4 * (p : ℤ) + 5 * (q : ℤ) - 1) < 0 := by
        have h1 : -4 * (p : ℤ) ^ 2 - 4 * (p : ℤ) + 5 * (q : ℤ) - 1 < 0 := by
          nlinarith only [hq_ge2, hp_gt2q]
        nlinarith only [hq_ge2, h1]
      nlinarith only [hid, hneg, hp2_pos]
    have ht_ge : 2 * (q : ℤ) - 1 ≤ t := by
      by_contra hlt
      have ht_le : t ≤ 2 * (q : ℤ) - 2 := by omega
      have hle_val : 2 * (q : ℤ) * X ≤ (2 * (q : ℤ) - 2) * (p : ℤ) ^ 2 + C := by
        rw [h2qX]
        have hsC : s * C ≤ C := by rcases hs with rfl | rfl <;> nlinarith only [hC_pos]
        nlinarith only [ht_le, hp2_pos, hsC]
      nlinarith only [hle_val, h2qX_pos, hlo_sq]
    rcases hs with rfl | rfl
    · have hhi_sq : (2 * (q : ℤ) * X) ^ 2 < ((2 * (q : ℤ) - 1) * (p : ℤ) ^ 2 + C) ^ 2 := by
        have hid : ((2 * (q : ℤ) - 1) * (p : ℤ) ^ 2 + C) ^ 2 - (2 * (q : ℤ) * X) ^ 2 =
            (p : ℤ) ^ 2 * (((p : ℤ) - ((q : ℤ) - 1)) ^ 2 + 4 * (q : ℤ) ^ 2) := by
          have h4 : (2 * (q : ℤ) * X) ^ 2 = 4 * (q : ℤ) * ((q : ℤ) * X ^ 2) := by ring
          rw [h4, hXeq]
          dsimp only [C]
          ring
        have hpos : 0 < ((p : ℤ) - ((q : ℤ) - 1)) ^ 2 + 4 * (q : ℤ) ^ 2 := by positivity
        nlinarith only [hid, hpos, hp2_pos]
      have hge_val : (2 * (q : ℤ) - 1) * (p : ℤ) ^ 2 + C ≤ 2 * (q : ℤ) * X := by
        rw [h2qX]
        nlinarith only [ht_ge, hp2_pos]
      have hlhs_pos : 0 < (2 * (q : ℤ) - 1) * (p : ℤ) ^ 2 + C := by
        nlinarith only [hq_ge2, hp2_pos, hC_pos]
      nlinarith only [hge_val, hlhs_pos, h2qX_pos, hhi_sq]
    · have ht_le : t ≤ 2 * (q : ℤ) - 1 := by
        by_contra hgt
        have ht_ge2q : 2 * (q : ℤ) ≤ t := by omega
        have hhi_sq : (2 * (q : ℤ) * X) ^ 2 < (2 * (q : ℤ) * (p : ℤ) ^ 2 - C) ^ 2 := by
          have hid : (2 * (q : ℤ) * (p : ℤ) ^ 2 - C) ^ 2 - (2 * (q : ℤ) * X) ^ 2 =
              (p : ℤ) ^ 2 * (4 * (q : ℤ) * (p : ℤ) * ((p : ℤ) - 2 * ((q : ℤ) - 1)) -
                11 * (q : ℤ) ^ 2 + 2 * (q : ℤ) + 1) := by
            have h4 : (2 * (q : ℤ) * X) ^ 2 = 4 * (q : ℤ) * ((q : ℤ) * X ^ 2) := by ring
            rw [h4, hXeq]
            dsimp only [C]
            ring
          have hpos : 0 < 4 * (q : ℤ) * (p : ℤ) * ((p : ℤ) - 2 * ((q : ℤ) - 1)) -
              11 * (q : ℤ) ^ 2 + 2 * (q : ℤ) + 1 := by
            have h3 : (3 : ℤ) ≤ (p : ℤ) - 2 * ((q : ℤ) - 1) := by omega
            have h12 : 12 * (q : ℤ) * (p : ℤ) ≤
                4 * (q : ℤ) * (p : ℤ) * ((p : ℤ) - 2 * ((q : ℤ) - 1)) := by
              have hqp_pos : 0 < 4 * (q : ℤ) * (p : ℤ) := by positivity
              nlinarith only [h3, hqp_pos]
            nlinarith only [h12, hq_ge2, hp_gt2q]
          nlinarith only [hid, hpos, hp2_pos]
        have hge_val : 2 * (q : ℤ) * (p : ℤ) ^ 2 - C ≤ 2 * (q : ℤ) * X := by
          rw [h2qX]
          nlinarith only [ht_ge2q, hp2_pos]
        have hlhs_pos : 0 < 2 * (q : ℤ) * (p : ℤ) ^ 2 - C := by
          dsimp only [C]
          nlinarith only [hq_ge2, hp_gt2q]
        nlinarith only [hge_val, hlhs_pos, h2qX_pos, hhi_sq]
      have ht_eq : t = 2 * (q : ℤ) - 1 := by omega
      rw [ht_eq] at hD
      let A : ℤ := 8 * (q : ℤ) ^ 2 - 10 * (q : ℤ) + 2
      let B : ℤ := 11 * (q : ℤ) ^ 2 - 6 * (q : ℤ) - 1
      have hpAB : (p : ℤ) * ((p : ℤ) - A) = B := by
        dsimp only [A, B]
        linarith only [hD]
      have hB_pos : 0 < B := by dsimp only [B]; nlinarith only [hq_ge2]
      have hpa_pos : 1 ≤ (p : ℤ) - A := by
        by_contra hle
        have hle0 : (p : ℤ) - A ≤ 0 := by omega
        have hprod : (p : ℤ) * ((p : ℤ) - A) ≤ 0 := by nlinarith only [hp_pos, hle0]
        linarith only [hpAB, hB_pos, hprod]
      by_cases hpa1 : (p : ℤ) - A = 1
      · rw [hpa1, mul_one] at hpAB
        have hdiff : A + 1 < B := by dsimp only [A, B]; nlinarith only [hq_ge2]
        linarith only [hpa1, hpAB, hdiff]
      · have hpa2 : 2 ≤ (p : ℤ) - A := by omega
        have hp_ge : A + 2 ≤ (p : ℤ) := by linarith only [hpa2]
        have hA_pos : 0 < A + 2 := by dsimp only [A]; nlinarith only [hq_ge2]
        have hprod_ge : 2 * (A + 2) ≤ (p : ℤ) * ((p : ℤ) - A) := by
          nlinarith only [hpa2, hp_ge, hA_pos]
        have hB_lt : B < 2 * (A + 2) := by dsimp only [A, B]; nlinarith only [hq_ge2]
        linarith only [hpAB, hprod_ge, hB_lt]

private lemma base_two_mod_four {p k l : ℕ} (hp : p.Prime) (hk : k.Prime)
    (hp2 : 2 < p) (hk3 : 3 ≤ k) (hl3 : 3 ≤ l)
    (heq : ∑ i ∈ Finset.range k, p ^ i = ∑ i ∈ Finset.range l, 2 ^ i) :
    k % 4 = 3 ∧ p % 4 = 1 := by
  have hpodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hkodd : Odd k := hk.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hkodd
  have hrhs : (∑ i ∈ Finset.range l, 2 ^ i) % 4 = 3 := by
    have hmul := rep_mul_pred_nat (by decide : 1 ≤ 2) l
    simp only [Nat.reduceSub, one_mul] at hmul
    have h4dvd : 4 ∣ 2 ^ l := by
      have hl2 : 2 ≤ l := by omega
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hl2
      rw [hr, pow_add]
      exact ⟨2 ^ r, by ring⟩
    obtain ⟨t, ht⟩ := h4dvd
    have ht1 : 1 ≤ t := by
      have : 0 < 2 ^ l := pow_pos (by decide) l
      omega
    omega
  have hlhs_all : ∀ n : ℕ, (∑ i ∈ Finset.range (2 * n + 1), p ^ i) % 4 = (1 + n * (p + 1)) % 4 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
      have hp2mod : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [pow_two, Nat.mul_mod, h]
      have heven : p ^ (2 * n + 2) % 4 = 1 := by
        have h1 : 2 * n + 2 = 2 * (n + 1) := by ring
        rw [h1, pow_mul, Nat.pow_mod, hp2mod, one_pow]
        rfl
      have hodd : p ^ (2 * n + 1) % 4 = p % 4 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2mod, one_pow]
        omega
      have hstep : (∑ i ∈ Finset.range (2 * n + 1), p ^ i + p ^ (2 * n + 1) + p ^ (2 * n + 2)) % 4 =
          ((∑ i ∈ Finset.range (2 * n + 1), p ^ i) % 4 + p ^ (2 * n + 1) % 4 +
            p ^ (2 * n + 2) % 4) % 4 := by omega
      rw [hstep, ih, hodd, heven]
      have : 1 + (n + 1) * (p + 1) = (1 + n * (p + 1)) + p + 1 := by ring
      rw [this]
      omega
  have hlhs := hlhs_all m
  rw [hm] at heq
  rw [heq] at hlhs
  have hmod : (1 + m * (p + 1)) % 4 = 3 := hlhs.symm.trans hrhs
  have hm_odd : m % 2 = 1 := by
    by_contra hme
    have : (m * (p + 1)) % 4 = 0 := by
      have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
      have hp2' : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨a, rfl⟩ := hm2
      obtain ⟨b, hb⟩ := hp2'
      rw [hb]
      have : 2 * a * (2 * b) = 4 * (a * b) := by ring
      rw [this, Nat.mul_mod_right]
    omega
  have hp1 : p % 4 = 1 := by
    have : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases this with h | h
    · exact h
    · have : (m * (p + 1)) % 4 = 0 := by
        have h4p : 4 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
        obtain ⟨b, hb⟩ := h4p
        rw [hb]
        have : m * (4 * b) = 4 * (m * b) := by ring
        rw [this, Nat.mul_mod_right]
      omega
  exact ⟨by omega, hp1⟩

private lemma exp_one_case (p q b : ℕ) (hp : p.Prime) (hq : q.Prime) (hb : 1 ≤ b)
    (hodd : Odd (∑ i ∈ Finset.range 2, p ^ i))
    (he : ∑ i ∈ Finset.range 2, p ^ i = ∑ i ∈ Finset.range (b + 1), q ^ i) :
    q = p ∧ b = 1 := by
  have hs2 : ∑ i ∈ Finset.range 2, p ^ i = 1 + p := by simp [Finset.sum_range_succ]
  rw [hs2] at hodd he
  have hp2 : p = 2 := by
    rcases hp.eq_two_or_odd with rfl | h
    · rfl
    · obtain ⟨j, hj⟩ := hodd
      omega
  subst hp2
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have : b = 1 := by omega
    subst this
    have hs2' : ∑ i ∈ Finset.range 2, q ^ i = 1 + q := by simp [Finset.sum_range_succ]
    rw [hs2'] at he
    exact ⟨by omega, rfl⟩
  · have hge : 7 ≤ ∑ i ∈ Finset.range (b + 1), q ^ i := by
      have h1 := (rep_strictMono_len hq.one_lt.le).monotone (show 3 ≤ b + 1 by omega)
      have h3 : ∑ i ∈ Finset.range 3, q ^ i = 1 + q + q ^ 2 := by simp [Finset.sum_range_succ]
      rw [h3] at h1
      have := hq.two_le
      nlinarith
    omega

private lemma core_dispatch (h1 : H1) (h2 : H2) (h3 : H3)
    {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : k.Prime) (hl : l.Prime)
    (hqp : q < p) (hkl : k < l) (hk3 : 3 ≤ k)
    (heq : ∑ i ∈ Finset.range k, p ^ i = ∑ i ∈ Finset.range l, q ^ i)
    (hprime : (∑ i ∈ Finset.range k, p ^ i).Prime) :
    ∑ i ∈ Finset.range k, p ^ i = 31 := by
  by_cases hk_eq3 : k = 3
  · subst hk_eq3
    exact len_three_case hp hq hl hqp hkl heq
  by_cases hk_eq5 : k = 5
  · subst hk_eq5
    exact absurd (len_five_impossible hp hq hl hqp hkl heq hprime) id
  have hk7 : 7 ≤ k := by
    rcases (show k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k by omega) with rfl | rfl | rfl | rfl | h
    · exact absurd rfl hk_eq3
    · exact absurd hk (by decide)
    · exact absurd rfl hk_eq5
    · exact absurd hk (by decide)
    · exact h
  have hnd_l : ¬ k ∣ (l - 1) := short_len_not_dvd_long_pred hp hq hk hqp hkl heq hprime
  have hnd_p : ¬ k ∣ (p - 1) := len_not_dvd_pred hp.two_le hk hprime
  have hnd_q : ¬ l ∣ (q - 1) := len_not_dvd_pred hq.two_le hl (heq ▸ hprime)
  by_cases hq2 : q = 2
  · subst hq2
    obtain ⟨hk4, hp4⟩ := base_two_mod_four hp hk hqp hk3 (by omega) heq
    exact absurd hprime (h1 p k l hp hk hl hk7 hkl hk4 hp4 hnd_l hnd_p heq)
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    by_cases hk_eq7 : k = 7
    · subst hk_eq7
      exact absurd hprime (h2 p q l hp hq hl hq3 hqp hkl hnd_l hnd_p hnd_q heq)
    · have hk11 : 11 ≤ k := by
        rcases (show k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ 11 ≤ k by omega) with
          rfl | rfl | rfl | rfl | h
        · exact absurd rfl hk_eq7
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
        · exact h
      exact absurd hprime (h3 p q k l hp hq hk hl hq3 hqp hk11 hkl hnd_l hnd_p hnd_q heq)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a300869.main := by
  intro h1 h2 h3 m hm hodd ⟨x, y, hxy, hx, hy⟩
  obtain ⟨p, a, hp, ha, rfl⟩ := sigma_prime_pow_of_prime x (hx ▸ hm)
  obtain ⟨q, b, hq, hb, rfl⟩ := sigma_prime_pow_of_prime y (hy ▸ hm)
  rw [sigma_one_apply_prime_pow hp] at hx
  rw [sigma_one_apply_prime_pow hq] at hy
  have he : ∑ i ∈ Finset.range (a + 1), p ^ i = ∑ i ∈ Finset.range (b + 1), q ^ i :=
    hx.trans hy.symm
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · have ha1 : a = 1 := by omega
    subst ha1
    obtain ⟨rfl, rfl⟩ := exp_one_case p q b hp hq hb (hx ▸ hodd) he
    exact absurd rfl hxy
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have hb1 : b = 1 := by omega
    subst hb1
    obtain ⟨rfl, rfl⟩ := exp_one_case q p a hq hp ha (hy ▸ hodd) he.symm
    exact absurd rfl hxy
  have hk_prime : (a + 1).Prime := len_prime_of_rep_prime hp.two_le (by omega) (hx ▸ hm)
  have hl_prime : (b + 1).Prime := len_prime_of_rep_prime hq.two_le (by omega) (hy ▸ hm)
  by_cases hpq : p = q
  · subst hpq
    have hab : a ≠ b := fun h => hxy (by rw [h])
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · have := rep_strictMono_len hp.one_lt.le (show a + 1 < b + 1 by omega)
      dsimp only at this
      omega
    · have := rep_strictMono_len hp.one_lt.le (show b + 1 < a + 1 by omega)
      dsimp only at this
      omega
  rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
  · have hba : b + 1 < a + 1 := by
      by_contra hle
      push Not at hle
      have h1 : ∑ i ∈ Finset.range (a + 1), p ^ i < ∑ i ∈ Finset.range (a + 1), q ^ i :=
        rep_strictMono_base hlt (by omega)
      have h2 : ∑ i ∈ Finset.range (a + 1), q ^ i ≤ ∑ i ∈ Finset.range (b + 1), q ^ i :=
        (rep_strictMono_len hq.one_lt.le).monotone hle
      omega
    rw [← hy]
    exact core_dispatch h1 h2 h3 hq hp hl_prime hk_prime hlt hba (by omega) he.symm (hy ▸ hm)
  · have hab : a + 1 < b + 1 := by
      by_contra hle
      push Not at hle
      have h1 : ∑ i ∈ Finset.range (b + 1), q ^ i < ∑ i ∈ Finset.range (b + 1), p ^ i :=
        rep_strictMono_base hlt (by omega)
      have h2 : ∑ i ∈ Finset.range (b + 1), p ^ i ≤ ∑ i ∈ Finset.range (a + 1), p ^ i :=
        (rep_strictMono_len hp.one_lt.le).monotone hle
      omega
    rw [← hx]
    exact core_dispatch h1 h2 h3 hp hq hk_prime hl_prime hlt hab (by omega) he (hx ▸ hm)

end

end OMA.R_oeis_a300869_R2
