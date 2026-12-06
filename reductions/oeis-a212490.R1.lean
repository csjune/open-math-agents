import OMAStatements.S_oeis_a212490

-- Reduction oeis-a212490.R1 of A212490: Least number m > 1 such that A000203(x)*x = m has exactly n solutions.
-- Credit: @csjune
-- Reduces the conjecture a(n) <= 2^(n-1) * prod_{k=1..n} A000396(k) to the two classical conjectures
-- on perfect numbers: infinitude of perfect numbers (H1) and nonexistence of odd perfect numbers (H2).
-- Under H1 and H2, the first n perfect numbers are distinct even perfect numbers P_k = 2^(q_k - 1) * (2^q_k - 1),
-- and m = 2^(n-1) * prod_{k=1..n} P_k has exact solution count solCount m = n.

namespace OMA.R_oeis_a212490_R1

open OMA.S_oeis_a212490

/-- There are infinitely many perfect numbers. -/
def H1 : Prop :=
  {n : ℕ | Nat.Perfect n}.Infinite

/-- Every perfect number is even (no odd perfect numbers exist). -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Even n

section Helpers

private lemma sigma_one_eq_sum_divisors (n : ℕ) :
    ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

private lemma sigma_one_two_pow (k : ℕ) :
    ArithmeticFunction.sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
  have hsum : ∀ t : ℕ, ∑ j ∈ Finset.range (t + 1), 2 ^ (j * 1) = 2 ^ (t + 1) - 1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, mul_one]
      have hpos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (t + 2) = 2 ^ (t + 1) + 2 ^ (t + 1) := by ring
      omega
  exact hsum k

private lemma sigma_one_prime {p : ℕ} (hp : Nat.Prime p) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := 1) (i := 1) hp
  simpa [Finset.sum_range_succ, add_comm] using h

private lemma two_pow_odd_split {n : ℕ} (hn : 0 < n) :
    ∃ k u : ℕ, n = 2 ^ k * u ∧ Odd u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · obtain ⟨m, hm⟩ := he
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      obtain ⟨k, u, hmu, hu⟩ := ih m hm_lt hm_pos
      refine ⟨k + 1, u, ?_, hu⟩
      rw [hm, hmu, pow_succ]
      ring
    · exact ⟨0, n, by simp, Nat.not_even_iff_odd.mp he⟩

private lemma two_pow_mul_odd_eq {a b u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b ∧ u = v := by
  have hle : ∀ {x y r s : ℕ}, Odd r → Odd s → 2 ^ x * r = 2 ^ y * s → x ≤ y := by
    intro x y r s hr hs hxy
    by_contra hgt
    have hlt : y < x := Nat.lt_of_not_ge hgt
    have hpow : 2 ^ x = 2 ^ y * 2 ^ (x - y) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [hpow, mul_assoc] at hxy
    have hs_eq : 2 ^ (x - y) * r = s :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) hxy
    have h2dvd : 2 ∣ s := by
      rw [← hs_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) r
    exact (Nat.not_even_iff_odd.mpr hs) (even_iff_two_dvd.mpr h2dvd)
  have hab : a = b := le_antisymm (hle hu hv h) (hle hv hu h.symm)
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) h⟩

private lemma even_perfect_euler {n : ℕ} (he : Even n) (hp : Nat.Perfect n) :
    ∃ q : ℕ, 2 ≤ q ∧ Nat.Prime (2 ^ q - 1) ∧ n = 2 ^ (q - 1) * (2 ^ q - 1) := by
  have hn_pos : 0 < n := hp.2
  obtain ⟨k, u, hnu, hu_odd⟩ := two_pow_odd_split hn_pos
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    rw [hk, pow_zero, one_mul] at hnu
    rw [hnu] at he
    exact (Nat.not_even_iff_odd.mpr hu_odd) he
  have hsig : ArithmeticFunction.sigma 1 n = 2 * n := by
    rw [sigma_one_eq_sum_divisors]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hp
  have hcop_2u : Nat.Coprime (2 ^ k) u := by
    have h2u : ¬ 2 ∣ u := fun h => (Nat.not_even_iff_odd.mpr hu_odd) (even_iff_two_dvd.mpr h)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2u).pow_left k
  have hsig_mul : ArithmeticFunction.sigma 1 n =
      (2 ^ (k + 1) - 1) * ArithmeticFunction.sigma 1 u := by
    rw [hnu, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_2u, sigma_one_two_pow]
  have heq : (2 ^ (k + 1) - 1) * ArithmeticFunction.sigma 1 u = 2 ^ (k + 1) * u := by
    rw [← hsig_mul, hsig, hnu, pow_succ]
    ring
  have hcop_m : Nat.Coprime (2 ^ (k + 1) - 1) (2 ^ (k + 1)) := by
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := (Nat.sub_add_cancel h1).symm
    rw [h2]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hm_dvd_u : (2 ^ (k + 1) - 1) ∣ u := by
    have hdvd : (2 ^ (k + 1) - 1) ∣ 2 ^ (k + 1) * u := ⟨ArithmeticFunction.sigma 1 u, heq.symm⟩
    exact hcop_m.dvd_of_dvd_mul_left hdvd
  obtain ⟨d, hd⟩ := hm_dvd_u
  have hm_ge3 : 3 ≤ 2 ^ (k + 1) - 1 := by
    have h4 : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    rw [h0, mul_zero] at hd
    rw [hd, mul_zero] at hnu
    omega
  have hsig_u : ArithmeticFunction.sigma 1 u = u + d := by
    have h1 : (2 ^ (k + 1) - 1) * ArithmeticFunction.sigma 1 u =
        (2 ^ (k + 1) - 1) * (2 ^ (k + 1) * d) := by
      rw [heq, hd]
      ring
    have h2 : ArithmeticFunction.sigma 1 u = 2 ^ (k + 1) * d :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 ^ (k + 1) - 1) h1
    have h3 : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    rw [h2, h3, add_mul, one_mul, ← hd]
  have hd_eq1 : d = 1 := by
    by_contra hdne1
    have hd_gt1 : 1 < d := by omega
    have hu_gt_d : d < u := by
      rw [hd]
      nlinarith
    have hu_pos : 0 < u := by omega
    have hsub : ({1, d, u} : Finset ℕ) ⊆ u.divisors := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Nat.mem_divisors]
      rcases hr with rfl | rfl | rfl
      · exact ⟨one_dvd u, by omega⟩
      · exact ⟨⟨2 ^ (k + 1) - 1, by rw [hd]; ring⟩, by omega⟩
      · exact ⟨dvd_refl _, by omega⟩
    have hsum_le : ∑ r ∈ ({1, d, u} : Finset ℕ), r ≤ ∑ r ∈ u.divisors, r :=
      Finset.sum_le_sum_of_subset hsub
    have hsum3 : ∑ r ∈ ({1, d, u} : Finset ℕ), r = 1 + d + u := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      ring
    rw [← sigma_one_eq_sum_divisors, hsig_u] at hsum_le
    omega
  have hu_eq : u = 2 ^ (k + 1) - 1 := by rw [hd, hd_eq1, mul_one]
  have hu_prime : Nat.Prime u := by
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun r hr1 hru hr_dvd => ?_⟩
    have hu_pos : 0 < u := by omega
    have hsub : ({1, r, u} : Finset ℕ) ⊆ u.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      rcases hx with rfl | rfl | rfl
      · exact ⟨one_dvd u, by omega⟩
      · exact ⟨hr_dvd, by omega⟩
      · exact ⟨dvd_refl _, by omega⟩
    have hsum_le : ∑ x ∈ ({1, r, u} : Finset ℕ), x ≤ ∑ x ∈ u.divisors, x :=
      Finset.sum_le_sum_of_subset hsub
    have hsum3 : ∑ x ∈ ({1, r, u} : Finset ℕ), x = 1 + r + u := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton]
      ring
    rw [← sigma_one_eq_sum_divisors, hsig_u, hd_eq1] at hsum_le
    omega
  refine ⟨k + 1, by omega, hu_eq ▸ hu_prime, ?_⟩
  rw [hnu, hu_eq, Nat.add_sub_cancel]

private lemma coprime_prod_of_distinct_primes {ι : Type} (s : Finset ι) (M : ι → ℕ)
    (hprime : ∀ i ∈ s, Nat.Prime (M i))
    (hinj : Set.InjOn M (s : Set ι)) :
    (s : Set ι).Pairwise (Function.onFun Nat.Coprime M) := by
  intro i hi j hj hij
  have hne : M i ≠ M j := fun h => hij (hinj hi hj h)
  exact (Nat.coprime_primes (hprime i hi) (hprime j hj)).mpr hne

private lemma prod_dvd_of_prime_dvd {ι : Type} [DecidableEq ι] (S : Finset ι) (M : ι → ℕ)
    (y : ℕ) (hprime : ∀ i ∈ S, Nat.Prime (M i))
    (hinj : Set.InjOn M (S : Set ι)) (hdvd : ∀ i ∈ S, M i ∣ y) :
    (∏ i ∈ S, M i) ∣ y := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.prod_insert ha]
    have hprime' : ∀ i ∈ S', Nat.Prime (M i) := fun i hi => hprime i (Finset.mem_insert_of_mem hi)
    have hinj' : Set.InjOn M (S' : Set ι) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.subset_insert a S'))
    have hS'dvd : (∏ i ∈ S', M i) ∣ y := ih hprime' hinj' (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have ha_dvd : M a ∣ y := hdvd a (Finset.mem_insert_self a S')
    have hcop : Nat.Coprime (M a) (∏ i ∈ S', M i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      have hne : M a ≠ M i := fun h => ha (hinj (Finset.mem_insert_self a S') (Finset.mem_insert_of_mem hi) h ▸ hi)
      exact (Nat.coprime_primes (hprime a (Finset.mem_insert_self a S')) (hprime' i hi)).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hS'dvd

private lemma dvd_prod_distinct_primes_eq {ι : Type} [DecidableEq ι] (I : Finset ι) (M : ι → ℕ)
    {y : ℕ} (hy_pos : 0 < y) (hprime : ∀ i ∈ I, Nat.Prime (M i))
    (hinj : Set.InjOn M (I : Set ι)) (hdvd : y ∣ ∏ i ∈ I, M i) :
    ∃ S : Finset ι, S ⊆ I ∧ y = ∏ i ∈ S, M i := by
  let S : Finset ι := I.filter (fun i => M i ∣ y)
  have hS_sub : S ⊆ I := Finset.filter_subset _ I
  have hS_dvd : (∏ i ∈ S, M i) ∣ y :=
    prod_dvd_of_prime_dvd S M y (fun i hi => hprime i (hS_sub hi))
      (hinj.mono (Finset.coe_subset.mpr hS_sub)) (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨r, hr⟩ := hS_dvd
  have hr_eq1 : r = 1 := by
    by_contra hrne1
    have hr_pos : 0 < r := by
      by_contra hr0
      have h0 : r = 0 := by omega
      rw [h0, mul_zero] at hr
      omega
    obtain ⟨p, hp_prime, hp_dvd_r⟩ := Nat.exists_prime_and_dvd hrne1
    have hp_dvd_y : p ∣ y := by rw [hr]; exact dvd_mul_of_dvd_right hp_dvd_r _
    have hp_dvd_prod : p ∣ ∏ i ∈ I, M i := hp_dvd_y.trans hdvd
    obtain ⟨k, hkI, hpk⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime _).mp hp_dvd_prod
    have hp_eq : p = M k := ((Nat.prime_dvd_prime_iff_eq hp_prime (hprime k hkI)).mp hpk)
    subst hp_eq
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hkI, hp_dvd_y⟩
    have hprod_S : ∏ i ∈ S, M i = M k * ∏ i ∈ S.erase k, M i := (Finset.mul_prod_erase S M hkS).symm
    have hsq_dvd_y : M k * M k ∣ y := by
      rw [hr, hprod_S]
      obtain ⟨t, ht⟩ := hp_dvd_r
      rw [ht]
      exact ⟨(∏ i ∈ S.erase k, M i) * t, by ring⟩
    have hsq_dvd_prod : M k * M k ∣ ∏ i ∈ I, M i := hsq_dvd_y.trans hdvd
    rw [← Finset.mul_prod_erase I M hkI] at hsq_dvd_prod
    have hMk_dvd_rest : M k ∣ ∏ i ∈ I.erase k, M i :=
      (mul_dvd_mul_iff_left (hprime k hkI).ne_zero).mp hsq_dvd_prod
    obtain ⟨j, hj_er, hkj⟩ := (Prime.dvd_finsetProd_iff (hprime k hkI).prime _).mp hMk_dvd_rest
    have hj_ne : j ≠ k := (Finset.mem_erase.mp hj_er).1
    have hjI : j ∈ I := (Finset.mem_erase.mp hj_er).2
    have hMk_eq_Mj : M k = M j := (Nat.prime_dvd_prime_iff_eq (hprime k hkI) (hprime j hjI)).mp hkj
    exact hj_ne (hinj hjI hkI hMk_eq_Mj.symm)
  exact ⟨S, hS_sub, by rw [hr, hr_eq1, mul_one]⟩

private lemma prod_mersenne_le_two_pow_sum {ι : Type} [DecidableEq ι] (T : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ T, 2 ≤ q i) (hne : T.Nonempty) :
    (∏ i ∈ T, (2 ^ q i - 1)) + 1 ≤ 2 ^ (∑ i ∈ T, q i) := by
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a T' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    have hqa : 2 ≤ q a := hq a (Finset.mem_insert_self a T')
    have h2a : 4 ≤ 2 ^ q a := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ q a := Nat.pow_le_pow_right (by decide) hqa
    by_cases hT' : T'.Nonempty
    · have hih := ih (fun i hi => hq i (Finset.mem_insert_of_mem hi)) hT'
      have h2S : 1 ≤ 2 ^ (∑ i ∈ T', q i) := Nat.one_le_pow _ _ (by decide)
      set A := 2 ^ q a
      set B := 2 ^ (∑ i ∈ T', q i)
      set P := ∏ i ∈ T', (2 ^ q i - 1)
      have h1 : (A - 1) * (P + 1) ≤ (A - 1) * B := Nat.mul_le_mul_left _ hih
      have h2 : (A - 1) * (P + 1) = (A - 1) * P + (A - 1) := by ring
      have h3 : (A - 1) * B + B = A * B := by
        calc (A - 1) * B + B = (A - 1 + 1) * B := by ring
          _ = A * B := by rw [Nat.sub_add_cancel (by omega)]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT']
      simp only [Finset.prod_empty, mul_one, Finset.sum_empty, pow_zero]
      omega

private lemma prod_mersenne_lt_of_two_le_card {ι : Type} [DecidableEq ι] (T : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ T, 2 ≤ q i) (hcard : 2 ≤ T.card) :
    (∏ i ∈ T, (2 ^ q i - 1)) + 1 < 2 ^ (∑ i ∈ T, q i) := by
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T' := T.erase a
  have hT'_ne : T'.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem haT]
    omega
  have hqa : 2 ≤ q a := hq a haT
  have h2a : 4 ≤ 2 ^ q a := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ q a := Nat.pow_le_pow_right (by decide) hqa
  have ⟨b, hbT'⟩ := hT'_ne
  have hqb : 2 ≤ q b := hq b (Finset.mem_of_mem_erase hbT')
  have hsum_ge2 : 2 ≤ ∑ i ∈ T', q i := by
    calc 2 ≤ q b := hqb
      _ ≤ ∑ i ∈ T', q i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hbT'
  have h2S : 4 ≤ 2 ^ (∑ i ∈ T', q i) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (∑ i ∈ T', q i) := Nat.pow_le_pow_right (by decide) hsum_ge2
  have hih := prod_mersenne_le_two_pow_sum T' q (fun i hi => hq i (Finset.mem_of_mem_erase hi)) hT'_ne
  rw [← Finset.mul_prod_erase T (fun i => 2 ^ q i - 1) haT,
    ← Finset.add_sum_erase T q haT, pow_add]
  set A := 2 ^ q a
  set B := 2 ^ (∑ i ∈ T', q i)
  set P := ∏ i ∈ T', (2 ^ q i - 1)
  have h1 : (A - 1) * (P + 1) ≤ (A - 1) * B := Nat.mul_le_mul_left _ hih
  have h2 : (A - 1) * (P + 1) = (A - 1) * P + (A - 1) := by ring
  have h3 : (A - 1) * B + B = A * B := by
    calc (A - 1) * B + B = (A - 1 + 1) * B := by ring
      _ = A * B := by rw [Nat.sub_add_cancel (by omega)]
  omega

private lemma solCount_prod_even_perfect {n : ℕ} (hn : 1 ≤ n)
    (q : ℕ → ℕ)
    (hq_ge2 : ∀ i ∈ Finset.Icc 1 n, 2 ≤ q i)
    (hM_prime : ∀ i ∈ Finset.Icc 1 n, Nat.Prime (2 ^ q i - 1))
    (hq_inj : Set.InjOn q (Finset.Icc 1 n : Set ℕ)) :
    let m := 2 ^ (n - 1) * ∏ i ∈ Finset.Icc 1 n, (2 ^ (q i - 1) * (2 ^ q i - 1))
    1 < m ∧ solCount m = n := by
  intro m
  let I : Finset ℕ := Finset.Icc 1 n
  let M : ℕ → ℕ := fun i => 2 ^ q i - 1
  have hI_card : I.card = n := by simp [I]
  have hM_inj : Set.InjOn M (I : Set ℕ) := by
    intro i hi j hj hEq
    have h1 : 1 ≤ 2 ^ q i := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ q j := Nat.one_le_pow _ _ (by decide)
    have hpow : 2 ^ q i = 2 ^ q j := by
      have : 2 ^ q i - 1 + 1 = 2 ^ q j - 1 + 1 := congrArg (· + 1) hEq
      rwa [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at this
    exact hq_inj hi hj (Nat.pow_right_injective (by decide : 1 < 2) hpow)
  have hM_odd : ∀ i ∈ I, Odd (M i) := by
    intro i hi
    have hqi : 2 ≤ q i := hq_ge2 i hi
    have h2 : 2 ∣ 2 ^ q i := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := h2
    have ht_pos : 1 ≤ t := by
      have h4 : 4 ≤ 2 ^ q i := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ q i := Nat.pow_le_pow_right (by decide) hqi
      omega
    exact ⟨t - 1, by dsimp [M]; omega⟩
  have hprod_M_odd : ∀ S : Finset ℕ, S ⊆ I → Odd (∏ i ∈ S, M i) := by
    intro S hSI
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      rw [Finset.prod_insert ha]
      exact (hM_odd a (hSI (Finset.mem_insert_self a S'))).mul
        (ih (Finset.Subset.trans (Finset.subset_insert a S') hSI))
  let E : ℕ := (∑ i ∈ I, q i) - 1
  have hsum_q_ge : 2 * n ≤ ∑ i ∈ I, q i := by
    calc 2 * n = ∑ _i ∈ I, 2 := by rw [Finset.sum_const, hI_card, smul_eq_mul]; ring
      _ ≤ ∑ i ∈ I, q i := Finset.sum_le_sum fun i hi => hq_ge2 i hi
  have hm_eq : m = 2 ^ E * ∏ i ∈ I, M i := by
    dsimp [m, I, M]
    rw [Finset.prod_mul_distrib, ← mul_assoc, Finset.prod_pow_eq_pow_sum, ← pow_add]
    congr 2
    have hsum_sub : (∑ i ∈ Finset.Icc 1 n, (q i - 1)) + n = ∑ i ∈ Finset.Icc 1 n, q i := by
      calc (∑ i ∈ Finset.Icc 1 n, (q i - 1)) + n
          = (∑ i ∈ Finset.Icc 1 n, (q i - 1)) + ∑ _i ∈ Finset.Icc 1 n, 1 := by simp
        _ = ∑ i ∈ Finset.Icc 1 n, (q i - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i ∈ Finset.Icc 1 n, q i := Finset.sum_congr rfl fun i hi => by
            have := hq_ge2 i hi; omega
    dsimp [E, I]
    omega
  have hprod_M_pos : 0 < ∏ i ∈ I, M i :=
    Finset.prod_pos fun i hi => (hM_prime i hi).pos
  have hm_gt1 : 1 < m := by
    rw [hm_eq]
    have hE_ge1 : 1 ≤ E := by omega
    have h2E : 2 ≤ 2 ^ E := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by decide) hE_ge1
    nlinarith
  have hsigma_prod_M : ∀ S : Finset ℕ, S ⊆ I →
      ArithmeticFunction.sigma 1 (∏ i ∈ S, M i) = 2 ^ (∑ i ∈ S, q i) := by
    intro S hSI
    have hpair : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime M) :=
      coprime_prod_of_distinct_primes S M (fun i hi => hM_prime i (hSI hi))
        (hM_inj.mono (Finset.coe_subset.mpr hSI))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_prod M S hpair, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [sigma_one_prime (hM_prime i (hSI hi))]
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  let xfun : ℕ → ℕ := fun j => 2 ^ (q j - 1) * ∏ i ∈ I.erase j, M i
  have hxfun_sol : ∀ j ∈ I, xfun j ∈ (Finset.Icc 1 m).filter (fun x => ArithmeticFunction.sigma 1 x * x = m) := by
    intro j hjI
    have hcop : Nat.Coprime (2 ^ (q j - 1)) (∏ i ∈ I.erase j, M i) := by
      have hodd : Odd (∏ i ∈ I.erase j, M i) := hprod_M_odd (I.erase j) (Finset.erase_subset j I)
      have h2ndvd : ¬ 2 ∣ ∏ i ∈ I.erase j, M i :=
        fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).pow_left _
    have hsig_xj : ArithmeticFunction.sigma 1 (xfun j) = M j * 2 ^ (∑ i ∈ I.erase j, q i) := by
      dsimp [xfun]
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_two_pow, hsigma_prod_M (I.erase j) (Finset.erase_subset j I)]
      have hqj : 2 ≤ q j := hq_ge2 j hjI
      have hsub : q j - 1 + 1 = q j := by omega
      rw [hsub]
    have hprod_eq : ArithmeticFunction.sigma 1 (xfun j) * xfun j = m := by
      rw [hsig_xj, hm_eq]
      dsimp [xfun]
      have hE_eq : (∑ i ∈ I.erase j, q i) + (q j - 1) = E := by
        have hsum_er := Finset.add_sum_erase I q hjI
        have hqj := hq_ge2 j hjI
        dsimp [E]
        omega
      calc M j * 2 ^ (∑ i ∈ I.erase j, q i) * (2 ^ (q j - 1) * ∏ i ∈ I.erase j, M i)
          = (2 ^ (∑ i ∈ I.erase j, q i) * 2 ^ (q j - 1)) * (M j * ∏ i ∈ I.erase j, M i) := by ring
        _ = 2 ^ ((∑ i ∈ I.erase j, q i) + (q j - 1)) * ∏ i ∈ I, M i := by
            rw [← pow_add, Finset.mul_prod_erase I M hjI]
        _ = 2 ^ E * ∏ i ∈ I, M i := by rw [hE_eq]
    have hx_pos : 1 ≤ xfun j := by
      dsimp [xfun]
      have h1 : 1 ≤ 2 ^ (q j - 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ ∏ i ∈ I.erase j, M i :=
        Nat.succ_le_of_lt (Finset.prod_pos fun i hi => (hM_prime i (Finset.mem_of_mem_erase hi)).pos)
      nlinarith
    have hx_le : xfun j ≤ m := by
      have hsig_pos : 1 ≤ ArithmeticFunction.sigma 1 (xfun j) := by
        rw [hsig_xj]
        have h1 : 1 ≤ M j := (hM_prime j hjI).pos
        have h2 : 1 ≤ 2 ^ (∑ i ∈ I.erase j, q i) := Nat.one_le_pow _ _ (by decide)
        nlinarith
      nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx_pos, hx_le⟩, hprod_eq⟩
  have hxfun_inj : Set.InjOn xfun (I : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    by_contra hne
    have hj1_er : j₁ ∈ I.erase j₂ := Finset.mem_erase.mpr ⟨hne, hj₁⟩
    have hMj1_dvd : M j₁ ∣ xfun j₂ := by
      dsimp [xfun]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem M hj1_er) _
    rw [← heq] at hMj1_dvd
    have hMj1_prime : Nat.Prime (M j₁) := hM_prime j₁ hj₁
    have hcop2 : Nat.Coprime (M j₁) (2 ^ (q j₁ - 1)) := by
      have h2ndvd : ¬ 2 ∣ M j₁ := fun h => (Nat.not_even_iff_odd.mpr (hM_odd j₁ hj₁)) (even_iff_two_dvd.mpr h)
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).symm).pow_right _
    have hMj1_dvd_rest : M j₁ ∣ ∏ i ∈ I.erase j₁, M i :=
      hcop2.dvd_of_dvd_mul_left hMj1_dvd
    obtain ⟨k, hk_er, hkj⟩ := (Prime.dvd_finsetProd_iff hMj1_prime.prime _).mp hMj1_dvd_rest
    have hEqM : M j₁ = M k := (Nat.prime_dvd_prime_iff_eq hMj1_prime (hM_prime k (Finset.mem_of_mem_erase hk_er))).mp hkj
    exact (Finset.mem_erase.mp hk_er).1 (hM_inj (Finset.mem_of_mem_erase hk_er) hj₁ hEqM.symm)
  have hsol_eq_img :
      (Finset.Icc 1 m).filter (fun x => ArithmeticFunction.sigma 1 x * x = m) = I.image xfun := by
    apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨hxIcc, hxEq⟩ := Finset.mem_filter.mp hx
      have hx_pos : 0 < x := by linarith [(Finset.mem_Icc.mp hxIcc).1]
      obtain ⟨a, y, hxy, hy_odd⟩ := two_pow_odd_split hx_pos
      have hy_pos : 0 < y := by
        by_contra hy0
        have h0 : y = 0 := by omega
        rw [h0, mul_zero] at hxy
        omega
      have hy_dvd_m : y ∣ 2 ^ E * ∏ i ∈ I, M i := by
        rw [← hm_eq, ← hxEq, hxy]
        exact ⟨ArithmeticFunction.sigma 1 (2 ^ a * y) * 2 ^ a, by ring⟩
      have hcop_y2 : Nat.Coprime y (2 ^ E) := by
        have h2ndvd : ¬ 2 ∣ y := fun h => (Nat.not_even_iff_odd.mpr hy_odd) (even_iff_two_dvd.mpr h)
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).symm).pow_right E
      have hy_dvd_M : y ∣ ∏ i ∈ I, M i := hcop_y2.dvd_of_dvd_mul_left hy_dvd_m
      obtain ⟨S, hSI, hyS⟩ := dvd_prod_distinct_primes_eq I M hy_pos hM_prime hM_inj hy_dvd_M
      have hcop_2y : Nat.Coprime (2 ^ a) y := by
        have h2ndvd : ¬ 2 ∣ y := fun h => (Nat.not_even_iff_odd.mpr hy_odd) (even_iff_two_dvd.mpr h)
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2ndvd).pow_left a
      have hsig_x : ArithmeticFunction.sigma 1 x = (2 ^ (a + 1) - 1) * 2 ^ (∑ i ∈ S, q i) := by
        rw [hxy, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_2y,
          sigma_one_two_pow, hyS, hsigma_prod_M S hSI]
      have hpow_eq : 2 ^ (a + ∑ i ∈ S, q i) * ((2 ^ (a + 1) - 1) * ∏ i ∈ S, M i) =
          2 ^ E * ∏ i ∈ I, M i := by
        rw [← hm_eq, ← hxEq, hsig_x, hxy, hyS, pow_add]
        ring
      have h2a1_odd : Odd (2 ^ (a + 1) - 1) := by
        have h2 : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := h2
        have ht_pos : 1 ≤ t := by
          have h2le : 2 ≤ 2 ^ (a + 1) := by
            calc 2 = 2 ^ 1 := by decide
              _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        exact ⟨t - 1, by omega⟩
      have hsplit := two_pow_mul_odd_eq (h2a1_odd.mul (hprod_M_odd S hSI)) (hprod_M_odd I (Finset.Subset.refl I)) hpow_eq
      let T : Finset ℕ := I \ S
      have hST_sum : (∑ i ∈ S, q i) + (∑ i ∈ T, q i) = ∑ i ∈ I, q i := by
        rw [add_comm, Finset.sum_sdiff hSI]
      have hST_prod : (∏ i ∈ S, M i) * (∏ i ∈ T, M i) = ∏ i ∈ I, M i := by
        rw [mul_comm, Finset.prod_sdiff hSI]
      have ha1_eq : a + 1 = ∑ i ∈ T, q i := by
        have h1 := hsplit.1
        dsimp [E] at h1
        omega
      have hT_eq : 2 ^ (∑ i ∈ T, q i) - 1 = ∏ i ∈ T, M i := by
        have h2 := hsplit.2
        rw [← hST_prod] at h2
        have hS_pos : 0 < ∏ i ∈ S, M i := Finset.prod_pos fun i hi => (hM_prime i (hSI hi)).pos
        have h3 : 2 ^ (a + 1) - 1 = ∏ i ∈ T, M i :=
          Nat.eq_of_mul_eq_mul_right hS_pos (by rw [h2, mul_comm])
        rwa [ha1_eq] at h3
      have hT_card_ne0 : T.card ≠ 0 := by
        intro h0
        have hTe : T = ∅ := Finset.card_eq_zero.mp h0
        rw [hTe] at hT_eq
        simp at hT_eq
      have hT_card_lt2 : T.card < 2 := by
        by_contra hge2
        have hlt := prod_mersenne_lt_of_two_le_card T q
          (fun i hi => hq_ge2 i (Finset.sdiff_subset hi)) (by omega)
        have h1 : 1 ≤ 2 ^ (∑ i ∈ T, q i) := Nat.one_le_pow _ _ (by decide)
        dsimp [M] at hT_eq
        omega
      have hT_card1 : T.card = 1 := by omega
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hT_card1
      have hjI : j ∈ I := Finset.sdiff_subset (hj_eq.symm ▸ Finset.mem_singleton_self j)
      have hS_eq : S = I.erase j := by
        ext i
        simp only [Finset.mem_erase]
        constructor
        · intro hiS
          refine ⟨?_, hSI hiS⟩
          intro hij
          subst hij
          have hjT : i ∈ T := hj_eq.symm ▸ Finset.mem_singleton_self i
          exact (Finset.mem_sdiff.mp hjT).2 hiS
        · rintro ⟨hij, hiI⟩
          by_contra hiS
          have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨hiI, hiS⟩
          rw [hj_eq, Finset.mem_singleton] at hiT
          exact hij hiT
      have ha_eq : a = q j - 1 := by
        rw [hj_eq, Finset.sum_singleton] at ha1_eq
        omega
      refine Finset.mem_image.mpr ⟨j, hjI, ?_⟩
      dsimp [xfun]
      rw [hxy, hyS, ha_eq, hS_eq]
    · intro x hx
      obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hx
      exact hxfun_sol j hjI
  refine ⟨hm_gt1, ?_⟩
  unfold solCount
  rw [hsol_eq_img, Finset.card_image_of_injOn hxfun_inj, hI_card]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212490.main := by
  intro h1 h2 n hn
  have hinf : (Set.ofPred Nat.Perfect).Infinite := h1
  have hperf_mem : ∀ k : ℕ, 1 ≤ k → Nat.Perfect (perfectNum k) := fun k _ =>
    Nat.nth_mem_of_infinite hinf (k - 1)
  have heuler : ∀ k : ℕ, 1 ≤ k →
      ∃ q : ℕ, 2 ≤ q ∧ Nat.Prime (2 ^ q - 1) ∧ perfectNum k = 2 ^ (q - 1) * (2 ^ q - 1) :=
    fun k hk => even_perfect_euler (h2 _ (hperf_mem k hk)) (hperf_mem k hk)
  let q : ℕ → ℕ := fun k =>
    if hk : 1 ≤ k then (heuler k hk).choose else 2
  have hq_ge2 : ∀ k ∈ Finset.Icc 1 n, 2 ≤ q k := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp [q]
    rw [dif_pos hk1]
    exact (heuler k hk1).choose_spec.1
  have hM_prime : ∀ k ∈ Finset.Icc 1 n, Nat.Prime (2 ^ q k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp [q]
    rw [dif_pos hk1]
    exact (heuler k hk1).choose_spec.2.1
  have hP_eq : ∀ k ∈ Finset.Icc 1 n, perfectNum k = 2 ^ (q k - 1) * (2 ^ q k - 1) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp [q]
    rw [dif_pos hk1]
    exact (heuler k hk1).choose_spec.2.2
  have hq_inj : Set.InjOn q (Finset.Icc 1 n : Set ℕ) := by
    intro i hi j hj hqeq
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_coe.mp hi)).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_coe.mp hj)).1
    have hPeq : perfectNum i = perfectNum j := by
      rw [hP_eq i (Finset.mem_coe.mp hi), hP_eq j (Finset.mem_coe.mp hj), hqeq]
    have hmono : StrictMono (Nat.nth Nat.Perfect) := Nat.nth_strictMono hinf
    have hsub_eq : i - 1 = j - 1 := hmono.injective hPeq
    omega
  obtain ⟨hm_gt1, hsol⟩ := solCount_prod_even_perfect hn q hq_ge2 hM_prime hq_inj
  have hprod_eq : ∏ k ∈ Finset.Icc 1 n, (2 ^ (q k - 1) * (2 ^ q k - 1)) =
      ∏ k ∈ Finset.Icc 1 n, perfectNum k :=
    Finset.prod_congr rfl fun k hk => (hP_eq k hk).symm
  refine ⟨2 ^ (n - 1) * ∏ k ∈ Finset.Icc 1 n, perfectNum k, ?_, ?_, le_rfl⟩
  · rwa [← hprod_eq]
  · rwa [← hprod_eq]

end OMA.R_oeis_a212490_R1
