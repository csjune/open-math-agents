import OMAStatements.S_arxiv_2302_05784

-- Reduction arxiv-2302.05784.R2 of On the number of edges of cyclic subgroup graphs of finite groups
-- Credit: @csjune
-- uses note #823687
-- uses note #823692
-- uses note #823695
-- Reduces the even-order conjecture (arXiv:2302.05784) to Amiri's order-divisibility bijection
-- (JPAA 2024, arXiv:2002.11455), split into odd-order groups (H1) and even-order groups (H2).

namespace OMA.R_arxiv_2302_05784_R2

open OMA.S_arxiv_2302_05784

/-- Amiri-Ladisch order-divisibility bijection for finite groups of odd order. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) →
    ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ x : G, orderOf x ∣ orderOf (f x)

/-- Amiri order-divisibility bijection for finite groups of even order. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) →
    ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ x : G, orderOf x ∣ orderOf (f x)

section Helpers

private lemma exists_order_dvd_equiv (h1 : H1) (h2 : H2)
    (G : Type) [Group G] [Finite G] :
    ∃ f : G ≃ Multiplicative (ZMod (Nat.card G)), ∀ x : G, orderOf x ∣ orderOf (f x) := by
  rcases Nat.even_or_odd (Nat.card G) with he | ho
  · exact h2 G he
  · exact h1 G ho

/-! ### Part 1: Arithmetic lemmas for ω, φ, T, B, F -/

private lemma totient_pos_of_pos {d : ℕ} (hd : 0 < d) : 0 < Nat.totient d :=
  Nat.totient_pos.mpr hd

private lemma omega_eq_zero_iff {d : ℕ} (hd : 0 < d) :
    d.primeFactors.card = 0 ↔ d = 1 := by
  rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty]
  omega

private lemma omega_pos_of_one_lt {d : ℕ} (hd : 1 < d) : 0 < d.primeFactors.card := by
  have hne : d.primeFactors.card ≠ 0 := fun h => by
    have := (omega_eq_zero_iff (by omega)).mp h
    omega
  omega

private lemma primeFactors_mul_prime_of_dvd {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hpd : p ∣ d) :
    (p * d).primeFactors = d.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
  ext q
  simp only [Finset.mem_union, Finset.mem_singleton, Nat.mem_primeFactors, ne_eq]
  constructor
  · rintro (rfl | hq)
    · exact ⟨hp, hpd, by omega⟩
    · exact hq
  · intro hq
    exact Or.inr hq

private lemma primeFactors_mul_prime_of_not_dvd {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hpd : ¬ p ∣ d) :
    (p * d).primeFactors = insert p d.primeFactors ∧ p ∉ d.primeFactors := by
  have hnot : p ∉ d.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact fun h => hpd h.2.1
  refine ⟨?_, hnot⟩
  rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
  ext q
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

private lemma totient_mul_prime_of_dvd {p d : ℕ} (hp : p.Prime) (hpd : p ∣ d) :
    Nat.totient (p * d) = p * Nat.totient d :=
  Nat.totient_mul_of_prime_of_dvd hp hpd

private lemma totient_mul_prime_of_not_dvd {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) :
    Nat.totient (p * d) = (p - 1) * Nat.totient d := by
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hpd), Nat.totient_prime hp]

private lemma w0_anti {e d : ℕ} (hed : e ∣ d) (hd : 0 < d) :
    (1 : ℚ) / (Nat.totient d : ℚ) ≤ 1 / (Nat.totient e : ℚ) := by
  have he : 0 < e := Nat.pos_of_dvd_of_pos hed hd
  have hle : Nat.totient e ≤ Nat.totient d :=
    Nat.le_of_dvd (totient_pos_of_pos hd) (Nat.totient_dvd_of_dvd hed)
  have hpe : (0 : ℚ) < (Nat.totient e : ℚ) := by exact_mod_cast totient_pos_of_pos he
  have hpd : (0 : ℚ) < (Nat.totient d : ℚ) := by exact_mod_cast totient_pos_of_pos hd
  rw [div_le_div_iff₀ hpd hpe]
  have hq : (Nat.totient e : ℚ) ≤ (Nat.totient d : ℚ) := by exact_mod_cast hle
  linarith

private lemma w1_step_odd {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 0 < e) :
    (((p * e).primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient (p * e) : ℚ) ≤
      ((e.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient e : ℚ) := by
  have hpe_pos : 0 < p * e := Nat.mul_pos hp.pos he
  have hφe : (0 : ℚ) < (Nat.totient e : ℚ) := by exact_mod_cast totient_pos_of_pos he
  have hφpe : (0 : ℚ) < (Nat.totient (p * e) : ℚ) := by exact_mod_cast totient_pos_of_pos hpe_pos
  have hw0 : (0 : ℚ) ≤ (e.primeFactors.card : ℚ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ hφpe hφe]
  by_cases hpd : p ∣ e
  · rw [primeFactors_mul_prime_of_dvd hp he hpd, totient_mul_prime_of_dvd hp hpd]
    have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 1 ≤ p by omega)
    push_cast
    have hmul : ((e.primeFactors.card : ℚ) + 1) * (Nat.totient e : ℚ) * 1 ≤
        ((e.primeFactors.card : ℚ) + 1) * (Nat.totient e : ℚ) * (p : ℚ) := by
      gcongr
    linarith
  · obtain ⟨hpf, hnot⟩ := primeFactors_mul_prime_of_not_dvd hp he hpd
    rw [hpf, Finset.card_insert_of_notMem hnot, totient_mul_prime_of_not_dvd hp hpd]
    have hp2 : (2 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
    push_cast
    have hmul : ((e.primeFactors.card : ℚ) + 1) * (Nat.totient e : ℚ) * 2 ≤
        ((e.primeFactors.card : ℚ) + 1) * (Nat.totient e : ℚ) * ((p - 1 : ℕ) : ℚ) := by
      gcongr
    have hstep : ((e.primeFactors.card : ℚ) + 1 + 1) * (Nat.totient e : ℚ) ≤
        ((e.primeFactors.card : ℚ) + 1) * (Nat.totient e : ℚ) * 2 := by
      nlinarith
    linarith

private lemma w1_anti_odd {e d : ℕ} (hed : e ∣ d) (hd : Odd d) :
    ((d.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient d : ℚ) ≤
      ((e.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient e : ℚ) := by
  obtain ⟨k, rfl⟩ := hed
  have hd0 : 0 < e * k := Nat.pos_of_ne_zero (by rintro h; simp [h] at hd)
  have he0 : 0 < e := Nat.pos_of_mul_pos_right hd0
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left hd0
  have he_odd : Odd e := (Nat.odd_mul.mp hd).1
  have hk_odd : Odd k := (Nat.odd_mul.mp hd).2
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨k', rfl⟩ := hpk
      have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left hk0
      have hk'_lt : k' < p * k' := lt_mul_of_one_lt_left hk'_pos hp.one_lt
      have hp_odd : Odd p := (Nat.odd_mul.mp hk_odd).1
      have hk'_odd : Odd k' := (Nat.odd_mul.mp hk_odd).2
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        have hne2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hp_odd) (by decide)
        omega
      have hmul : e * (p * k') = p * (e * k') := by ring
      rw [hmul]
      have hstep := w1_step_odd hp hp3 (Nat.mul_pos he0 hk'_pos)
      have hrec := ih k' hk'_lt (Nat.odd_mul.mpr ⟨he_odd, hk'_odd⟩)
        (Nat.mul_pos he0 hk'_pos) hk'_pos hk'_odd
      exact hstep.trans hrec

private lemma w_step_odd {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 < e) :
    ((p * e).primeFactors.card : ℚ) / (Nat.totient (p * e) : ℚ) ≤
      (e.primeFactors.card : ℚ) / (Nat.totient e : ℚ) := by
  have he0 : 0 < e := by omega
  have hpe_pos : 0 < p * e := Nat.mul_pos hp.pos he0
  have hφe : (0 : ℚ) < (Nat.totient e : ℚ) := by exact_mod_cast totient_pos_of_pos he0
  have hφpe : (0 : ℚ) < (Nat.totient (p * e) : ℚ) := by exact_mod_cast totient_pos_of_pos hpe_pos
  have hw1 : (1 : ℚ) ≤ (e.primeFactors.card : ℚ) := by exact_mod_cast omega_pos_of_one_lt he
  rw [div_le_div_iff₀ hφpe hφe]
  by_cases hpd : p ∣ e
  · rw [primeFactors_mul_prime_of_dvd hp he0 hpd, totient_mul_prime_of_dvd hp hpd]
    have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 1 ≤ p by omega)
    push_cast
    have hmul : (e.primeFactors.card : ℚ) * (Nat.totient e : ℚ) * 1 ≤
        (e.primeFactors.card : ℚ) * (Nat.totient e : ℚ) * (p : ℚ) := by
      gcongr
    linarith
  · obtain ⟨hpf, hnot⟩ := primeFactors_mul_prime_of_not_dvd hp he0 hpd
    rw [hpf, Finset.card_insert_of_notMem hnot, totient_mul_prime_of_not_dvd hp hpd]
    have hp2 : (2 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
    push_cast
    have hmul : (e.primeFactors.card : ℚ) * (Nat.totient e : ℚ) * 2 ≤
        (e.primeFactors.card : ℚ) * (Nat.totient e : ℚ) * ((p - 1 : ℕ) : ℚ) := by
      gcongr
    have hstep : ((e.primeFactors.card : ℚ) + 1) * (Nat.totient e : ℚ) ≤
        (e.primeFactors.card : ℚ) * (Nat.totient e : ℚ) * 2 := by
      nlinarith
    linarith

private lemma w_anti_odd {e d : ℕ} (hed : e ∣ d) (hd : Odd d) (he : 1 < e) :
    (d.primeFactors.card : ℚ) / (Nat.totient d : ℚ) ≤
      (e.primeFactors.card : ℚ) / (Nat.totient e : ℚ) := by
  obtain ⟨k, rfl⟩ := hed
  have hd0 : 0 < e * k := Nat.pos_of_ne_zero (by rintro h; simp [h] at hd)
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left hd0
  have he_odd : Odd e := (Nat.odd_mul.mp hd).1
  have hk_odd : Odd k := (Nat.odd_mul.mp hd).2
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk1 : k = 1
    · subst hk1; simp
    · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨k', rfl⟩ := hpk
      have hk'_pos : 0 < k' := Nat.pos_of_mul_pos_left hk0
      have hk'_lt : k' < p * k' := lt_mul_of_one_lt_left hk'_pos hp.one_lt
      have hp_odd : Odd p := (Nat.odd_mul.mp hk_odd).1
      have hk'_odd : Odd k' := (Nat.odd_mul.mp hk_odd).2
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        have hne2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hp_odd) (by decide)
        omega
      have hek' : 1 < e * k' := by nlinarith
      have hmul : e * (p * k') = p * (e * k') := by ring
      rw [hmul]
      have hstep := w_step_odd hp hp3 hek'
      have hrec := ih k' hk'_lt (Nat.odd_mul.mpr ⟨he_odd, hk'_odd⟩)
        (Nat.mul_pos (by omega) hk'_pos) hk'_pos hk'_odd
      exact hstep.trans hrec

private lemma omega_add_one_le_totient_odd {d : ℕ} (hd : Odd d) :
    d.primeFactors.card + 1 ≤ Nat.totient d := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have h := w1_anti_odd (one_dvd d) hd
  simp only [Nat.primeFactors_one, Finset.card_empty, zero_add, Nat.totient_one, Nat.cast_one,
    div_one] at h
  have hφ : (0 : ℚ) < (Nat.totient d : ℚ) := by exact_mod_cast totient_pos_of_pos hd0
  rw [div_le_one hφ] at h
  exact_mod_cast h

private lemma split_prime_part {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    ∃ b u : ℕ, d = p ^ b * u ∧ ¬ p ∣ u ∧ 0 < u := by
  refine ⟨d.factorization p, d / p ^ (d.factorization p), ?_, ?_, ?_⟩
  · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd d p)).symm
  · exact Nat.not_dvd_ordCompl hp (by omega)
  · exact Nat.div_pos (Nat.le_of_dvd hd (Nat.ordProj_dvd d p)) (pow_pos hp.pos _)

private lemma divisors_prime_pow_mul_sum {p b u : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) (hu : 0 < u)
    (g : ℕ → ℕ) :
    ∑ d ∈ (p ^ b * u).divisors, g d =
      ∑ i ∈ Finset.range (b + 1), ∑ e ∈ u.divisors, g (p ^ i * e) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun x => p ^ x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    obtain ⟨hi, he⟩ := Finset.mem_product.mp hx
    rw [Finset.mem_range] at hi
    rw [Nat.mem_divisors] at he ⊢
    exact ⟨mul_dvd_mul (pow_dvd_pow p (by omega)) he.1, (Nat.mul_pos (pow_pos hp.pos _) hu).ne'⟩
  · intro x hx y hy hxy
    dsimp only at hxy
    obtain ⟨hxi, hxe⟩ := Finset.mem_product.mp hx
    obtain ⟨hyi, hye⟩ := Finset.mem_product.mp hy
    have hxe' : x.2 ∣ u := Nat.dvd_of_mem_divisors hxe
    have hye' : y.2 ∣ u := Nat.dvd_of_mem_divisors hye
    have hx2_not : ¬ p ∣ x.2 := fun h => hpu (h.trans hxe')
    have hy2_not : ¬ p ∣ y.2 := fun h => hpu (h.trans hye')
    have hx2_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hxe' hu
    have hy2_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hye' hu
    have hv : (p ^ x.1 * x.2).factorization p = (p ^ y.1 * y.2).factorization p :=
      congrArg (fun n => n.factorization p) hxy
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hx2_pos.ne',
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hy2_pos.ne',
      Finsupp.add_apply, Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same,
      hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hx2_not,
      Nat.factorization_eq_zero_of_not_dvd hy2_not, add_zero, add_zero] at hv
    have hx2_eq : x.2 = y.2 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos y.1) (by rw [hv] at hxy; exact hxy)
    exact Prod.ext hv hx2_eq
  · intro d hd
    rw [Finset.mem_coe, Nat.mem_divisors] at hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (Nat.mul_pos (pow_pos hp.pos _) hu)
    obtain ⟨i, e, rfl, hpe, _⟩ := split_prime_part hp hd0
    have hi_le : i ≤ b := by
      have hdvd : p ^ i ∣ p ^ b * u := (dvd_mul_right _ _).trans hd.1
      have hcop_i : Nat.Coprime (p ^ i) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left i
      have hdvd2 : p ^ i ∣ p ^ b := hcop_i.dvd_of_dvd_mul_right hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd2
    have he_dvd : e ∣ u := by
      have hdvd : e ∣ p ^ b * u := (dvd_mul_left _ _).trans hd.1
      have hcop_e : Nat.Coprime e (p ^ b) := ((hp.coprime_iff_not_dvd.mpr hpe).symm).pow_right b
      exact hcop_e.dvd_of_dvd_mul_left hdvd
    exact ⟨(i, e), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.mem_divisors.mpr ⟨he_dvd, hu.ne'⟩⟩), rfl⟩

private lemma T_prime_pow_mul {p b u : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (p ^ b * u).divisors.card = (b + 1) * u.divisors.card := by
  have hcop : Nat.Coprime (p ^ b) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left b
  rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma primeFactors_prime_pow_mul_card {p i e : ℕ} (hp : p.Prime) (hpe : ¬ p ∣ e)
    (he : 0 < e) :
    (p ^ i * e).primeFactors.card = e.primeFactors.card + if i = 0 then 0 else 1 := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [if_neg hi, Nat.primeFactors_mul (pow_ne_zero i hp.ne_zero) (by omega),
      Nat.primeFactors_pow p hi, hp.primeFactors]
    have hnot : p ∉ e.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact fun h => hpe h.2.1
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr hnot),
      Finset.card_singleton, add_comm]

private lemma B_prime_pow_mul {p b u : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) (hu : 0 < u) :
    (∑ d ∈ (p ^ b * u).divisors, d.primeFactors.card) =
      (b + 1) * (∑ e ∈ u.divisors, e.primeFactors.card) + b * u.divisors.card := by
  rw [divisors_prime_pow_mul_sum hp hpu hu]
  have hterm : ∀ i ∈ Finset.range (b + 1),
      ∑ e ∈ u.divisors, (p ^ i * e).primeFactors.card =
        (∑ e ∈ u.divisors, e.primeFactors.card) +
          if i = 0 then 0 else u.divisors.card := by
    intro i _
    have h1 : ∀ e ∈ u.divisors,
        (p ^ i * e).primeFactors.card = e.primeFactors.card + if i = 0 then 0 else 1 := by
      intro e he
      have heu : e ∣ u := Nat.dvd_of_mem_divisors he
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos heu hu
      exact primeFactors_prime_pow_mul_card hp (fun hpe => hpu (hpe.trans heu)) he0
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  congr 1
  rw [Finset.sum_range_succ']
  simp

private lemma F_prime_pow_mul {p b u : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u) (hu : 0 < u) :
    (∑ d ∈ (p ^ b * u).divisors, (d.primeFactors.card + 1)) =
      (b + 1) * (∑ e ∈ u.divisors, (e.primeFactors.card + 1)) + b * u.divisors.card := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [B_prime_pow_mul hp hpu hu, T_prime_pow_mul hp hpu]
  ring

private lemma T_prime_mul_le {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    (p * d).divisors.card ≤ 2 * d.divisors.card := by
  obtain ⟨b, u, rfl, hpu, _⟩ := split_prime_part hp hd
  have heq : p * (p ^ b * u) = p ^ (b + 1) * u := by ring
  rw [heq, T_prime_pow_mul hp hpu, T_prime_pow_mul hp hpu]
  nlinarith

private lemma F_prime_mul_le {p d : ℕ} (hp : p.Prime) (hd : 0 < d) :
    (∑ e ∈ (p * d).divisors, (e.primeFactors.card + 1)) ≤
      2 * (∑ e ∈ d.divisors, (e.primeFactors.card + 1)) + d.divisors.card := by
  obtain ⟨b, u, rfl, hpu, hu⟩ := split_prime_part hp hd
  have heq : p * (p ^ b * u) = p ^ (b + 1) * u := by ring
  rw [heq, F_prime_pow_mul hp hpu hu, F_prime_pow_mul hp hpu hu, T_prime_pow_mul hp hpu]
  have h0 : 0 ≤ ∑ e ∈ u.divisors, (e.primeFactors.card + 1) := Nat.zero_le _
  have h1 : 0 ≤ u.divisors.card := Nat.zero_le _
  have h2 : 0 ≤ b * ∑ e ∈ u.divisors, (e.primeFactors.card + 1) := Nat.zero_le _
  have h3 : 0 ≤ b * u.divisors.card := Nat.zero_le _
  linarith

private lemma F_nine_mul_le {c : ℕ} (hc : 0 < c) :
    (∑ e ∈ (9 * c).divisors, (e.primeFactors.card + 1)) ≤
      3 * (∑ e ∈ c.divisors, (e.primeFactors.card + 1)) + 2 * c.divisors.card := by
  have hp3 : Nat.Prime 3 := by decide
  obtain ⟨b, u, rfl, hpu, hu⟩ := split_prime_part hp3 hc
  have heq : 9 * (3 ^ b * u) = 3 ^ (b + 2) * u := by ring
  rw [heq, F_prime_pow_mul hp3 hpu hu, F_prime_pow_mul hp3 hpu hu, T_prime_pow_mul hp3 hpu]
  have h2 : 0 ≤ b * ∑ e ∈ u.divisors, (e.primeFactors.card + 1) := Nat.zero_le _
  have h3 : 0 ≤ b * u.divisors.card := Nat.zero_le _
  linarith

private lemma F_fifteen_mul_le {c : ℕ} (hc : 0 < c) :
    (∑ e ∈ (15 * c).divisors, (e.primeFactors.card + 1)) ≤
      4 * (∑ e ∈ c.divisors, (e.primeFactors.card + 1)) + 4 * c.divisors.card := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have h15 : 15 * c = 5 * (3 * c) := by ring
  rw [h15]
  have h1 := F_prime_mul_le hp5 (show 0 < 3 * c by omega)
  have h2 := F_prime_mul_le hp3 hc
  have h3 := T_prime_mul_le hp3 hc
  omega

private lemma F_odd_mul_le {q d : ℕ} (hq : Odd q) (hd : 0 < d) :
    (∑ e ∈ (q * d).divisors, (e.primeFactors.card + 1)) ≤
      q * (∑ e ∈ d.divisors, (e.primeFactors.card + 1)) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1; simp
    · obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
      obtain ⟨q', rfl⟩ := hpq
      have hq'_pos : 0 < q' := Nat.pos_of_mul_pos_left hq0
      have hq'_lt : q' < p * q' := lt_mul_of_one_lt_left hq'_pos hp.one_lt
      have hp_odd : Odd p := (Nat.odd_mul.mp hq).1
      have hq'_odd : Odd q' := (Nat.odd_mul.mp hq).2
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        have hne2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hp_odd) (by decide)
        omega
      rw [mul_assoc]
      have hstep := F_prime_mul_le hp (Nat.mul_pos hq'_pos hd)
      have hTF : (q' * d).divisors.card ≤ ∑ e ∈ (q' * d).divisors, (e.primeFactors.card + 1) := by
        calc (q' * d).divisors.card = ∑ _e ∈ (q' * d).divisors, 1 := by simp
          _ ≤ ∑ e ∈ (q' * d).divisors, (e.primeFactors.card + 1) :=
              Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
      have hrec := ih q' hq'_lt hq'_odd hq'_pos
      calc ∑ e ∈ (p * (q' * d)).divisors, (e.primeFactors.card + 1)
          ≤ 3 * (∑ e ∈ (q' * d).divisors, (e.primeFactors.card + 1)) := by omega
        _ ≤ p * (∑ e ∈ (q' * d).divisors, (e.primeFactors.card + 1)) := Nat.mul_le_mul_right _ hp3
        _ ≤ p * (q' * (∑ e ∈ d.divisors, (e.primeFactors.card + 1))) := Nat.mul_le_mul_left p hrec
        _ = (p * q') * (∑ e ∈ d.divisors, (e.primeFactors.card + 1)) := by ring

private lemma F_mul_le_mul {q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    (∑ e ∈ (q * d).divisors, (e.primeFactors.card + 1)) ≤
      (∑ r ∈ q.divisors, (r.primeFactors.card + 1)) *
        (∑ s ∈ d.divisors, (s.primeFactors.card + 1)) := by
  have hsub : (q * d).divisors ⊆ (q.divisors ×ˢ d.divisors).image (fun x => x.1 * x.2) := by
    intro e he
    rw [Nat.mem_divisors] at he
    obtain ⟨r, s, hr, hs, rfl⟩ := Nat.dvd_mul.mp he.1
    refine Finset.mem_image.mpr ⟨(r, s), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Nat.mem_divisors.mpr ⟨hr, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hs, by omega⟩
  have h1 : ∑ e ∈ (q * d).divisors, (e.primeFactors.card + 1) ≤
      ∑ e ∈ (q.divisors ×ˢ d.divisors).image (fun x => x.1 * x.2), (e.primeFactors.card + 1) :=
    Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ e ∈ (q.divisors ×ˢ d.divisors).image (fun x => x.1 * x.2), (e.primeFactors.card + 1) ≤
      ∑ x ∈ q.divisors ×ˢ d.divisors, ((x.1 * x.2).primeFactors.card + 1) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have h3 : ∑ x ∈ q.divisors ×ˢ d.divisors, ((x.1 * x.2).primeFactors.card + 1) ≤
      ∑ x ∈ q.divisors ×ˢ d.divisors, (x.1.primeFactors.card + 1) * (x.2.primeFactors.card + 1) := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hr, hs⟩ := Finset.mem_product.mp hx
    have hr0 : x.1 ≠ 0 := (Nat.pos_of_mem_divisors hr).ne'
    have hs0 : x.2 ≠ 0 := (Nat.pos_of_mem_divisors hs).ne'
    have hpf : (x.1 * x.2).primeFactors.card ≤ x.1.primeFactors.card + x.2.primeFactors.card := by
      rw [Nat.primeFactors_mul hr0 hs0]
      exact Finset.card_union_le _ _
    nlinarith
  calc ∑ e ∈ (q * d).divisors, (e.primeFactors.card + 1)
      ≤ ∑ x ∈ q.divisors ×ˢ d.divisors, (x.1.primeFactors.card + 1) * (x.2.primeFactors.card + 1) :=
        (h1.trans h2).trans h3
    _ = (∑ r ∈ q.divisors, (r.primeFactors.card + 1)) *
          (∑ s ∈ d.divisors, (s.primeFactors.card + 1)) := by
        rw [Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum]

private lemma three_mul_T_le_two_mul_F {c : ℕ} (hc : 1 < c) :
    3 * c.divisors.card ≤ 2 * (∑ e ∈ c.divisors, (e.primeFactors.card + 1)) := by
  obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hc)
  obtain ⟨b, u, rfl, hpu, hu⟩ := split_prime_part hp (Nat.zero_lt_of_lt hc)
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have : b = 0 := by omega
    subst this
    simp at hpc
    exact hpu hpc
  rw [T_prime_pow_mul hp hpu, F_prime_pow_mul hp hpu hu]
  have hTF : u.divisors.card ≤ ∑ e ∈ u.divisors, (e.primeFactors.card + 1) := by
    calc u.divisors.card = ∑ _e ∈ u.divisors, 1 := by simp
      _ ≤ ∑ e ∈ u.divisors, (e.primeFactors.card + 1) :=
          Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
  have h1 : 3 * ((b + 1) * u.divisors.card) ≤ 3 * ((b + 1) * u.divisors.card) := le_rfl
  have h2 : (b + 1) * u.divisors.card ≤ (b + 1) * ∑ e ∈ u.divisors, (e.primeFactors.card + 1) :=
    Nat.mul_le_mul_left _ hTF
  have h3 : u.divisors.card ≤ b * u.divisors.card := Nat.le_mul_of_pos_left _ hb1
  linarith

private lemma B_three_mul_ge_T {c : ℕ} (hc : 0 < c) :
    c.divisors.card ≤ ∑ e ∈ (3 * c).divisors, e.primeFactors.card := by
  have hsub : c.divisors.image (fun d => 3 * d) ⊆ (3 * c).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.mul_dvd_mul_left 3 hd.1, by omega⟩
  have hcard : (c.divisors.image (fun d => 3 * d)).card = c.divisors.card :=
    Finset.card_image_of_injective _ (fun a b h => by omega)
  calc c.divisors.card
      = ∑ _x ∈ c.divisors.image (fun d => 3 * d), 1 := by rw [Finset.sum_const, hcard, smul_eq_mul, mul_one]
    _ ≤ ∑ x ∈ c.divisors.image (fun d => 3 * d), x.primeFactors.card := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        exact omega_pos_of_one_lt (by omega)
    _ ≤ ∑ e ∈ (3 * c).divisors, e.primeFactors.card := Finset.sum_le_sum_of_subset hsub

private lemma two_mul_F_le_of_odd_not_mem {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (h3 : q ≠ 3) (h5 : q ≠ 5) (h9 : q ≠ 9) (h15 : q ≠ 15) :
    2 * (∑ e ∈ q.divisors, (e.primeFactors.card + 1)) ≤ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hp : q.Prime
    · have hq7 : 7 ≤ q := by
        rcases hq with ⟨t, rfl⟩
        omega
      have hF : ∑ e ∈ q.divisors, (e.primeFactors.card + 1) = 3 := by
        have h1 := F_prime_pow_mul hp (show ¬ q ∣ 1 by exact hp.not_dvd_one) (by omega) (b := 1)
        simp at h1
        exact h1
      omega
    · obtain ⟨p, hpp, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
      obtain ⟨r, rfl⟩ := hpq
      have hp_odd : Odd p := (Nat.odd_mul.mp hq).1
      have hr_odd : Odd r := (Nat.odd_mul.mp hq).2
      have hp3 : 3 ≤ p := by
        rcases hp_odd with ⟨t, rfl⟩
        have := hpp.two_le
        omega
      have hr3 : 3 ≤ r := by
        have hr1 : r ≠ 1 := by
          rintro rfl
          simp at hp
          exact hp hpp
        rcases hr_odd with ⟨t, rfl⟩
        omega
      have hF3 : ∑ e ∈ (3 : ℕ).divisors, (e.primeFactors.card + 1) = 3 := by
        have h1 := F_prime_pow_mul (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 1) (by omega) (b := 1)
        simp at h1; exact h1
      have hF5 : ∑ e ∈ (5 : ℕ).divisors, (e.primeFactors.card + 1) = 3 := by
        have h1 := F_prime_pow_mul (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 1) (by omega) (b := 1)
        simp at h1; exact h1
      by_cases hbase : r = 3 ∨ r = 5 ∨ r = 9 ∨ r = 15
      · by_cases hpbase : p = 3 ∨ p = 5
        · rcases hbase with rfl | rfl | rfl | rfl <;> rcases hpbase with rfl | rfl
          · exact absurd rfl h9
          · exact absurd rfl h15
          · exact absurd rfl h15
          · have h25 := F_prime_pow_mul (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 1) (by omega) (b := 2)
            change 2 * (∑ e ∈ (5 ^ 2 * 1).divisors, (e.primeFactors.card + 1)) ≤ 5 * 5
            rw [h25]; simp
          · have h27 := F_prime_pow_mul (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 1) (by omega) (b := 3)
            change 2 * (∑ e ∈ (3 ^ 3 * 1).divisors, (e.primeFactors.card + 1)) ≤ 3 * 9
            rw [h27]; simp
          · have h45 := F_prime_pow_mul (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 5) (by omega) (b := 2)
            have hT5 : (5 : ℕ).divisors.card = 2 := by decide
            change 2 * (∑ e ∈ (3 ^ 2 * 5).divisors, (e.primeFactors.card + 1)) ≤ 5 * 9
            rw [h45, hF5, hT5]; omega
          · have h45 := F_prime_pow_mul (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 5) (by omega) (b := 2)
            have hT5 : (5 : ℕ).divisors.card = 2 := by decide
            change 2 * (∑ e ∈ (3 ^ 2 * 5).divisors, (e.primeFactors.card + 1)) ≤ 3 * 15
            rw [h45, hF5, hT5]; omega
          · have h75 := F_prime_pow_mul (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 3) (by omega) (b := 2)
            have hT3 : (3 : ℕ).divisors.card = 2 := by decide
            change 2 * (∑ e ∈ (5 ^ 2 * 3).divisors, (e.primeFactors.card + 1)) ≤ 5 * 15
            rw [h75, hF3, hT3]; omega
        · have hp7 : 7 ≤ p := by
            rcases hp_odd with ⟨t, rfl⟩
            omega
          have hFp : ∑ e ∈ p.divisors, (e.primeFactors.card + 1) = 3 := by
            have h1 := F_prime_pow_mul hpp (show ¬ p ∣ 1 by exact hpp.not_dvd_one) (by omega) (b := 1)
            simp at h1
            exact h1
          have hmul := F_odd_mul_le hr_odd hpp.pos
          rw [mul_comm] at hmul
          rw [hFp] at hmul
          nlinarith
      · push Not at hbase
        have hr_lt : r < p * r := lt_mul_of_one_lt_left (by omega) hpp.one_lt
        have hrec := ih r hr_lt hr_odd hr3 hbase.1 hbase.2.1 hbase.2.2.1 hbase.2.2.2
        have hstep := F_odd_mul_le hp_odd (show 0 < r by omega)
        nlinarith

/-! ### Part 2: Cyclic subgroups, edge count formula, and cyclic-group evaluation -/

private lemma card_subgroupOf_eq_of_le {G : Type} [Group G] {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) :
    Nat.card (H₁.subgroupOf H₂) = Nat.card H₁ := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, h y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private lemma zpowers_pow_eq_zpowers_gcd {G : Type} [Group G] (g : G) (k : ℕ) :
    Subgroup.zpowers (g ^ k) = Subgroup.zpowers (g ^ Nat.gcd (orderOf g) k) := by
  apply le_antisymm
  · rw [Subgroup.zpowers_le]
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right (orderOf g) k
    refine ⟨m, ?_⟩
    dsimp only
    rw [zpow_natCast, ← pow_mul, ← hm]
  · rw [Subgroup.zpowers_le]
    have hbez := Nat.gcd_eq_gcd_ab (orderOf g) k
    refine ⟨Nat.gcdB (orderOf g) k, ?_⟩
    dsimp only
    have h1 : g ^ (Nat.gcd (orderOf g) k : ℤ) =
        g ^ ((orderOf g : ℤ) * Nat.gcdA (orderOf g) k + (k : ℤ) * Nat.gcdB (orderOf g) k) := by
      rw [hbez]
    rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast,
      pow_orderOf_eq_one, one_zpow, one_mul] at h1
    exact h1.symm

private lemma eq_zpowers_pow_div_card {G : Type} [Group G] [Finite G]
    (g : G) {H : Subgroup G} (hH : H ≤ Subgroup.zpowers g) :
    H = Subgroup.zpowers (g ^ (orderOf g / Nat.card H)) := by
  have hg_pos : 0 < orderOf g := orderOf_pos g
  obtain ⟨k, rfl⟩ := (Subgroup.le_zpowers_iff g H).mp hH
  set d := Nat.gcd (orderOf g) k
  have hd_dvd : d ∣ orderOf g := Nat.gcd_dvd_left (orderOf g) k
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hg_pos
  have heq : Subgroup.zpowers (g ^ k) = Subgroup.zpowers (g ^ d) :=
    zpowers_pow_eq_zpowers_gcd g k
  rw [heq, Nat.card_zpowers, orderOf_pow_of_dvd hd_pos.ne' hd_dvd,
    Nat.div_div_self hd_dvd hg_pos.ne']

private lemma subgroup_card_eq_imp_eq_of_isCyclic {G : Type} [Group G] [Finite G]
    {L H₁ H₂ : Subgroup G} (hL : IsCyclic L) (h1 : H₁ ≤ L) (h2 : H₂ ≤ L)
    (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  obtain ⟨g, rfl⟩ := L.isCyclic_iff_exists_zpowers_eq_top.mp hL
  rw [eq_zpowers_pow_div_card g h1, eq_zpowers_pow_div_card g h2, hcard]

private lemma subgroup_le_iff_card_dvd_of_isCyclic {G : Type} [Group G] [Finite G]
    {L H₁ H₂ : Subgroup G} (hL : IsCyclic L) (h1 : H₁ ≤ L) (h2 : H₂ ≤ L) :
    H₁ ≤ H₂ ↔ Nat.card H₁ ∣ Nat.card H₂ := by
  constructor
  · intro h12
    simpa [card_subgroupOf_eq_of_le h12] using Subgroup.card_subgroup_dvd_card (H₁.subgroupOf H₂)
  · intro hdvd
    obtain ⟨g, rfl⟩ := L.isCyclic_iff_exists_zpowers_eq_top.mp hL
    have h1_dvd : Nat.card H₁ ∣ orderOf g := by
      have := Subgroup.card_subgroup_dvd_card (H₁.subgroupOf (Subgroup.zpowers g))
      simpa [card_subgroupOf_eq_of_le h1, Nat.card_zpowers] using this
    have h2_dvd : Nat.card H₂ ∣ orderOf g := by
      have := Subgroup.card_subgroup_dvd_card (H₂.subgroupOf (Subgroup.zpowers g))
      simpa [card_subgroupOf_eq_of_le h2, Nat.card_zpowers] using this
    have h1_pos : 0 < Nat.card H₁ := Nat.card_pos
    rw [eq_zpowers_pow_div_card g h1, eq_zpowers_pow_div_card g h2, Subgroup.zpowers_le]
    have hdiv : orderOf g / Nat.card H₂ ∣ orderOf g / Nat.card H₁ := by
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      have hmul : (orderOf g / Nat.card H₁) * Nat.card H₁ =
          ((orderOf g / Nat.card H₂) * t) * Nat.card H₁ := by
        calc (orderOf g / Nat.card H₁) * Nat.card H₁ = orderOf g := Nat.div_mul_cancel h1_dvd
          _ = (orderOf g / Nat.card H₂) * Nat.card H₂ := (Nat.div_mul_cancel h2_dvd).symm
          _ = (orderOf g / Nat.card H₂) * (Nat.card H₁ * t) := by rw [ht]
          _ = ((orderOf g / Nat.card H₂) * t) * Nat.card H₁ := by ring
      exact Nat.eq_of_mul_eq_mul_right h1_pos hmul
    obtain ⟨m, hm⟩ := hdiv
    refine ⟨m, ?_⟩
    dsimp only
    rw [zpow_natCast, ← pow_mul, ← hm]

private lemma exists_subgroup_card_of_isCyclic {G : Type} [Group G] [Finite G]
    {L : Subgroup G} (hL : IsCyclic L) {d : ℕ} (hd : d ∣ Nat.card L) :
    ∃ H : Subgroup G, H ≤ L ∧ Nat.card H = d := by
  obtain ⟨g, rfl⟩ := L.isCyclic_iff_exists_zpowers_eq_top.mp hL
  rw [Nat.card_zpowers] at hd
  have hg_pos : 0 < orderOf g := orderOf_pos g
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hg_pos
  have hdiv_dvd : orderOf g / d ∣ orderOf g := Nat.div_dvd_of_dvd hd
  have hdiv_pos : 0 < orderOf g / d := Nat.div_pos (Nat.le_of_dvd hg_pos hd) hd_pos
  refine ⟨Subgroup.zpowers (g ^ (orderOf g / d)), ?_, ?_⟩
  · rw [Subgroup.zpowers_le]
    exact ⟨(orderOf g / d : ℕ), zpow_natCast g (orderOf g / d)⟩
  · rw [Nat.card_zpowers, orderOf_pow_of_dvd hdiv_pos.ne' hdiv_dvd,
      Nat.div_div_self hd hg_pos.ne']

private lemma card_covered_by_cyclic {G : Type} [Group G] [Finite G]
    {L : Subgroup G} (hL : IsCyclic L) :
    Set.ncard {H : Subgroup G | IsCyclic H ∧ H < L ∧
      ¬ ∃ K : Subgroup G, IsCyclic K ∧ H < K ∧ K < L} = (Nat.card L).primeFactors.card := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨g, rfl⟩ := L.isCyclic_iff_exists_zpowers_eq_top.mp hL
  have hg_pos : 0 < orderOf g := orderOf_pos g
  rw [Nat.card_zpowers]
  let S : Finset (Subgroup G) := Finset.univ.filter fun H =>
    IsCyclic ↥H ∧ H < Subgroup.zpowers g ∧
      ¬ ∃ K : Subgroup G, IsCyclic ↥K ∧ H < K ∧ K < Subgroup.zpowers g
  have hncard : Set.ncard {H : Subgroup G | IsCyclic H ∧ H < Subgroup.zpowers g ∧
      ¬ ∃ K : Subgroup G, IsCyclic K ∧ H < K ∧ K < Subgroup.zpowers g} = S.card := by
    rw [← Set.ncard_coe_finset S]
    congr 1
    ext H
    simp [S]
  rw [hncard]
  symm
  refine Finset.card_nbij (fun p => Subgroup.zpowers (g ^ p)) ?_ ?_ ?_
  · intro p hp
    have ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp_pos : 0 < p := hp_prime.pos
    have hle : Subgroup.zpowers (g ^ p) ≤ Subgroup.zpowers g :=
      Subgroup.zpowers_le.mpr ⟨(p : ℕ), by simp⟩
    have hcard : Nat.card (Subgroup.zpowers (g ^ p)) = orderOf g / p := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hp_pos.ne' hp_dvd]
    have hlt_card : orderOf g / p < orderOf g := Nat.div_lt_self hg_pos hp_prime.one_lt
    have hlt : Subgroup.zpowers (g ^ p) < Subgroup.zpowers g := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have := congrArg (fun H : Subgroup G => Nat.card ↥H) heq
      rw [hcard, Nat.card_zpowers] at this
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.isCyclic_zpowers _, hlt, ?_⟩
    rintro ⟨K, _, hHK, hKL⟩
    have hK_le : K ≤ Subgroup.zpowers g := hKL.le
    have h1 : Nat.card (Subgroup.zpowers (g ^ p)) ∣ Nat.card K :=
      (subgroup_le_iff_card_dvd_of_isCyclic (Subgroup.isCyclic_zpowers g) hle hK_le).mp hHK.le
    have h2 : Nat.card K ∣ orderOf g := by
      have h2' := (subgroup_le_iff_card_dvd_of_isCyclic (Subgroup.isCyclic_zpowers g) hK_le le_rfl).mp hK_le
      rwa [Nat.card_zpowers] at h2'
    rw [hcard] at h1
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    have hab : a * b = p := by
      have hdiv_pos : 0 < orderOf g / p := Nat.div_pos (Nat.le_of_dvd hg_pos hp_dvd) hp_pos
      have hm : (orderOf g / p) * (a * b) = (orderOf g / p) * p := by
        calc (orderOf g / p) * (a * b) = ((orderOf g / p) * a) * b := by ring
          _ = Nat.card K * b := by rw [← ha]
          _ = orderOf g := hb.symm
          _ = (orderOf g / p) * p := (Nat.div_mul_cancel hp_dvd).symm
      exact Nat.eq_of_mul_eq_mul_left hdiv_pos hm
    rcases (Nat.dvd_prime hp_prime).mp ⟨b, hab.symm⟩ with rfl | rfl
    · have hc : Nat.card K = Nat.card (Subgroup.zpowers (g ^ p)) := by rw [ha, hcard, mul_one]
      exact hHK.ne (subgroup_card_eq_imp_eq_of_isCyclic (Subgroup.isCyclic_zpowers g) hle hK_le hc.symm)
    · have hc : Nat.card K = Nat.card (Subgroup.zpowers g) := by
        rw [ha, Nat.div_mul_cancel hp_dvd, Nat.card_zpowers]
      exact hKL.ne (subgroup_card_eq_imp_eq_of_isCyclic (Subgroup.isCyclic_zpowers g) hK_le le_rfl hc)
  · intro p hp q hq hpq
    dsimp only at hpq
    have ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_coe.mp hp)
    have ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_coe.mp hq)
    have hc := congrArg (fun H : Subgroup G => Nat.card ↥H) hpq
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow_of_dvd hp_prime.pos.ne' hp_dvd,
      orderOf_pow_of_dvd hq_prime.pos.ne' hq_dvd] at hc
    have hmul : (orderOf g / p) * p = (orderOf g / p) * q := by
      rw [Nat.div_mul_cancel hp_dvd, hc, Nat.div_mul_cancel hq_dvd]
    have hdiv_pos : 0 < orderOf g / p := Nat.div_pos (Nat.le_of_dvd hg_pos hp_dvd) hp_prime.pos
    exact Nat.eq_of_mul_eq_mul_left hdiv_pos hmul
  · intro H hH
    obtain ⟨_, _, hHL, hmax⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH)
    have hH_le : H ≤ Subgroup.zpowers g := hHL.le
    have hH_dvd : Nat.card H ∣ orderOf g := by
      have hH_dvd' := (subgroup_le_iff_card_dvd_of_isCyclic (Subgroup.isCyclic_zpowers g) hH_le le_rfl).mp hH_le
      rwa [Nat.card_zpowers] at hH_dvd'
    have hH_pos : 0 < Nat.card H := Nat.card_pos
    have hH_lt : Nat.card H < orderOf g := by
      refine lt_of_le_of_ne (Nat.le_of_dvd hg_pos hH_dvd) ?_
      intro heq
      exact hHL.ne (subgroup_card_eq_imp_eq_of_isCyclic (Subgroup.isCyclic_zpowers g) hH_le le_rfl
        (by rw [Nat.card_zpowers]; exact heq))
    have hq_gt : 1 < orderOf g / Nat.card H := by
      have := Nat.div_mul_cancel hH_dvd
      nlinarith
    obtain ⟨p, hp_prime, hp_q⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hq_gt)
    have hp_dvd : p ∣ orderOf g := hp_q.trans (Nat.div_dvd_of_dvd hH_dvd)
    refine ⟨p, Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hg_pos.ne'⟩), ?_⟩
    dsimp only
    have hKp_le : Subgroup.zpowers (g ^ p) ≤ Subgroup.zpowers g :=
      Subgroup.zpowers_le.mpr ⟨(p : ℕ), by simp⟩
    have hKp_card : Nat.card (Subgroup.zpowers (g ^ p)) = orderOf g / p := by
      rw [Nat.card_zpowers, orderOf_pow_of_dvd hp_prime.pos.ne' hp_dvd]
    have hKp_lt : Subgroup.zpowers (g ^ p) < Subgroup.zpowers g := by
      refine lt_of_le_of_ne hKp_le ?_
      intro heq
      have hc := congrArg (fun H : Subgroup G => Nat.card ↥H) heq
      rw [hKp_card, Nat.card_zpowers] at hc
      have := Nat.div_lt_self hg_pos hp_prime.one_lt
      omega
    have hH_le_Kp : H ≤ Subgroup.zpowers (g ^ p) := by
      rw [subgroup_le_iff_card_dvd_of_isCyclic (Subgroup.isCyclic_zpowers g) hH_le hKp_le, hKp_card]
      obtain ⟨r, hr⟩ := hp_q
      refine ⟨r, ?_⟩
      have hmul : (orderOf g / p) * p = (Nat.card H * r) * p := by
        calc (orderOf g / p) * p = orderOf g := Nat.div_mul_cancel hp_dvd
          _ = (orderOf g / Nat.card H) * Nat.card H := (Nat.div_mul_cancel hH_dvd).symm
          _ = (p * r) * Nat.card H := by rw [hr]
          _ = (Nat.card H * r) * p := by ring
      exact Nat.eq_of_mul_eq_mul_right hp_prime.pos hmul
    by_contra hne
    exact hmax ⟨Subgroup.zpowers (g ^ p), Subgroup.isCyclic_zpowers _,
      lt_of_le_of_ne hH_le_Kp (Ne.symm hne), hKp_lt⟩

private lemma edgeCount_eq_sum_cyclic {G : Type} [Group G] [Fintype G] :
    open scoped Classical in
    edgeCount G = ∑ L ∈ (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L),
      (Nat.card ↥L).primeFactors.card := by
  classical
  let E : Finset (Subgroup G × Subgroup G) := Finset.univ.filter fun p =>
    IsCyclic ↥p.1 ∧ IsCyclic ↥p.2 ∧ p.1 < p.2 ∧
      ¬ ∃ K : Subgroup G, IsCyclic ↥K ∧ p.1 < K ∧ K < p.2
  have hE : edgeCount G = E.card := by
    unfold edgeCount
    rw [← Set.ncard_coe_finset E]
    congr 1
    ext p
    simp [E]
  rw [hE]
  have hmaps : ∀ p ∈ E, p.2 ∈ (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hLcyc : IsCyclic ↥L := (Finset.mem_filter.mp hL).2
  rw [← card_covered_by_cyclic hLcyc]
  let S : Finset (Subgroup G) := Finset.univ.filter fun H =>
    IsCyclic ↥H ∧ H < L ∧ ¬ ∃ K : Subgroup G, IsCyclic ↥K ∧ H < K ∧ K < L
  have hS : Set.ncard {H : Subgroup G | IsCyclic H ∧ H < L ∧
      ¬ ∃ K : Subgroup G, IsCyclic K ∧ H < K ∧ K < L} = S.card := by
    rw [← Set.ncard_coe_finset S]
    congr 1
    ext H
    simp [S]
  rw [hS]
  refine Finset.card_nbij (fun p => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpE, rfl⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, h1, _, hlt, hmax⟩ := Finset.mem_filter.mp hpE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hlt, hmax⟩
  · intro p hp q hq hpq
    dsimp only at hpq
    have hp2 : p.2 = L := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    have hq2 : q.2 = L := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
    exact Prod.ext hpq (hp2.trans hq2.symm)
  · intro H hH
    obtain ⟨_, h1, hlt, hmax⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH)
    exact ⟨(H, L), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hLcyc, hlt, hmax⟩, rfl⟩), rfl⟩

private lemma card_generators_cyclic {G : Type} [Group G] [Fintype G]
    {L : Subgroup G} (hL : IsCyclic L) :
    open scoped Classical in
    ((Finset.univ : Finset G).filter (fun g => Subgroup.zpowers g = L)).card =
      Nat.totient (Nat.card L) := by
  classical
  have : IsCyclic L := hL
  have htot := IsCyclic.card_orderOf_eq_totient (α := L) (d := Fintype.card L) dvd_rfl
  rw [Nat.card_eq_fintype_card, ← htot]
  symm
  refine Finset.card_nbij (fun x : L => (x : G)) ?_ ?_ ?_
  · intro x hx
    have hord : orderOf x = Fintype.card L := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle : Subgroup.zpowers (x : G) ≤ L := Subgroup.zpowers_le.mpr x.2
    have hcard : Nat.card (Subgroup.zpowers (x : G)) = Nat.card L := by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hord, Nat.card_eq_fintype_card]
    exact subgroup_card_eq_imp_eq_of_isCyclic hL hle le_rfl hcard
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro g hg
    have heq : Subgroup.zpowers g = L := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
    have hgL : g ∈ L := by rw [← heq]; exact Subgroup.mem_zpowers g
    refine ⟨⟨g, hgL⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
    rw [← Subgroup.orderOf_coe, ← Nat.card_zpowers, heq, Nat.card_eq_fintype_card]

private lemma sum_cyclic_eq_sum_elements {G : Type} [Group G] [Fintype G] (ψ : ℕ → ℚ) :
    open scoped Classical in
    ∑ L ∈ (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L), ψ (Nat.card ↥L) =
      ∑ g : G, ψ (orderOf g) / (Nat.totient (orderOf g) : ℚ) := by
  classical
  have hmaps : ∀ g ∈ (Finset.univ : Finset G),
      Subgroup.zpowers g ∈ (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L) := by
    intro g _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.isCyclic_zpowers g⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hLcyc : IsCyclic ↥L := (Finset.mem_filter.mp hL).2
  have hcongr : ∀ g ∈ (Finset.univ : Finset G).filter (fun g => Subgroup.zpowers g = L),
      ψ (orderOf g) / (Nat.totient (orderOf g) : ℚ) = ψ (Nat.card ↥L) / (Nat.totient (Nat.card ↥L) : ℚ) := by
    intro g hg
    have heq : Subgroup.zpowers g = L := (Finset.mem_filter.mp hg).2
    have hord : orderOf g = Nat.card ↥L := by rw [← Nat.card_zpowers, heq]
    rw [hord]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_generators_cyclic hLcyc, nsmul_eq_mul]
  have hpos : (Nat.totient (Nat.card ↥L) : ℚ) ≠ 0 := by
    exact_mod_cast (totient_pos_of_pos Nat.card_pos).ne'
  field_simp

private lemma edgeCount_eq_sum_elements {G : Type} [Group G] [Fintype G] :
    (edgeCount G : ℚ) =
      ∑ g : G, ((orderOf g).primeFactors.card : ℚ) / (Nat.totient (orderOf g) : ℚ) := by
  classical
  rw [edgeCount_eq_sum_cyclic, Nat.cast_sum]
  exact sum_cyclic_eq_sum_elements (fun d => (d.primeFactors.card : ℚ))

private lemma sum_zmod_orderOf {n : ℕ} [NeZero n] (ψ : ℕ → ℚ) :
    ∑ y : Multiplicative (ZMod n), ψ (orderOf y) =
      ∑ d ∈ n.divisors, (Nat.totient d : ℚ) * ψ d := by
  classical
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hmaps : ∀ y ∈ (Finset.univ : Finset (Multiplicative (ZMod n))), orderOf y ∈ n.divisors := by
    intro y _
    rw [Nat.mem_divisors]
    exact ⟨by simpa [hcard] using orderOf_dvd_card (x := y), NeZero.ne n⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ Fintype.card (Multiplicative (ZMod n)) := by
    rw [hcard]
    exact Nat.dvd_of_mem_divisors hd
  have hcongr : ∀ y ∈ (Finset.univ : Finset (Multiplicative (ZMod n))).filter (fun y => orderOf y = d),
      ψ (orderOf y) = ψ d := fun y hy => by rw [(Finset.mem_filter.mp hy).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, IsCyclic.card_orderOf_eq_totient hdvd,
    nsmul_eq_mul]

private lemma edgeCount_zmod_eq_sum {n : ℕ} (hn : 0 < n) :
    edgeCount (Multiplicative (ZMod n)) = ∑ d ∈ n.divisors, d.primeFactors.card := by
  have : NeZero n := ⟨hn.ne'⟩
  have hq : (edgeCount (Multiplicative (ZMod n)) : ℚ) =
      ((∑ d ∈ n.divisors, d.primeFactors.card : ℕ) : ℚ) := by
    rw [edgeCount_eq_sum_elements,
      sum_zmod_orderOf (n := n) (fun d => (d.primeFactors.card : ℚ) / (Nat.totient d : ℚ)),
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hφ : (Nat.totient d : ℚ) ≠ 0 := by exact_mod_cast (totient_pos_of_pos hd0).ne'
    field_simp
  exact_mod_cast hq

private lemma edgeCount_zmod_two_pow_mul {a m : ℕ} (hm : Odd m) :
    edgeCount (Multiplicative (ZMod (2 ^ a * m))) =
      (∑ d ∈ m.divisors, d.primeFactors.card) +
        a * (∑ d ∈ m.divisors, (d.primeFactors.card + 1)) := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have h2m : ¬ 2 ∣ m := fun h => by
    have : Even m := even_iff_two_dvd.mpr h
    exact (Nat.not_even_iff_odd.mpr hm) this
  have hpos : 0 < 2 ^ a * m := Nat.mul_pos (pow_pos (by decide) a) hm0
  rw [edgeCount_zmod_eq_sum hpos, B_prime_pow_mul Nat.prime_two h2m hm0]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  ring

/-! ### Part 3: Odd-part bounds from the order-divisibility bijection -/

private lemma equiv_apply_eq_one_iff {G : Type} [Group G] [Finite G]
    (f : G ≃ Multiplicative (ZMod (Nat.card G)))
    (hf : ∀ x : G, orderOf x ∣ orderOf (f x)) (x : G) :
    f x = 1 ↔ x = 1 := by
  constructor
  · intro hfx
    have hd := hf x
    rw [hfx, orderOf_one, Nat.dvd_one, orderOf_eq_one_iff] at hd
    exact hd
  · intro hx
    subst hx
    by_contra hne
    have h1 := hf (f.symm 1)
    rw [Equiv.apply_symm_apply, orderOf_one, Nat.dvd_one, orderOf_eq_one_iff] at h1
    have := congrArg f h1
    rw [Equiv.apply_symm_apply] at this
    exact hne this.symm

private lemma odd_part_sum_ge {H : Type} [Group H] [Fintype H]
    (f : H ≃ Multiplicative (ZMod (Nat.card H)))
    (hf : ∀ x : H, orderOf x ∣ orderOf (f x))
    {b c : ℕ} (hcard : Nat.card H = 2 ^ b * c) (hc : Odd c)
    (ψ : ℕ → ℚ)
    (hnonneg : ∀ d : ℕ, 0 ≤ ψ d)
    (hanti : ∀ {e d : ℕ}, e ∣ d → Odd d → (d = 1 → e = 1) → (1 < d → 1 < e) → ψ d ≤ ψ e) :
    ∑ d ∈ c.divisors, (Nat.totient d : ℚ) * ψ d ≤
      ∑ x ∈ (Finset.univ : Finset H).filter (fun x => Odd (orderOf x)), ψ (orderOf x) := by
  classical
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  let Y : Finset (Multiplicative (ZMod (Nat.card H))) :=
    Finset.univ.filter (fun y => Odd (orderOf y))
  have hY_sum : ∑ y ∈ Y, ψ (orderOf y) = ∑ d ∈ c.divisors, (Nat.totient d : ℚ) * ψ d := by
    have h1 : ∑ y ∈ Y, ψ (orderOf y) =
        ∑ y : Multiplicative (ZMod (Nat.card H)), if Odd (orderOf y) then ψ (orderOf y) else 0 := by
      rw [Finset.sum_filter]
    rw [h1, sum_zmod_orderOf (fun d => if Odd d then ψ d else 0)]
    have h2 : ∑ d ∈ (Nat.card H).divisors, (Nat.totient d : ℚ) * (if Odd d then ψ d else 0) =
        ∑ d ∈ (Nat.card H).divisors.filter Odd, (Nat.totient d : ℚ) * ψ d := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    rw [h2]
    congr 1
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, hcard, ne_eq, mul_eq_zero, pow_eq_zero_iff',
      OfNat.ofNat_ne_zero, false_and, hc0.ne', or_self, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hd, hd_odd⟩
      have hcop : Nat.Coprime d (2 ^ b) :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          (Nat.not_even_iff_odd.mpr hd_odd) (even_iff_two_dvd.mpr h)).symm).pow_right b
      exact hcop.dvd_of_dvd_mul_left hd
    · intro hd
      exact ⟨hd.trans (dvd_mul_left c (2 ^ b)), hc.of_dvd_nat hd⟩
  rw [← hY_sum]
  let X : Finset H := Y.map f.symm.toEmbedding
  have hsub : X ⊆ (Finset.univ : Finset H).filter (fun x => Odd (orderOf x)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hy_odd : Odd (orderOf y) := (Finset.mem_filter.mp hy).2
    have hdvd : orderOf (f.symm y) ∣ orderOf y := by
      simpa using hf (f.symm y)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_odd.of_dvd_nat hdvd⟩
  calc ∑ y ∈ Y, ψ (orderOf y)
      ≤ ∑ y ∈ Y, ψ (orderOf (f.symm y)) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy_odd : Odd (orderOf y) := (Finset.mem_filter.mp hy).2
        have hdvd : orderOf (f.symm y) ∣ orderOf y := by
          simpa using hf (f.symm y)
        refine hanti hdvd hy_odd ?_ ?_
        · intro hy1
          rw [hy1, Nat.dvd_one] at hdvd
          exact hdvd
        · intro hy1
          have hne : y ≠ 1 := by
            rintro rfl
            rw [orderOf_one] at hy1
            omega
          have hne' : f.symm y ≠ 1 := by
            intro heq
            have := (equiv_apply_eq_one_iff f hf (f.symm y)).mpr heq
            rw [Equiv.apply_symm_apply] at this
            exact hne this
          have hpos : 0 < orderOf (f.symm y) := orderOf_pos _
          have hne1 : orderOf (f.symm y) ≠ 1 := mt orderOf_eq_one_iff.mp hne'
          omega
    _ = ∑ x ∈ X, ψ (orderOf x) := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ x ∈ (Finset.univ : Finset H).filter (fun x => Odd (orderOf x)), ψ (orderOf x) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnonneg _)

private lemma odd_cyclic_edges_ge_B (h1 : H1) (h2 : H2)
    (H : Type) [Group H] [Fintype H] {b c : ℕ} (hcard : Nat.card H = 2 ^ b * c) (hc : Odd c) :
    open scoped Classical in
    ∑ d ∈ c.divisors, d.primeFactors.card ≤
      ∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L)),
        (Nat.card ↥L).primeFactors.card := by
  classical
  obtain ⟨f, hf⟩ := exists_order_dvd_equiv h1 h2 H
  have hq : ((∑ d ∈ c.divisors, d.primeFactors.card : ℕ) : ℚ) ≤
      ((∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L)),
        (Nat.card ↥L).primeFactors.card : ℕ) : ℚ) := by
    have hsum := sum_cyclic_eq_sum_elements (G := H)
      (fun d => if Odd d then (d.primeFactors.card : ℚ) else 0)
    have hlhs : ∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L),
        (if Odd (Nat.card ↥L) then ((Nat.card ↥L).primeFactors.card : ℚ) else 0) =
        ((∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L)),
          (Nat.card ↥L).primeFactors.card : ℕ) : ℚ) := by
      rw [Nat.cast_sum, ← Finset.sum_filter, Finset.filter_filter]
    have hrhs : ∑ g : H, (if Odd (orderOf g) then ((orderOf g).primeFactors.card : ℚ) else 0) /
          (Nat.totient (orderOf g) : ℚ) =
        ∑ g ∈ (Finset.univ : Finset H).filter (fun g => Odd (orderOf g)),
          ((orderOf g).primeFactors.card : ℚ) / (Nat.totient (orderOf g) : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> simp
    rw [← hlhs, hsum, hrhs]
    have hbound := odd_part_sum_ge f hf hcard hc
      (fun d => (d.primeFactors.card : ℚ) / (Nat.totient d : ℚ))
      (fun d => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun {e d} hed hd h1d hgt => by
        by_cases hd1 : d = 1
        · rw [hd1, h1d hd1]
        · have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
          exact w_anti_odd hed hd (hgt (by omega)))
    have hnat : ((∑ d ∈ c.divisors, d.primeFactors.card : ℕ) : ℚ) =
        ∑ d ∈ c.divisors, (Nat.totient d : ℚ) * ((d.primeFactors.card : ℚ) / (Nat.totient d : ℚ)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hφ : (Nat.totient d : ℚ) ≠ 0 := by
        exact_mod_cast (totient_pos_of_pos (Nat.pos_of_mem_divisors hd)).ne'
      field_simp
    rw [hnat]
    exact hbound
  exact_mod_cast hq

private lemma odd_cyclic_F_ge_F (h1 : H1) (h2 : H2)
    (H : Type) [Group H] [Fintype H] {b c : ℕ} (hcard : Nat.card H = 2 ^ b * c) (hc : Odd c) :
    open scoped Classical in
    ∑ d ∈ c.divisors, (d.primeFactors.card + 1) ≤
      ∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L)),
        ((Nat.card ↥L).primeFactors.card + 1) := by
  classical
  obtain ⟨f, hf⟩ := exists_order_dvd_equiv h1 h2 H
  have hq : ((∑ d ∈ c.divisors, (d.primeFactors.card + 1) : ℕ) : ℚ) ≤
      ((∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L)),
        ((Nat.card ↥L).primeFactors.card + 1) : ℕ) : ℚ) := by
    have hsum := sum_cyclic_eq_sum_elements (G := H)
      (fun d => if Odd d then ((d.primeFactors.card + 1 : ℕ) : ℚ) else 0)
    have hlhs : ∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L),
        (if Odd (Nat.card ↥L) then (((Nat.card ↥L).primeFactors.card + 1 : ℕ) : ℚ) else 0) =
        ((∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L)),
          ((Nat.card ↥L).primeFactors.card + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sum, ← Finset.sum_filter, Finset.filter_filter]
    have hrhs : ∑ g : H, (if Odd (orderOf g) then (((orderOf g).primeFactors.card + 1 : ℕ) : ℚ) else 0) /
          (Nat.totient (orderOf g) : ℚ) =
        ∑ g ∈ (Finset.univ : Finset H).filter (fun g => Odd (orderOf g)),
          (((orderOf g).primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient (orderOf g) : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> simp
    rw [← hlhs, hsum, hrhs]
    have hbound := odd_part_sum_ge f hf hcard hc
      (fun d => ((d.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient d : ℚ))
      (fun d => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fun {e d} hed hd _ _ => w1_anti_odd hed hd)
    have hnat : ((∑ d ∈ c.divisors, (d.primeFactors.card + 1) : ℕ) : ℚ) =
        ∑ d ∈ c.divisors, (Nat.totient d : ℚ) * (((d.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient d : ℚ)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hφ : (Nat.totient d : ℚ) ≠ 0 := by
        exact_mod_cast (totient_pos_of_pos (Nat.pos_of_mem_divisors hd)).ne'
      field_simp
    rw [hnat]
    exact hbound
  exact_mod_cast hq

private lemma odd_cyclic_count_ge_T (h1 : H1) (h2 : H2)
    (H : Type) [Group H] [Fintype H] {b c : ℕ} (hcard : Nat.card H = 2 ^ b * c) (hc : Odd c) :
    open scoped Classical in
    c.divisors.card ≤
      ((Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L))).card := by
  classical
  obtain ⟨f, hf⟩ := exists_order_dvd_equiv h1 h2 H
  have hq : (c.divisors.card : ℚ) ≤
      (((Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L))).card : ℚ) := by
    have hsum := sum_cyclic_eq_sum_elements (G := H)
      (fun d => if Odd d then (1 : ℚ) else 0)
    have hlhs : ∑ L ∈ (Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L),
        (if Odd (Nat.card ↥L) then (1 : ℚ) else 0) =
        (((Finset.univ : Finset (Subgroup H)).filter (fun L : Subgroup H => IsCyclic ↥L ∧ Odd (Nat.card ↥L))).card : ℚ) := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hrhs : ∑ g : H, (if Odd (orderOf g) then (1 : ℚ) else 0) / (Nat.totient (orderOf g) : ℚ) =
        ∑ g ∈ (Finset.univ : Finset H).filter (fun g => Odd (orderOf g)),
          (1 : ℚ) / (Nat.totient (orderOf g) : ℚ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> simp
    rw [← hlhs, hsum, hrhs]
    have hbound := odd_part_sum_ge f hf hcard hc
      (fun d => (1 : ℚ) / (Nat.totient d : ℚ))
      (fun d => div_nonneg (by norm_num) (Nat.cast_nonneg _))
      (fun {e d} hed hd _ _ => w0_anti hed (Nat.pos_of_ne_zero (by rintro rfl; simp at hd)))
    have hnat : (c.divisors.card : ℚ) =
        ∑ d ∈ c.divisors, (Nat.totient d : ℚ) * ((1 : ℚ) / (Nat.totient d : ℚ)) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hφ : (Nat.totient d : ℚ) ≠ 0 := by
        exact_mod_cast (totient_pos_of_pos (Nat.pos_of_mem_divisors hd)).ne'
      simp [hφ]
    rw [hnat]
    exact hbound
  exact_mod_cast hq

/-! ### Part 4: Case 1 (cyclic Sylow 2-subgroups) and Case 2 (noncyclic Sylow 2-subgroups, a ≥ 3) -/

private lemma card_two_part_split {n : ℕ} (hn : 0 < n) :
    ∃ a m : ℕ, n = 2 ^ a * m ∧ Odd m := by
  obtain ⟨a, m, h, h2m, hm0⟩ := split_prime_part Nat.prime_two hn
  refine ⟨a, m, h, ?_⟩
  exact Nat.not_even_iff_odd.mp (fun he => h2m (even_iff_two_dvd.mp he))

private lemma sylow_two_card {G : Type} [Group G] [Finite G]
    {a m : ℕ} (hcard : Nat.card G = 2 ^ a * m) (hm : Odd m) (S : Sylow 2 G) :
    Nat.card S = 2 ^ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [S.card_eq_multiplicity, hcard]
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have h2m : ¬ 2 ∣ m := fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
  rw [Nat.factorization_mul (pow_ne_zero a (by decide)) hm0.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd h2m, add_zero]

private lemma sup_cyclic_two_pow_odd {G : Type} [Group G] [Finite G]
    {Q H : Subgroup G} (hQcyc : IsCyclic Q) (hHcyc : IsCyclic H)
    {j : ℕ} (hQcard : Nat.card Q = 2 ^ j) (hHodd : Odd (Nat.card H))
    (hHcent : H ≤ Subgroup.centralizer (Q : Set G)) :
    IsCyclic (Q ⊔ H : Subgroup G) ∧ Nat.card (Q ⊔ H : Subgroup G) = 2 ^ j * Nat.card H := by
  obtain ⟨x, hx⟩ := Q.isCyclic_iff_exists_zpowers_eq_top.mp hQcyc
  obtain ⟨y, hy⟩ := H.isCyclic_iff_exists_zpowers_eq_top.mp hHcyc
  have hxQ : x ∈ Q := by rw [← hx]; exact Subgroup.mem_zpowers x
  have hyH : y ∈ H := by rw [← hy]; exact Subgroup.mem_zpowers y
  have hcomm : Commute x y := hHcent hyH x hxQ
  have hox : orderOf x = 2 ^ j := by rw [← Nat.card_zpowers, hx, hQcard]
  have hoy : orderOf y = Nat.card H := by rw [← Nat.card_zpowers, hy]
  have h2not : ¬ 2 ∣ Nat.card H := fun h => (Nat.not_even_iff_odd.mpr hHodd) (even_iff_two_dvd.mpr h)
  have hcop : Nat.Coprime (orderOf x) (orderOf y) := by
    rw [hox, hoy]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2not).pow_left j
  have hoxy : orderOf (x * y) = 2 ^ j * Nat.card H := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hox, hoy]
  have hsup : (Q ⊔ H : Subgroup G) = Subgroup.zpowers (x * y) := by
    apply le_antisymm
    · rw [sup_le_iff, ← hx, ← hy, Subgroup.zpowers_le, Subgroup.zpowers_le]
      constructor
      · have h1 : (x * y) ^ orderOf y = x ^ orderOf y := by
          rw [hcomm.mul_pow, pow_orderOf_eq_one, mul_one]
        have hbez := Nat.gcd_eq_gcd_ab (orderOf x) (orderOf y)
        rw [hcop.gcd_eq_one] at hbez
        have hx1 : x = (x ^ orderOf y) ^ (Nat.gcdB (orderOf x) (orderOf y)) := by
          have hz : x ^ (1 : ℤ) =
              x ^ ((orderOf x : ℤ) * Nat.gcdA (orderOf x) (orderOf y) +
                (orderOf y : ℤ) * Nat.gcdB (orderOf x) (orderOf y)) := by
            rw [← hbez]; rfl
          rw [zpow_one, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
            pow_orderOf_eq_one, one_zpow, one_mul] at hz
          exact hz
        have hxmem : ((x * y) ^ orderOf y) ^ (Nat.gcdB (orderOf x) (orderOf y)) ∈ Subgroup.zpowers (x * y) :=
          Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers (x * y)) _) _
        rwa [h1, ← hx1] at hxmem
      · have h1 : (x * y) ^ orderOf x = y ^ orderOf x := by
          rw [hcomm.mul_pow, pow_orderOf_eq_one, one_mul]
        have hbez := Nat.gcd_eq_gcd_ab (orderOf y) (orderOf x)
        rw [hcop.symm.gcd_eq_one] at hbez
        have hy1 : y = (y ^ orderOf x) ^ (Nat.gcdB (orderOf y) (orderOf x)) := by
          have hz : y ^ (1 : ℤ) =
              y ^ ((orderOf y : ℤ) * Nat.gcdA (orderOf y) (orderOf x) +
                (orderOf x : ℤ) * Nat.gcdB (orderOf y) (orderOf x)) := by
            rw [← hbez]; rfl
          rw [zpow_one, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
            pow_orderOf_eq_one, one_zpow, one_mul] at hz
          exact hz
        have hymem : ((x * y) ^ orderOf x) ^ (Nat.gcdB (orderOf y) (orderOf x)) ∈ Subgroup.zpowers (x * y) :=
          Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers (x * y)) _) _
        rwa [h1, ← hy1] at hymem
    · rw [Subgroup.zpowers_le]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hxQ) (Subgroup.mem_sup_right hyH)
  rw [hsup, Nat.card_zpowers, hoxy]
  exact ⟨Subgroup.isCyclic_zpowers _, rfl⟩

private lemma normalizer_div_centralizer_dvd_totient_of_isCyclic {G : Type} [Group G] [Finite G]
    (P : Subgroup G) (hPcyc : IsCyclic P) :
    Nat.card (Subgroup.normalizer (P : Set G)) ∣
      Nat.totient (Nat.card P) * Nat.card (Subgroup.centralizer (P : Set G)) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : IsCyclic P := hPcyc
  set n := Fintype.card P
  have hn_eq : Nat.card P = n := Nat.card_eq_fintype_card
  have hn : 0 < n := by rw [← hn_eq]; exact Nat.card_pos
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P)
  have hg_gen : ∀ x : P, x ∈ Subgroup.zpowers g := by
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
    intro x
    rw [htop]
    trivial
  have hord : orderOf g.1 = n := by rw [Subgroup.orderOf_coe, hg, hn_eq]
  have hval1 : g.1 ^ (1 : ZMod n).val = g.1 := by
    have h1 : (1 : ZMod n).val = 1 % n := by rw [← Nat.cast_one, ZMod.val_natCast]
    rw [h1, ← hord, pow_mod_orderOf, pow_one]
  have hconj_mem : ∀ u : Subgroup.normalizer (P : Set G), u.1 * g.1 * u.1⁻¹ ∈ P := by
    intro u
    exact (Subgroup.mem_normalizer_iff.mp u.2 g.1).mp g.2
  have huniq : ∀ u : Subgroup.normalizer (P : Set G),
      ∃! k : ZMod n, (⟨u.1 * g.1 * u.1⁻¹, hconj_mem u⟩ : P) = g ^ k.val := by
    intro u
    exact IsCyclic.unique_zpow_zmod hg_gen ⟨u.1 * g.1 * u.1⁻¹, hconj_mem u⟩
  let f0 : Subgroup.normalizer (P : Set G) → ZMod n := fun u => (huniq u).choose
  have hf0_spec : ∀ u : Subgroup.normalizer (P : Set G), u.1 * g.1 * u.1⁻¹ = g.1 ^ (f0 u).val := by
    intro u
    have h := congrArg Subtype.val (huniq u).choose_spec.1
    simpa using h
  have hf0_eq : ∀ (u : Subgroup.normalizer (P : Set G)) (k : ZMod n),
      u.1 * g.1 * u.1⁻¹ = g.1 ^ k.val → f0 u = k := by
    intro u k hk
    have hk' : (⟨u.1 * g.1 * u.1⁻¹, hconj_mem u⟩ : P) = g ^ k.val := Subtype.ext (by simpa using hk)
    exact ((huniq u).choose_spec.2 k hk').symm
  let φ0 : Subgroup.normalizer (P : Set G) →* ZMod n :=
    { toFun := f0
      map_one' := by
        apply hf0_eq
        rw [OneMemClass.coe_one, one_mul, inv_one, mul_one, hval1]
      map_mul' := fun u v => by
        apply hf0_eq
        have hmul : (u * v).1 * g.1 * (u * v).1⁻¹ = g.1 ^ ((f0 u).val * (f0 v).val) := by
          calc (u * v).1 * g.1 * (u * v).1⁻¹
              = u.1 * (v.1 * g.1 * v.1⁻¹) * u.1⁻¹ := by simp [mul_assoc]
            _ = u.1 * g.1 ^ (f0 v).val * u.1⁻¹ := by rw [hf0_spec v]
            _ = (u.1 * g.1 * u.1⁻¹) ^ (f0 v).val := by rw [conj_pow]
            _ = (g.1 ^ (f0 u).val) ^ (f0 v).val := by rw [hf0_spec u]
            _ = g.1 ^ ((f0 u).val * (f0 v).val) := by rw [← pow_mul]
        rw [hmul, ZMod.val_mul]
        set k := (f0 u).val * (f0 v).val
        rw [← hord, pow_mod_orderOf] }
  let φ : Subgroup.normalizer (P : Set G) →* (ZMod n)ˣ := MonoidHom.toHomUnits φ0
  have hker_eq : Nat.card φ.ker = Nat.card (Subgroup.centralizer (P : Set G)) := by
    have hC_le_N : Subgroup.centralizer (P : Set G) ≤ Subgroup.normalizer (P : Set G) :=
      Subgroup.centralizer_le_normalizer (P : Set G)
    have hker_sub : φ.ker = (Subgroup.centralizer (P : Set G)).subgroupOf (Subgroup.normalizer (P : Set G)) := by
      ext u
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
      constructor
      · intro hu x hx
        have h1 : f0 u = 1 := by
          have := congrArg Units.val hu
          simpa [φ, φ0] using this
        have hgu : u.1 * g.1 * u.1⁻¹ = g.1 := by
          rw [hf0_spec u, h1, hval1]
        have hcomm_g : g.1 * u.1 = u.1 * g.1 := by
          have := congrArg (· * u.1) hgu
          simpa [mul_assoc] using this.symm
        obtain ⟨k, hk⟩ := hg_gen ⟨x, hx⟩
        have hxk : g.1 ^ k = x := by
          have := congrArg Subtype.val hk
          simpa using this
        rw [← hxk]
        exact (Commute.zpow_left hcomm_g k).eq
      · intro hcent
        apply Units.ext
        change f0 u = 1
        apply hf0_eq
        have hcomm : g.1 * u.1 = u.1 * g.1 := hcent g.1 g.2
        rw [← hcomm, mul_inv_cancel_right, hval1]
    rw [hker_sub, card_subgroupOf_eq_of_le hC_le_N]
  have hlag : Nat.card (Subgroup.normalizer (P : Set G)) = Nat.card φ.range * Nat.card φ.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 : Nat.card (Subgroup.normalizer (P : Set G) ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [h2] at h1
    exact h1
  have hrng_dvd : Nat.card φ.range ∣ Nat.totient n := by
    have h1 := Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_eq_fintype_card (α := (ZMod n)ˣ), ZMod.card_units_eq_totient] at h1
    exact h1
  rw [hlag, hker_eq, hn_eq]
  exact mul_dvd_mul_right hrng_dvd _

private lemma card_conjugates_eq_index_normalizer {G : Type} [Group G] [Fintype G]
    (P : Subgroup G) :
    open scoped Classical in
    ((Finset.univ : Finset G).image (fun g : G => P.map (MulAut.conj g).toMonoidHom)).card *
      Nat.card (Subgroup.normalizer (P : Set G)) = Nat.card G := by
  classical
  let f : G → Subgroup G := fun g => P.map (MulAut.conj g).toMonoidHom
  have hfib : ∀ Q ∈ (Finset.univ : Finset G).image f,
      ((Finset.univ : Finset G).filter (fun g => f g = Q)).card = Nat.card (Subgroup.normalizer (P : Set G)) := by
    intro Q hQ
    obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [Nat.card_eq_fintype_card]
    symm
    refine Finset.card_nbij (fun u : Subgroup.normalizer (P : Set G) => g0 * u.1) ?_ ?_ ?_
    · intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext x
      simp only [f, Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨u.1 * y * u.1⁻¹, (Subgroup.mem_normalizer_iff.mp u.2 y).mp hy, ?_⟩
        group
      · rintro ⟨y, hy, rfl⟩
        have hy' : u.1⁻¹ * y * u.1 ∈ P := by
          have hinv : u.1⁻¹ ∈ Subgroup.normalizer (P : Set G) := Subgroup.inv_mem _ u.2
          have := (Subgroup.mem_normalizer_iff.mp hinv y).mp hy
          simpa using this
        refine ⟨u.1⁻¹ * y * u.1, hy', ?_⟩
        group
    · intro u _ v _ huv
      exact Subtype.ext (mul_left_cancel huv)
    · intro g hg
      have hfg : f g = f g0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
      have hmem : g0⁻¹ * g ∈ Subgroup.normalizer (P : Set G) := by
        rw [Subgroup.mem_normalizer_iff]
        intro y
        have h1 : g * y * g⁻¹ ∈ f g ↔ y ∈ P := by
          simp only [f, Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
          constructor
          · rintro ⟨z, hz, hzy⟩
            have : z = y := by
              have := congrArg (fun w => g⁻¹ * w * g) hzy
              simpa [mul_assoc] using this
            rwa [← this]
          · intro hy; exact ⟨y, hy, rfl⟩
        have h2 : g * y * g⁻¹ ∈ f g0 ↔ g0⁻¹ * (g * y * g⁻¹) * g0 ∈ P := by
          simp only [f, Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
          constructor
          · rintro ⟨z, hz, hzy⟩
            have : g0⁻¹ * (g * y * g⁻¹) * g0 = z := by
              rw [← hzy]; group
            rwa [this]
          · intro hz
            exact ⟨g0⁻¹ * (g * y * g⁻¹) * g0, hz, by group⟩
        have heq : (g0⁻¹ * g) * y * (g0⁻¹ * g)⁻¹ = g0⁻¹ * (g * y * g⁻¹) * g0 := by group
        rw [heq, ← h2, ← hfg, h1]
      exact ⟨⟨g0⁻¹ * g, hmem⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by group⟩
  have hsum : ∑ Q ∈ (Finset.univ : Finset G).image f,
      ((Finset.univ : Finset G).filter (fun g => f g = Q)).card = (Finset.univ : Finset G).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (fun g _ => Finset.mem_image_of_mem f (Finset.mem_univ g))]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum

private lemma card_centralizer_conj {G : Type} [Group G] [Finite G]
    (P : Subgroup G) (g : G) :
    Nat.card (Subgroup.centralizer ((P.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G)) =
      Nat.card (Subgroup.centralizer (P : Set G)) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨g⁻¹ * x.1 * g, by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        have hgy : g * y * g⁻¹ ∈ (P.map (MulAut.conj g).toMonoidHom : Subgroup G) :=
          ⟨y, hy, rfl⟩
        have hc := x.2 (g * y * g⁻¹) hgy
        have := congrArg (fun w => g⁻¹ * w * g) hc
        simpa [mul_assoc] using this⟩
      invFun := fun x => ⟨g * x.1 * g⁻¹, by
        rw [Subgroup.mem_centralizer_iff]
        rintro _ ⟨y, hy, rfl⟩
        have hc := x.2 y hy
        have := congrArg (fun w => g * w * g⁻¹) hc
        simpa [mul_assoc] using this⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun x => Subtype.ext (by group) }

private lemma cyclic_sylow_two_case (h1 : H1) (h2 : H2)
    (G : Type) [Group G] [Fintype G]
    {a m : ℕ} (hcard : Nat.card G = 2 ^ a * m) (_ha : 1 ≤ a) (hm : Odd m)
    (S : Sylow 2 G) (hScyc : IsCyclic S) :
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hScard : Nat.card S = 2 ^ a := sylow_two_card hcard hm S
  rw [hcard, edgeCount_zmod_two_pow_mul hm, edgeCount_eq_sum_cyclic]
  -- Split cyclic subgroups of G into odd-order and even-order
  let Cyc : Finset (Subgroup G) := (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L)
  let CycOdd : Finset (Subgroup G) := Cyc.filter (fun L : Subgroup G => Odd (Nat.card ↥L))
  let CycEven : Finset (Subgroup G) := Cyc.filter (fun L : Subgroup G => ¬ Odd (Nat.card ↥L))
  have hsplit : ∑ L ∈ Cyc, (Nat.card ↥L).primeFactors.card =
      (∑ L ∈ CycOdd, (Nat.card ↥L).primeFactors.card) +
        (∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card) :=
    (Finset.sum_filter_add_sum_filter_not Cyc (fun L : Subgroup G => Odd (Nat.card ↥L))
      (fun L => (Nat.card ↥L).primeFactors.card)).symm
  rw [hsplit]
  have hodd : ∑ d ∈ m.divisors, d.primeFactors.card ≤ ∑ L ∈ CycOdd, (Nat.card ↥L).primeFactors.card := by
    have heq : CycOdd = (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L ∧ Odd (Nat.card ↥L)) := by
      ext L; simp [CycOdd, Cyc]
    rw [heq]
    exact odd_cyclic_edges_ge_B h1 h2 G hcard hm
  -- For each j ∈ Icc 1 a, pick P_j ≤ S of order 2^j, sum over conjugates Q of P_j and odd cyclic H ≤ C_G(Q)
  have hlayer : ∀ j ∈ Finset.Icc 1 a,
      ∑ d ∈ m.divisors, (d.primeFactors.card + 1) ≤
        ∑ L ∈ CycEven.filter (fun L : Subgroup G => (Nat.card ↥L).factorization 2 = j),
          (Nat.card ↥L).primeFactors.card := by
    intro j hj
    obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
    have hdvd : 2 ^ j ∣ Nat.card (S : Subgroup G) := by
      rw [hScard]; exact pow_dvd_pow 2 hja
    obtain ⟨P, hPS, hPcard⟩ := exists_subgroup_card_of_isCyclic (L := (S : Subgroup G)) hScyc hdvd
    have hPcyc : IsCyclic P := Subgroup.isCyclic_of_le hPS
    let Orbs : Finset (Subgroup G) :=
      (Finset.univ : Finset G).image (fun g : G => P.map (MulAut.conj g).toMonoidHom)
    -- Decompose |C_G(P)| = 2^b * c with Odd c
    obtain ⟨b, c, hCcard, hc_odd⟩ := card_two_part_split (Nat.card_pos (α := Subgroup.centralizer (P : Set G)))
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc_odd)
    have htot_pow : Nat.totient (Nat.card P) = 2 ^ (j - 1) := by
      rw [hPcard, Nat.totient_prime_pow Nat.prime_two hj1]
      simp
    have hN_dvd := normalizer_div_centralizer_dvd_totient_of_isCyclic P hPcyc
    rw [htot_pow, hCcard] at hN_dvd
    have horb_mul := card_conjugates_eq_index_normalizer P
    have hc_dvd_m : c ∣ m := by
      have h1 : c ∣ Nat.card G := by
        have hC_dvd : Nat.card (Subgroup.centralizer (P : Set G)) ∣ Nat.card G :=
          Subgroup.card_subgroup_dvd_card _
        rw [hCcard] at hC_dvd
        exact (dvd_mul_left c (2 ^ b)).trans hC_dvd
      rw [hcard] at h1
      have hcop : Nat.Coprime c (2 ^ a) :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          (Nat.not_even_iff_odd.mpr hc_odd) (even_iff_two_dvd.mpr h)).symm).pow_right a
      exact hcop.dvd_of_dvd_mul_left h1
    have hmc_le_orbs : m / c ≤ Orbs.card := by
      have hprod_dvd : Nat.card G ∣ Orbs.card * (2 ^ (j - 1) * (2 ^ b * c)) := by
        rw [← horb_mul]
        exact mul_dvd_mul_left Orbs.card hN_dvd
      rw [hcard] at hprod_dvd
      have hmc_dvd : m / c ∣ Orbs.card * 2 ^ (j - 1 + b) := by
        have h1 : m ∣ Orbs.card * 2 ^ (j - 1 + b) * c := by
          have h2 : m ∣ 2 ^ a * m := dvd_mul_left m (2 ^ a)
          have h3 : Orbs.card * (2 ^ (j - 1) * (2 ^ b * c)) = Orbs.card * 2 ^ (j - 1 + b) * c := by
            rw [pow_add]; ring
          rw [← h3]
          exact h2.trans hprod_dvd
        obtain ⟨k, hk⟩ := h1
        have hcm : m / c * c = m := Nat.div_mul_cancel hc_dvd_m
        have hmul : (m / c * k) * c = (Orbs.card * 2 ^ (j - 1 + b)) * c := by
          calc (m / c * k) * c = (m / c * c) * k := by ring
            _ = m * k := by rw [hcm]
            _ = Orbs.card * 2 ^ (j - 1 + b) * c := hk.symm
        exact ⟨k, (Nat.eq_of_mul_eq_mul_right hc0 hmul).symm⟩
      have hmc_odd : Odd (m / c) := hm.of_dvd_nat (Nat.div_dvd_of_dvd hc_dvd_m)
      have hcop : Nat.Coprime (m / c) (2 ^ (j - 1 + b)) :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          (Nat.not_even_iff_odd.mpr hmc_odd) (even_iff_two_dvd.mpr h)).symm).pow_right _
      have hdvd_orbs : m / c ∣ Orbs.card := hcop.dvd_of_dvd_mul_right hmc_dvd
      have horbs_pos : 0 < Orbs.card := by
        have : Orbs.Nonempty := ⟨P.map (MulAut.conj (1 : G)).toMonoidHom,
          Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
        exact this.card_pos
      exact Nat.le_of_dvd horbs_pos hdvd_orbs
    -- For each Q ∈ Orbs, map odd cyclic H ≤ C_G(Q) to Q ⊔ H in CycEven with v_2 = j
    have hQ_bound : ∀ Q ∈ Orbs,
        ∑ d ∈ c.divisors, (d.primeFactors.card + 1) ≤
          ∑ L ∈ (CycEven.filter (fun L : Subgroup G => (Nat.card ↥L).factorization 2 = j)).filter
            (fun L : Subgroup G => Q ≤ L), (Nat.card ↥L).primeFactors.card := by
      intro Q hQ
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hQ
      let Qs : Subgroup G := P.map (MulAut.conj g).toMonoidHom
      have hQcyc : IsCyclic Qs := by
        have : IsCyclic P := hPcyc
        exact isCyclic_of_surjective
          (Subgroup.equivMapOfInjective P (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toMonoidHom
          (Subgroup.equivMapOfInjective P (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).surjective
      have hQcard : Nat.card Qs = 2 ^ j := by
        rw [← hPcard]
        exact Nat.card_congr (Subgroup.equivMapOfInjective P (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm
      have hCQcard : Nat.card (Subgroup.centralizer (Qs : Set G)) = 2 ^ b * c := by
        rw [card_centralizer_conj P g, hCcard]
      have hF := odd_cyclic_F_ge_F h1 h2 (Subgroup.centralizer (Qs : Set G)) hCQcard hc_odd
      refine hF.trans ?_
      let fH : Subgroup (Subgroup.centralizer (Qs : Set G)) → Subgroup G :=
        fun H => Qs ⊔ H.map (Subgroup.centralizer (Qs : Set G)).subtype
      let Dom := (Finset.univ : Finset (Subgroup (Subgroup.centralizer (Qs : Set G)))).filter
        (fun H : Subgroup (Subgroup.centralizer (Qs : Set G)) => IsCyclic ↥H ∧ Odd (Nat.card ↥H))
      let Tgt := (CycEven.filter (fun L : Subgroup G => (Nat.card ↥L).factorization 2 = j)).filter
        (fun L : Subgroup G => Qs ≤ L)
      have hmap_card : ∀ H : Subgroup (Subgroup.centralizer (Qs : Set G)),
          Nat.card (H.map (Subgroup.centralizer (Qs : Set G)).subtype) = Nat.card H := by
        intro H
        exact Nat.card_congr
          (Subgroup.equivMapOfInjective H (Subgroup.centralizer (Qs : Set G)).subtype Subtype.val_injective).symm
      have hmap_cyc : ∀ H : Subgroup (Subgroup.centralizer (Qs : Set G)), IsCyclic H →
          IsCyclic (H.map (Subgroup.centralizer (Qs : Set G)).subtype) := by
        intro H hH
        have : IsCyclic H := hH
        exact isCyclic_of_surjective
          (Subgroup.equivMapOfInjective H (Subgroup.centralizer (Qs : Set G)).subtype Subtype.val_injective).toMonoidHom
          (Subgroup.equivMapOfInjective H (Subgroup.centralizer (Qs : Set G)).subtype Subtype.val_injective).surjective
      have hmem : ∀ H ∈ Dom, fH H ∈ Tgt := by
        intro H hH
        obtain ⟨_, hHcyc, hHodd⟩ := Finset.mem_filter.mp hH
        have hH'cyc := hmap_cyc H hHcyc
        have hH'odd : Odd (Nat.card (H.map (Subgroup.centralizer (Qs : Set G)).subtype)) := by
          rw [hmap_card]; exact hHodd
        have hH'le : H.map (Subgroup.centralizer (Qs : Set G)).subtype ≤ Subgroup.centralizer (Qs : Set G) := by
          rintro x ⟨y, _, rfl⟩; exact y.2
        obtain ⟨hLcyc, hLcard⟩ := sup_cyclic_two_pow_odd hQcyc hH'cyc hQcard hH'odd hH'le
        rw [hmap_card] at hLcard
        have hH0 : 0 < Nat.card H := Nat.card_pos
        have h2H : ¬ 2 ∣ Nat.card H := fun h => (Nat.not_even_iff_odd.mpr hHodd) (even_iff_two_dvd.mpr h)
        have hLnotodd : ¬ Odd (Nat.card (fH H)) := by
          rw [hLcard]
          exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
            (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _))
        have hLv2 : (Nat.card (fH H)).factorization 2 = j := by
          rw [hLcard, Nat.factorization_mul (pow_ne_zero j (by decide)) hH0.ne', Finsupp.add_apply,
            Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd h2H, add_zero]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc⟩, hLnotodd⟩, hLv2⟩, le_sup_left⟩
      have hinj : Set.InjOn fH (Dom : Set _) := by
        intro H₁ hH₁ H₂ hH₂ heq
        obtain ⟨_, h1cyc, h1odd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH₁)
        obtain ⟨_, h2cyc, h2odd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH₂)
        have h1'le : H₁.map (Subgroup.centralizer (Qs : Set G)).subtype ≤ Subgroup.centralizer (Qs : Set G) := by
          rintro x ⟨y, _, rfl⟩; exact y.2
        have h2'le : H₂.map (Subgroup.centralizer (Qs : Set G)).subtype ≤ Subgroup.centralizer (Qs : Set G) := by
          rintro x ⟨y, _, rfl⟩; exact y.2
        obtain ⟨hL1cyc, hL1card⟩ := sup_cyclic_two_pow_odd hQcyc (hmap_cyc H₁ h1cyc) hQcard
          (by rw [hmap_card]; exact h1odd) h1'le
        obtain ⟨_, hL2card⟩ := sup_cyclic_two_pow_odd hQcyc (hmap_cyc H₂ h2cyc) hQcard
          (by rw [hmap_card]; exact h2odd) h2'le
        have hcards : Nat.card (H₁.map (Subgroup.centralizer (Qs : Set G)).subtype) =
            Nat.card (H₂.map (Subgroup.centralizer (Qs : Set G)).subtype) := by
          have hc := congrArg (fun L : Subgroup G => Nat.card ↥L) heq
          rw [hL1card, hL2card] at hc
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) j) hc
        have hmap_eq : H₁.map (Subgroup.centralizer (Qs : Set G)).subtype =
            H₂.map (Subgroup.centralizer (Qs : Set G)).subtype := by
          have heq' : Qs ⊔ H₁.map (Subgroup.centralizer (Qs : Set G)).subtype =
              Qs ⊔ H₂.map (Subgroup.centralizer (Qs : Set G)).subtype := heq
          exact subgroup_card_eq_imp_eq_of_isCyclic hL1cyc le_sup_right
            (le_sup_right.trans heq'.symm.le) hcards
        exact Subgroup.map_injective (Subgroup.centralizer (Qs : Set G)).subtype_injective hmap_eq
      have hval : ∀ H ∈ Dom,
          ((Nat.card ↥H).primeFactors.card + 1) = (Nat.card ↥(fH H)).primeFactors.card := by
        intro H hH
        obtain ⟨_, hHcyc, hHodd⟩ := Finset.mem_filter.mp hH
        have hH'le : H.map (Subgroup.centralizer (Qs : Set G)).subtype ≤ Subgroup.centralizer (Qs : Set G) := by
          rintro x ⟨y, _, rfl⟩; exact y.2
        obtain ⟨_, hLcard⟩ := sup_cyclic_two_pow_odd hQcyc (hmap_cyc H hHcyc) hQcard
          (by rw [hmap_card]; exact hHodd) hH'le
        rw [hmap_card] at hLcard
        have h2H : ¬ 2 ∣ Nat.card H := fun h => (Nat.not_even_iff_odd.mpr hHodd) (even_iff_two_dvd.mpr h)
        rw [hLcard, primeFactors_prime_pow_mul_card Nat.prime_two h2H Nat.card_pos,
          if_neg (by omega : j ≠ 0)]
      calc ∑ H ∈ Dom, ((Nat.card ↥H).primeFactors.card + 1)
          = ∑ H ∈ Dom, (Nat.card ↥(fH H)).primeFactors.card := Finset.sum_congr rfl hval
        _ = ∑ L ∈ Dom.image fH, (Nat.card ↥L).primeFactors.card :=
            (Finset.sum_image (f := fun L : Subgroup G => (Nat.card ↥L).primeFactors.card)
              (fun a ha b hb h => hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)).symm
        _ ≤ ∑ L ∈ Tgt, (Nat.card ↥L).primeFactors.card :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)
    -- Disjointness across distinct Q ∈ Orbs inside the v_2 = j layer
    let Layer := CycEven.filter (fun L : Subgroup G => (Nat.card ↥L).factorization 2 = j)
    have hdisj : (Orbs : Set (Subgroup G)).PairwiseDisjoint
        (fun Q => Layer.filter (fun L : Subgroup G => Q ≤ L)) := by
      intro Q₁ hQ₁ Q₂ hQ₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro L hL1 hL2
      obtain ⟨hL_layer, hQ1L⟩ := Finset.mem_filter.mp hL1
      obtain ⟨_, hQ2L⟩ := Finset.mem_filter.mp hL2
      have hLcyc : IsCyclic L := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL_layer).1).1).2
      obtain ⟨g1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
      obtain ⟨g2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
      have hc1 : Nat.card (P.map (MulAut.conj g1).toMonoidHom) = 2 ^ j := by
        rw [← hPcard]
        exact Nat.card_congr (Subgroup.equivMapOfInjective P (MulAut.conj g1).toMonoidHom (MulAut.conj g1).injective).symm
      have hc2 : Nat.card (P.map (MulAut.conj g2).toMonoidHom) = 2 ^ j := by
        rw [← hPcard]
        exact Nat.card_congr (Subgroup.equivMapOfInjective P (MulAut.conj g2).toMonoidHom (MulAut.conj g2).injective).symm
      exact hne (subgroup_card_eq_imp_eq_of_isCyclic hLcyc hQ1L hQ2L (hc1.trans hc2.symm))
    have hbiUnion_sub : Orbs.biUnion (fun Q => Layer.filter (fun L : Subgroup G => Q ≤ L)) ⊆ Layer := by
      intro L hL
      obtain ⟨Q, _, hLQ⟩ := Finset.mem_biUnion.mp hL
      exact (Finset.mem_filter.mp hLQ).1
    have hmc_odd : Odd (m / c) := hm.of_dvd_nat (Nat.div_dvd_of_dvd hc_dvd_m)
    have hF_step : ∑ d ∈ m.divisors, (d.primeFactors.card + 1) ≤
        (m / c) * (∑ d ∈ c.divisors, (d.primeFactors.card + 1)) := by
      have hm_eq : m = (m / c) * c := (Nat.div_mul_cancel hc_dvd_m).symm
      conv_lhs => rw [hm_eq]
      exact F_odd_mul_le hmc_odd hc0
    calc ∑ d ∈ m.divisors, (d.primeFactors.card + 1)
        ≤ (m / c) * (∑ d ∈ c.divisors, (d.primeFactors.card + 1)) := hF_step
      _ ≤ Orbs.card * (∑ d ∈ c.divisors, (d.primeFactors.card + 1)) :=
          Nat.mul_le_mul_right _ hmc_le_orbs
      _ = ∑ _Q ∈ Orbs, (∑ d ∈ c.divisors, (d.primeFactors.card + 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ Q ∈ Orbs, ∑ L ∈ Layer.filter (fun L : Subgroup G => Q ≤ L),
            (Nat.card ↥L).primeFactors.card := Finset.sum_le_sum hQ_bound
      _ = ∑ L ∈ Orbs.biUnion (fun Q => Layer.filter (fun L : Subgroup G => Q ≤ L)),
            (Nat.card ↥L).primeFactors.card := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ L ∈ Layer, (Nat.card ↥L).primeFactors.card := Finset.sum_le_sum_of_subset hbiUnion_sub
  -- Sum the disjoint layers j ∈ Icc 1 a inside CycEven
  have hlayer_disj : (Finset.Icc 1 a : Set ℕ).PairwiseDisjoint
      (fun j => CycEven.filter (fun L : Subgroup G => (Nat.card ↥L).factorization 2 = j)) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro L h1L h2L
    exact hne ((Finset.mem_filter.mp h1L).2.symm.trans (Finset.mem_filter.mp h2L).2)
  have hlayer_sub : (Finset.Icc 1 a).biUnion
      (fun j => CycEven.filter (fun L : Subgroup G => (Nat.card ↥L).factorization 2 = j)) ⊆ CycEven := by
    intro L hL
    obtain ⟨j, _, hLj⟩ := Finset.mem_biUnion.mp hL
    exact (Finset.mem_filter.mp hLj).1
  have heven : a * (∑ d ∈ m.divisors, (d.primeFactors.card + 1)) ≤
      ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := by
    calc a * (∑ d ∈ m.divisors, (d.primeFactors.card + 1))
        = ∑ _j ∈ Finset.Icc 1 a, (∑ d ∈ m.divisors, (d.primeFactors.card + 1)) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
      _ ≤ ∑ j ∈ Finset.Icc 1 a,
            ∑ L ∈ CycEven.filter (fun L : Subgroup G => (Nat.card ↥L).factorization 2 = j),
              (Nat.card ↥L).primeFactors.card := Finset.sum_le_sum hlayer
      _ = ∑ L ∈ (Finset.Icc 1 a).biUnion
            (fun j => CycEven.filter (fun L : Subgroup G => (Nat.card ↥L).factorization 2 = j)),
              (Nat.card ↥L).primeFactors.card := (Finset.sum_biUnion hlayer_disj).symm
      _ ≤ ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := Finset.sum_le_sum_of_subset hlayer_sub
  exact Nat.add_le_add hodd heven

private lemma no_element_two_pow_dvd_of_not_cyclic_sylow {G : Type} [Group G] [Finite G]
    {a m : ℕ} (hcard : Nat.card G = 2 ^ a * m) (hm : Odd m)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S) (x : G) :
    ¬ (2 ^ a ∣ orderOf x) := by
  intro hdvd
  have hzdvd : 2 ^ a ∣ Nat.card (Subgroup.zpowers x) := by rwa [Nat.card_zpowers]
  obtain ⟨P, hPx, hPcard⟩ := exists_subgroup_card_of_isCyclic (Subgroup.isCyclic_zpowers x) hzdvd
  have hPcyc : IsCyclic P := Subgroup.isCyclic_of_le hPx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP2 : IsPGroup 2 P := IsPGroup.of_card hPcard
  obtain ⟨S', hPS'⟩ := hP2.exists_le_sylow
  have hS'card : Nat.card S' = 2 ^ a := sylow_two_card hcard hm S'
  have hPeq : P = S' := by
    have : Fintype S' := Fintype.ofFinite S'
    have hsub : P.subgroupOf S' = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [card_subgroupOf_eq_of_le hPS', hPcard, hS'card])
    apply le_antisymm hPS'
    intro y hy
    have : (⟨y, hy⟩ : S') ∈ P.subgroupOf S' := by rw [hsub]; trivial
    exact this
  have hS'cyc : IsCyclic S' := hPeq ▸ hPcyc
  have hiso : S' ≃* S := Sylow.equiv S' S
  exact hSnc (isCyclic_of_surjective hiso.toMonoidHom hiso.surjective)

private lemma w_two_pow_mul_odd {j d : ℕ} (hj : 1 ≤ j) (hd : Odd d) :
    ((2 ^ j * d).primeFactors.card : ℚ) / (Nat.totient (2 ^ j * d) : ℚ) =
      ((d.primeFactors.card + 1 : ℕ) : ℚ) / ((2 ^ (j - 1) : ℕ) * (Nat.totient d : ℚ)) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have h2d : ¬ 2 ∣ d := fun h => (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr h)
  have hcop : Nat.Coprime (2 ^ j) d := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).pow_left j
  rw [primeFactors_prime_pow_mul_card Nat.prime_two h2d hd0, if_neg (by omega : j ≠ 0),
    Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two hj]
  push_cast
  ring

private lemma noncyclic_ge_three_case (h1 : H1) (h2 : H2)
    (G : Type) [Group G] [Fintype G]
    {a m : ℕ} (hcard : Nat.card G = 2 ^ a * m) (ha : 3 ≤ a) (hm : Odd m)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S) :
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G := by
  classical
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  obtain ⟨f, hf⟩ := exists_order_dvd_equiv h1 h2 G
  have hno2a : ∀ x : G, ¬ (2 ^ a ∣ orderOf x) :=
    no_element_two_pow_dvd_of_not_cyclic_sylow hcard hm S hSnc
  let w : ℕ → ℚ := fun k => (k.primeFactors.card : ℚ) / (Nat.totient k : ℚ)
  have hq : (edgeCount (Multiplicative (ZMod (Nat.card G))) : ℚ) ≤ (edgeCount G : ℚ) := by
    rw [edgeCount_eq_sum_elements, edgeCount_eq_sum_elements]
    have hreidx : ∑ g : G, w (orderOf g) = ∑ y : Multiplicative (ZMod (Nat.card G)), w (orderOf (f.symm y)) :=
      (Equiv.sum_comp f.symm (fun g => w (orderOf g))).symm
    change ∑ y : Multiplicative (ZMod (Nat.card G)), w (orderOf y) ≤ ∑ g : G, w (orderOf g)
    rw [hreidx]
    -- Partition by odd part of orderOf y
    let oddPart : ℕ → ℕ := fun k => k / 2 ^ (k.factorization 2)
    have hmaps : ∀ y ∈ (Finset.univ : Finset (Multiplicative (ZMod (Nat.card G)))),
        oddPart (orderOf y) ∈ m.divisors := by
      intro y _
      have hy0 : 0 < orderOf y := orderOf_pos y
      have hdvd : orderOf y ∣ Nat.card G := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] using orderOf_dvd_card (x := y)
      have hodd_d : Odd (oddPart (orderOf y)) :=
        Nat.not_even_iff_odd.mp fun he =>
          Nat.not_dvd_ordCompl Nat.prime_two hy0.ne' (even_iff_two_dvd.mp he)
      have hd_dvd_G : oddPart (orderOf y) ∣ 2 ^ a * m := by
        rw [← hcard]
        exact (Nat.div_dvd_of_dvd (Nat.ordProj_dvd (orderOf y) 2)).trans hdvd
      have hcop : Nat.Coprime (oddPart (orderOf y)) (2 ^ a) :=
        ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          (Nat.not_even_iff_odd.mpr hodd_d) (even_iff_two_dvd.mpr h)).symm).pow_right a
      exact Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left hd_dvd_G, hm0.ne'⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd_odd : Odd d := hm.of_dvd_nat hd_dvd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm0
    have h2d : ¬ 2 ∣ d := fun h => (Nat.not_even_iff_odd.mpr hd_odd) (even_iff_two_dvd.mpr h)
    -- Split fiber by 2-adic valuation j ∈ range (a + 1)
    let Fib := (Finset.univ : Finset (Multiplicative (ZMod (Nat.card G)))).filter (fun y => oddPart (orderOf y) = d)
    have hfib_maps : ∀ y ∈ Fib, (orderOf y).factorization 2 ∈ Finset.range (a + 1) := by
      intro y _
      have hy_dvd : orderOf y ∣ 2 ^ a * m := by
        rw [← hcard]
        simpa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] using orderOf_dvd_card (x := y)
      have h2a_le : (orderOf y).factorization 2 ≤ a := by
        have h1 : 2 ^ ((orderOf y).factorization 2) ∣ 2 ^ a * m :=
          (Nat.ordProj_dvd (orderOf y) 2).trans hy_dvd
        have hcop : Nat.Coprime (2 ^ ((orderOf y).factorization 2)) m :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
            (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)).pow_left _
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h1)
      exact Finset.mem_range.mpr (by omega)
    have hfib_eq : ∀ j ∈ Finset.range (a + 1),
        Fib.filter (fun y => (orderOf y).factorization 2 = j) =
          (Finset.univ : Finset (Multiplicative (ZMod (Nat.card G)))).filter (fun y => orderOf y = 2 ^ j * d) := by
      intro j _
      ext y
      simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hodd_eq, hj_eq⟩
        have hmul := Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf y) 2)
        change orderOf y / 2 ^ (orderOf y).factorization 2 = d at hodd_eq
        rw [hodd_eq, hj_eq] at hmul
        exact hmul.symm
      · intro hord
        have hv2 : (orderOf y).factorization 2 = j := by
          rw [hord, Nat.factorization_mul (pow_ne_zero j (by decide)) hd0.ne', Finsupp.add_apply,
            Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd h2d, add_zero]
        refine ⟨?_, hv2⟩
        change orderOf y / 2 ^ ((orderOf y).factorization 2) = d
        rw [hv2, hord, Nat.mul_div_cancel_left d (pow_pos (by decide) j)]
    have hpoint_decomp : ∀ (y : Multiplicative (ZMod (Nat.card G))) (j : ℕ),
        orderOf y = 2 ^ j * d →
        ∃ i e : ℕ, orderOf (f.symm y) = 2 ^ i * e ∧ i ≤ j ∧ i < a ∧ e ∣ d ∧ Odd e ∧
          (y ≠ 1 → 1 < 2 ^ i * e) := by
      intro y j hord
      obtain ⟨i, e, hxe, he_odd⟩ := card_two_part_split (orderOf_pos (f.symm y))
      have hdvd_xy : 2 ^ i * e ∣ 2 ^ j * d := by
        rw [← hxe, ← hord]
        simpa using hf (f.symm y)
      have he_not2 : ¬ 2 ∣ e := fun h => (Nat.not_even_iff_odd.mpr he_odd) (even_iff_two_dvd.mpr h)
      have hi_le : i ≤ j := by
        have h1 : 2 ^ i ∣ 2 ^ j * d := (dvd_mul_right _ _).trans hdvd_xy
        have hcop : Nat.Coprime (2 ^ i) d := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).pow_left i
        exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h1)
      have hi_lt : i < a := by
        by_contra hge
        have h2a_dvd : 2 ^ a ∣ orderOf (f.symm y) := by
          rw [hxe]
          exact (pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
        exact hno2a (f.symm y) h2a_dvd
      have he_dvd : e ∣ d := by
        have h1 : e ∣ 2 ^ j * d := (dvd_mul_left _ _).trans hdvd_xy
        have hcop : Nat.Coprime e (2 ^ j) := ((Nat.prime_two.coprime_iff_not_dvd.mpr he_not2).symm).pow_right j
        exact hcop.dvd_of_dvd_mul_left h1
      refine ⟨i, e, hxe, hi_le, hi_lt, he_dvd, he_odd, ?_⟩
      intro hy1
      have hne1 : f.symm y ≠ 1 := by
        intro hfx
        have := (equiv_apply_eq_one_iff f hf (f.symm y)).mpr hfx
        rw [Equiv.apply_symm_apply] at this
        exact hy1 this
      have hpos : 0 < 2 ^ i * e := by rw [← hxe]; exact orderOf_pos _
      have hne_one : 2 ^ i * e ≠ 1 := by
        rw [← hxe]
        exact mt orderOf_eq_one_iff.mp hne1
      omega
    by_cases hd1 : d = 1
    · -- Pure 2-powers: pointwise w(o(y)) ≤ w(o(f.symm y))
      subst hd1
      refine Finset.sum_le_sum fun y hy => ?_
      set j := (orderOf y).factorization 2
      have hord : orderOf y = 2 ^ j * 1 := by
        have h1 := (Finset.mem_filter.mp hy).2
        have hmul := Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf y) 2)
        change 2 ^ j * oddPart (orderOf y) = orderOf y at hmul
        rw [h1] at hmul
        exact hmul.symm
      obtain ⟨i, e, hxe, hij, _, hed, _, hgt1⟩ := hpoint_decomp y j hord
      have he1 : e = 1 := Nat.dvd_one.mp hed
      subst he1
      by_cases hj0 : j = 0
      · have hi0 : i = 0 := by omega
        rw [hord, hxe, hj0, hi0]
      · have hyne : y ≠ 1 := by
          rintro rfl
          rw [orderOf_one] at hord
          have : 2 ≤ 2 ^ j := Nat.le_self_pow hj0 2
          omega
        have hi1 : 1 ≤ i := by
          have := hgt1 hyne
          by_contra h0
          have : i = 0 := by omega
          subst this; omega
        have hj1 : 1 ≤ j := by omega
        change w (orderOf y) ≤ w (orderOf (f.symm y))
        rw [hord, hxe]
        dsimp only [w]
        rw [w_two_pow_mul_odd hj1 odd_one, w_two_pow_mul_odd hi1 odd_one]
        simp only [Nat.primeFactors_one, Finset.card_empty, zero_add, Nat.totient_one, Nat.cast_one, mul_one]
        have hpow_le : ((2 ^ (i - 1) : ℕ) : ℚ) ≤ ((2 ^ (j - 1) : ℕ) : ℚ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i - 1 ≤ j - 1)
        have hpow_pos : (0 : ℚ) < ((2 ^ (i - 1) : ℕ) : ℚ) := by positivity
        exact one_div_le_one_div_of_le hpow_pos hpow_le
    · -- d > 1 odd: sum over j ∈ range (a + 1), gain at j = a pays for loss at j = 1
      have hd_gt1 : 1 < d := by omega
      have hωd_pos : 1 ≤ d.primeFactors.card := omega_pos_of_one_lt hd_gt1
      have hφd_pos : (0 : ℚ) < (Nat.totient d : ℚ) := by exact_mod_cast totient_pos_of_pos hd0
      have hφd_ge : (d.primeFactors.card + 1 : ℚ) ≤ (Nat.totient d : ℚ) := by
        exact_mod_cast omega_add_one_le_totient_odd hd_odd
      rw [← Finset.sum_fiberwise_of_maps_to hfib_maps, ← Finset.sum_fiberwise_of_maps_to hfib_maps]
      have hj_le_0 : ∀ y ∈ Fib.filter (fun y => (orderOf y).factorization 2 = 0),
          w (orderOf y) ≤ w (orderOf (f.symm y)) := by
        intro y hy
        rw [hfib_eq 0 (Finset.mem_range.mpr (by omega))] at hy
        have hord : orderOf y = 2 ^ 0 * d := (Finset.mem_filter.mp hy).2
        obtain ⟨i, e, hxe, hij, _, hed, _, hgt1⟩ := hpoint_decomp y 0 hord
        have hi0 : i = 0 := by omega
        subst hi0
        have hyne : y ≠ 1 := by
          rintro rfl
          rw [orderOf_one] at hord
          simp at hord; omega
        have he1 : 1 < e := by have := hgt1 hyne; simpa using this
        rw [hord, hxe]; simp only [pow_zero, one_mul, w]
        exact w_anti_odd hed hd_odd he1
      have hj_le_1 : ∑ y ∈ Fib.filter (fun y => (orderOf y).factorization 2 = 1), w (orderOf y) - 1 ≤
          ∑ y ∈ Fib.filter (fun y => (orderOf y).factorization 2 = 1), w (orderOf (f.symm y)) := by
        rw [hfib_eq 1 (Finset.mem_range.mpr (by omega))]
        have hpt : ∀ y ∈ (Finset.univ : Finset (Multiplicative (ZMod (Nat.card G)))).filter (fun y => orderOf y = 2 ^ 1 * d),
            w (orderOf y) - 1 / (Nat.totient d : ℚ) ≤ w (orderOf (f.symm y)) := by
          intro y hy
          have hord : orderOf y = 2 ^ 1 * d := (Finset.mem_filter.mp hy).2
          obtain ⟨i, e, hxe, hij, _, hed, he_odd, hgt1⟩ := hpoint_decomp y 1 hord
          have hyne : y ≠ 1 := by
            rintro rfl
            rw [orderOf_one] at hord
            omega
          have hwy : w (orderOf y) = ((d.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient d : ℚ) := by
            rw [hord]; simp only [w, w_two_pow_mul_odd (le_refl 1) hd_odd, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
          rw [hwy, hxe]
          by_cases hi0 : i = 0
          · subst hi0
            have he1 : 1 < e := by have := hgt1 hyne; simpa using this
            have hw := w_anti_odd hed hd_odd he1
            simp only [pow_zero, one_mul, w]
            push_cast
            have hsub : ((d.primeFactors.card : ℚ) + 1) / (Nat.totient d : ℚ) - 1 / (Nat.totient d : ℚ) =
                (d.primeFactors.card : ℚ) / (Nat.totient d : ℚ) := by ring
            linarith
          · have hi1 : i = 1 := by omega
            subst hi1
            have h1 : ((d.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient d : ℚ) ≤ w (2 ^ 1 * e) := by
              simp only [w, w_two_pow_mul_odd (le_refl 1) he_odd, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
              exact w1_anti_odd hed hd_odd
            have hpos : (0 : ℚ) ≤ 1 / (Nat.totient d : ℚ) := by positivity
            linarith
        have hsum_pt := Finset.sum_le_sum hpt
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_pt
        have hcard_2d : ((Finset.univ : Finset (Multiplicative (ZMod (Nat.card G)))).filter
            (fun y => orderOf y = 2 ^ 1 * d)).card = Nat.totient d := by
          have hdvd_G : 2 ^ 1 * d ∣ Fintype.card (Multiplicative (ZMod (Nat.card G))) := by
            rw [Fintype.card_multiplicative, ZMod.card, hcard]
            exact mul_dvd_mul (pow_dvd_pow 2 (by omega)) hd_dvd
          rw [IsCyclic.card_orderOf_eq_totient hdvd_G]
          have hcop : Nat.Coprime (2 ^ 1) d := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).pow_left 1
          rw [Nat.totient_mul hcop, pow_one, Nat.totient_two, one_mul]
        rw [hcard_2d, mul_one_div_cancel hφd_pos.ne'] at hsum_pt
        exact hsum_pt
      have hj_le_mid : ∀ j : ℕ, 2 ≤ j → j < a →
          ∀ y ∈ Fib.filter (fun y => (orderOf y).factorization 2 = j),
            w (orderOf y) ≤ w (orderOf (f.symm y)) := by
        intro j hj2 hja y hy
        rw [hfib_eq j (Finset.mem_range.mpr (by omega))] at hy
        have hord : orderOf y = 2 ^ j * d := (Finset.mem_filter.mp hy).2
        obtain ⟨i, e, hxe, hij, _, hed, he_odd, hgt1⟩ := hpoint_decomp y j hord
        have hyne : y ≠ 1 := by
          rintro rfl
          rw [orderOf_one] at hord
          have : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
          nlinarith
        rw [hord, hxe]
        simp only [w, w_two_pow_mul_odd (show 1 ≤ j by omega) hd_odd]
        by_cases hi0 : i = 0
        · subst hi0
          have he1 : 1 < e := by have := hgt1 hyne; simpa using this
          have hw := w_anti_odd hed hd_odd he1
          simp only [pow_zero, one_mul]
          have h2pow : (2 : ℚ) ≤ ((2 ^ (j - 1) : ℕ) : ℚ) := by
            exact_mod_cast (show 2 ^ 1 ≤ 2 ^ (j - 1) from Nat.pow_le_pow_right (by decide) (by omega))
          have hω1 : (1 : ℚ) ≤ (d.primeFactors.card : ℚ) := by exact_mod_cast hωd_pos
          have hden_pos : (0 : ℚ) < ((2 ^ (j - 1) : ℕ) : ℚ) * (Nat.totient d : ℚ) := by positivity
          have hcmp : ((d.primeFactors.card + 1 : ℕ) : ℚ) / (((2 ^ (j - 1) : ℕ) : ℚ) * (Nat.totient d : ℚ)) ≤
              (d.primeFactors.card : ℚ) / (Nat.totient d : ℚ) := by
            rw [div_le_div_iff₀ hden_pos hφd_pos]
            have h1 : (d.primeFactors.card : ℚ) * (Nat.totient d : ℚ) * 2 ≤
                (d.primeFactors.card : ℚ) * (Nat.totient d : ℚ) * ((2 ^ (j - 1) : ℕ) : ℚ) := by gcongr
            push_cast at h1 ⊢
            nlinarith
          exact hcmp.trans hw
        · have hi1 : 1 ≤ i := by omega
          rw [w_two_pow_mul_odd hi1 he_odd]
          have hw1 := w1_anti_odd hed hd_odd
          have hpow_le : ((2 ^ (i - 1) : ℕ) : ℚ) ≤ ((2 ^ (j - 1) : ℕ) : ℚ) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i - 1 ≤ j - 1)
          have h2i_pos : (0 : ℚ) < ((2 ^ (i - 1) : ℕ) : ℚ) := by positivity
          have h2j_pos : (0 : ℚ) < ((2 ^ (j - 1) : ℕ) : ℚ) := by positivity
          rw [div_mul_eq_div_div, div_mul_eq_div_div]
          calc (((d.primeFactors.card + 1 : ℕ) : ℚ) / ((2 ^ (j - 1) : ℕ) : ℚ)) / (Nat.totient d : ℚ)
              = (((d.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient d : ℚ)) / ((2 ^ (j - 1) : ℕ) : ℚ) := by ring
            _ ≤ (((e.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient e : ℚ)) / ((2 ^ (j - 1) : ℕ) : ℚ) := by gcongr
            _ ≤ (((e.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient e : ℚ)) / ((2 ^ (i - 1) : ℕ) : ℚ) := by
                exact div_le_div_of_nonneg_left (by positivity) h2i_pos hpow_le
            _ = (((e.primeFactors.card + 1 : ℕ) : ℚ) / ((2 ^ (i - 1) : ℕ) : ℚ)) / (Nat.totient e : ℚ) := by ring
      have hj_le_a : ∑ y ∈ Fib.filter (fun y => (orderOf y).factorization 2 = a), w (orderOf y) + 1 ≤
          ∑ y ∈ Fib.filter (fun y => (orderOf y).factorization 2 = a), w (orderOf (f.symm y)) := by
        rw [hfib_eq a (Finset.mem_range.mpr (by omega))]
        have hpt : ∀ y ∈ (Finset.univ : Finset (Multiplicative (ZMod (Nat.card G)))).filter (fun y => orderOf y = 2 ^ a * d),
            2 * w (orderOf y) ≤ w (orderOf (f.symm y)) := by
          intro y hy
          have hord : orderOf y = 2 ^ a * d := (Finset.mem_filter.mp hy).2
          obtain ⟨i, e, hxe, _, hi_lt, hed, he_odd, hgt1⟩ := hpoint_decomp y a hord
          have hyne : y ≠ 1 := by
            rintro rfl
            rw [orderOf_one] at hord
            have : 2 ≤ 2 ^ a := Nat.le_self_pow (by omega) 2
            nlinarith
          rw [hord, hxe]
          simp only [w, w_two_pow_mul_odd (show 1 ≤ a by omega) hd_odd]
          by_cases hi0 : i = 0
          · subst hi0
            have he1 : 1 < e := by have := hgt1 hyne; simpa using this
            have hw := w_anti_odd hed hd_odd he1
            simp only [pow_zero, one_mul]
            have h4pow : (4 : ℚ) ≤ ((2 ^ (a - 1) : ℕ) : ℚ) := by
              exact_mod_cast (show 2 ^ 2 ≤ 2 ^ (a - 1) from Nat.pow_le_pow_right (by decide) (by omega))
            have hω1 : (1 : ℚ) ≤ (d.primeFactors.card : ℚ) := by exact_mod_cast hωd_pos
            have hden_pos : (0 : ℚ) < ((2 ^ (a - 1) : ℕ) : ℚ) * (Nat.totient d : ℚ) := by positivity
            have hcmp : 2 * (((d.primeFactors.card + 1 : ℕ) : ℚ) / (((2 ^ (a - 1) : ℕ) : ℚ) * (Nat.totient d : ℚ))) ≤
                (d.primeFactors.card : ℚ) / (Nat.totient d : ℚ) := by
              rw [mul_div_assoc', div_le_div_iff₀ hden_pos hφd_pos]
              have h1 : (d.primeFactors.card : ℚ) * (Nat.totient d : ℚ) * 4 ≤
                  (d.primeFactors.card : ℚ) * (Nat.totient d : ℚ) * ((2 ^ (a - 1) : ℕ) : ℚ) := by gcongr
              push_cast at h1 ⊢
              nlinarith
            exact hcmp.trans hw
          · have hi1 : 1 ≤ i := by omega
            rw [w_two_pow_mul_odd hi1 he_odd]
            have hw1 := w1_anti_odd hed hd_odd
            have hpow_le : 2 * ((2 ^ (i - 1) : ℕ) : ℚ) ≤ ((2 ^ (a - 1) : ℕ) : ℚ) := by
              have hnat : 2 * 2 ^ (i - 1) ≤ 2 ^ (a - 1) := by
                have hmul : 2 * 2 ^ (i - 1) = 2 ^ i := by
                  conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
                rw [hmul]
                exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              exact_mod_cast hnat
            have h2i_pos : (0 : ℚ) < ((2 ^ (i - 1) : ℕ) : ℚ) := by positivity
            have h2a_pos : (0 : ℚ) < ((2 ^ (a - 1) : ℕ) : ℚ) := by positivity
            have hfrac : (2 : ℚ) / ((2 ^ (a - 1) : ℕ) : ℚ) ≤ 1 / ((2 ^ (i - 1) : ℕ) : ℚ) := by
              rw [div_le_div_iff₀ h2a_pos h2i_pos]
              linarith
            calc 2 * (((d.primeFactors.card + 1 : ℕ) : ℚ) / (((2 ^ (a - 1) : ℕ) : ℚ) * (Nat.totient d : ℚ)))
                = (((d.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient d : ℚ)) * (2 / ((2 ^ (a - 1) : ℕ) : ℚ)) := by ring
              _ ≤ (((e.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient e : ℚ)) * (2 / ((2 ^ (a - 1) : ℕ) : ℚ)) := by gcongr
              _ ≤ (((e.primeFactors.card + 1 : ℕ) : ℚ) / (Nat.totient e : ℚ)) * (1 / ((2 ^ (i - 1) : ℕ) : ℚ)) :=
                  mul_le_mul_of_nonneg_left hfrac (by positivity)
              _ = ((e.primeFactors.card + 1 : ℕ) : ℚ) / (((2 ^ (i - 1) : ℕ) : ℚ) * (Nat.totient e : ℚ)) := by ring
        have hsum_pt := Finset.sum_le_sum hpt
        rw [← Finset.mul_sum] at hsum_pt
        have hsum_a : ∑ y ∈ (Finset.univ : Finset (Multiplicative (ZMod (Nat.card G)))).filter
            (fun y => orderOf y = 2 ^ a * d), w (orderOf y) = ((d.primeFactors.card + 1 : ℕ) : ℚ) := by
          have hcongr : ∀ y ∈ (Finset.univ : Finset (Multiplicative (ZMod (Nat.card G)))).filter
              (fun y => orderOf y = 2 ^ a * d), w (orderOf y) = w (2 ^ a * d) :=
            fun y hy => by rw [(Finset.mem_filter.mp hy).2]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          have hdvd_G : 2 ^ a * d ∣ Fintype.card (Multiplicative (ZMod (Nat.card G))) := by
            rw [Fintype.card_multiplicative, ZMod.card, hcard]
            exact mul_dvd_mul_left (2 ^ a) hd_dvd
          rw [IsCyclic.card_orderOf_eq_totient hdvd_G]
          have hcop : Nat.Coprime (2 ^ a) d := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).pow_left a
          simp only [w, w_two_pow_mul_odd (show 1 ≤ a by omega) hd_odd,
            Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (show 1 ≤ a by omega)]
          have hne : ((2 ^ (a - 1) : ℕ) : ℚ) * (Nat.totient d : ℚ) ≠ 0 := by positivity
          push_cast
          field_simp
        have hge1 : (1 : ℚ) ≤ ((d.primeFactors.card + 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ d.primeFactors.card + 1 by omega)
        linarith
      -- Assemble sum over j ∈ range (a + 1)
      have hterm_le : ∀ j ∈ Finset.range (a + 1),
          (∑ y ∈ Fib.filter (fun y => (orderOf y).factorization 2 = j), w (orderOf y)) +
            (if j = a then (1 : ℚ) else if j = 1 then -1 else 0) ≤
          ∑ y ∈ Fib.filter (fun y => (orderOf y).factorization 2 = j), w (orderOf (f.symm y)) := by
        intro j hj
        have hja : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjeqa : j = a
        · subst hjeqa; rw [if_pos rfl]; exact hj_le_a
        · rw [if_neg hjeqa]
          by_cases hj1 : j = 1
          · subst hj1; rw [if_pos rfl]; linarith
          · rw [if_neg hj1, add_zero]
            by_cases hj0 : j = 0
            · subst hj0; exact Finset.sum_le_sum hj_le_0
            · exact Finset.sum_le_sum (hj_le_mid j (by omega) (by omega))
      have hsum_all := Finset.sum_le_sum hterm_le
      rw [Finset.sum_add_distrib] at hsum_all
      have hbal : ∑ j ∈ Finset.range (a + 1), (if j = a then (1 : ℚ) else if j = 1 then -1 else 0) = 0 := by
        have h1 : ∑ j ∈ Finset.range (a + 1), (if j = a then (1 : ℚ) else if j = 1 then -1 else 0) =
            (∑ j ∈ Finset.range (a + 1), if j = a then (1 : ℚ) else 0) +
              (∑ j ∈ Finset.range (a + 1), if j = 1 then (-1 : ℚ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with h1 h2
          · exfalso; omega
          · ring
          · ring
          · ring
        rw [h1, Finset.sum_ite_eq', Finset.sum_ite_eq',
          if_pos (Finset.mem_range.mpr (by omega)),
          if_pos (Finset.mem_range.mpr (by omega))]
        ring
      linarith
  exact_mod_cast hq

/-! ### Part 5: Case 3 (Klein four Sylow 2-subgroups) -/

private lemma klein_four_sq_eq_one {P : Type} [Group P] [Finite P]
    (hcard : Nat.card P = 4) (hnc : ¬ IsCyclic P) (x : P) : x ^ 2 = 1 := by
  have hdvd : orderOf x ∣ 4 := by
    rw [← hcard]
    exact orderOf_dvd_natCard x
  have hpos : 0 < orderOf x := orderOf_pos x
  have hne4 : orderOf x ≠ 4 := fun h4 =>
    hnc (isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨x, h4.trans hcard.symm⟩)
  have hor : orderOf x = 1 ∨ orderOf x = 2 := by
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf x <;> simp_all
  rcases hor with h1 | h2
  · have hx1 : x = 1 := orderOf_eq_one_iff.mp h1
    simp [hx1]
  · rw [← h2, pow_orderOf_eq_one]

private lemma klein_four_comm {P : Type} [Group P] [Finite P]
    (hcard : Nat.card P = 4) (hnc : ¬ IsCyclic P) (x y : P) : x * y = y * x := by
  have hinv : ∀ z : P, z⁻¹ = z := fun z =>
    inv_eq_of_mul_eq_one_right (by simpa [sq] using klein_four_sq_eq_one hcard hnc z)
  calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv y, hinv x]

private lemma sylow_card_of_mul {G : Type} [Group G] [Finite G] {p a m : ℕ} [hp : Fact p.Prime]
    (hcard : Nat.card G = p ^ a * m) (hpm : ¬ p ∣ m) (hm0 : 0 < m) (P : Sylow p G) :
    Nat.card P = p ^ a := by
  rw [P.card_eq_multiplicity, hcard,
    Nat.factorization_mul (pow_ne_zero a hp.out.ne_zero) hm0.ne', Finsupp.add_apply,
    hp.out.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]

private lemma klein_four_involutions_card {G : Type} [Group G] [Fintype G]
    {P : Subgroup G} (hcard : Nat.card P = 4) (hnc : ¬ IsCyclic P) :
    open scoped Classical in
    ((Finset.univ : Finset G).filter (fun s => s ∈ P ∧ orderOf s = 2)).card = 3 := by
  classical
  have hcard_P : ((Finset.univ : Finset G).filter (fun s => s ∈ P)).card = 4 := by
    have : ((Finset.univ : Finset G).filter (fun s => s ∈ P)).card = Fintype.card P := by
      rw [Fintype.card_subtype]
    rw [← Nat.card_eq_fintype_card, hcard] at this
    exact this
  have hfilt : (Finset.univ : Finset G).filter (fun s => s ∈ P ∧ orderOf s = 2) =
      ((Finset.univ : Finset G).filter (fun s => s ∈ P)).erase 1 := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hsP, hord⟩
      exact ⟨fun h1 => by rw [h1, orderOf_one] at hord; omega, hsP⟩
    · rintro ⟨hs1, hsP⟩
      refine ⟨hsP, ?_⟩
      have hsq : (⟨s, hsP⟩ : P) ^ 2 = 1 := klein_four_sq_eq_one hcard hnc ⟨s, hsP⟩
      have hsqG : s ^ 2 = 1 := by simpa using congrArg Subtype.val hsq
      have hdvd : orderOf s ∣ 2 := orderOf_dvd_of_pow_eq_one hsqG
      have hne1 : orderOf s ≠ 1 := mt orderOf_eq_one_iff.mp hs1
      have hpos : 0 < orderOf s := orderOf_pos s
      have hle : orderOf s ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.one_mem⟩),
    hcard_P]

private lemma card_conjClass_mul_centralizer {G : Type} [Group G] [Fintype G] (s : G) :
    open scoped Classical in
    ((Finset.univ : Finset G).image (fun g : G => g * s * g⁻¹)).card *
      Nat.card (Subgroup.centralizer ({s} : Set G)) = Nat.card G := by
  classical
  let f : G → G := fun g => g * s * g⁻¹
  have hfib : ∀ t ∈ (Finset.univ : Finset G).image f,
      ((Finset.univ : Finset G).filter (fun g => f g = t)).card =
        Nat.card (Subgroup.centralizer ({s} : Set G)) := by
    intro t ht
    obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp ht
    rw [Nat.card_eq_fintype_card]
    symm
    refine Finset.card_nbij (fun u : Subgroup.centralizer ({s} : Set G) => g0 * u.1) ?_ ?_ ?_
    · intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hu : s * u.1 = u.1 * s := u.2 s rfl
      dsimp only [f]
      calc g0 * u.1 * s * (g0 * u.1)⁻¹ = g0 * (u.1 * s) * u.1⁻¹ * g0⁻¹ := by group
        _ = g0 * (s * u.1) * u.1⁻¹ * g0⁻¹ := by rw [← hu]
        _ = g0 * s * g0⁻¹ := by group
    · intro u _ v _ huv
      exact Subtype.ext (mul_left_cancel huv)
    · intro g hg
      have hfg : g * s * g⁻¹ = g0 * s * g0⁻¹ := (Finset.mem_filter.mp (Finset.mem_coe.mp hg)).2
      have hmem : g0⁻¹ * g ∈ Subgroup.centralizer ({s} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have h1 := congrArg (fun w => g0⁻¹ * w * g) hfg
        simpa [mul_assoc] using h1.symm
      exact ⟨⟨g0⁻¹ * g, hmem⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by group⟩
  have hsum : ∑ t ∈ (Finset.univ : Finset G).image f,
      ((Finset.univ : Finset G).filter (fun g => f g = t)).card = (Finset.univ : Finset G).card :=
    (Finset.card_eq_sum_card_fiberwise (f := f) (fun g _ => Finset.mem_image_of_mem f (Finset.mem_univ g))).symm
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum

private lemma card_centralizer_conj_elem {G : Type} [Group G] [Finite G] (s g : G) :
    Nat.card (Subgroup.centralizer ({g * s * g⁻¹} : Set G)) =
      Nat.card (Subgroup.centralizer ({s} : Set G)) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨g⁻¹ * x.1 * g, by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have hc : (g * s * g⁻¹) * x.1 = x.1 * (g * s * g⁻¹) := x.2 _ rfl
        have := congrArg (fun w => g⁻¹ * w * g) hc
        simpa [mul_assoc] using this⟩
      invFun := fun x => ⟨g * x.1 * g⁻¹, by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        have hc : s * x.1 = x.1 * s := x.2 _ rfl
        have := congrArg (fun w => g * w * g⁻¹) hc
        simpa [mul_assoc] using this⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun x => Subtype.ext (by group) }

private lemma involution_sylow_le_centralizer {G : Type} [Group G] [Finite G]
    {m : ℕ} (hcard : Nat.card G = 4 * m) (hm : Odd m)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S) {s : G} (hs : orderOf s = 2) :
    ∃ P : Sylow 2 G, s ∈ P ∧ (P : Subgroup G) ≤ Subgroup.centralizer ({s} : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : IsPGroup 2 (Subgroup.zpowers s) :=
    IsPGroup.of_card (by rw [Nat.card_zpowers, hs, pow_one])
  obtain ⟨P, hP⟩ := h2.exists_le_sylow
  have hsP : s ∈ P := hP (Subgroup.mem_zpowers s)
  have hPcard : Nat.card P = 4 := by
    simpa using sylow_two_card (a := 2) (by simpa using hcard) hm P
  have hPnc : ¬ IsCyclic P := fun hc => by
    have hiso : P ≃* S := Sylow.equiv P S
    exact hSnc (isCyclic_of_surjective hiso.toMonoidHom hiso.surjective)
  refine ⟨P, hsP, ?_⟩
  intro x hxP
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  have := klein_four_comm hPcard hPnc ⟨s, hsP⟩ ⟨x, hxP⟩
  exact congrArg Subtype.val this

private lemma involution_centralizer_split {G : Type} [Group G] [Fintype G]
    {m : ℕ} (hcard : Nat.card G = 4 * m) (hm : Odd m)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S) {s : G} (hs : orderOf s = 2) :
    open scoped Classical in
    ∃ c : ℕ, Nat.card (Subgroup.centralizer ({s} : Set G)) = 4 * c ∧
      ((Finset.univ : Finset G).image (fun g : G => g * s * g⁻¹)).card * c = m ∧
      Odd c ∧ Odd ((Finset.univ : Finset G).image (fun g : G => g * s * g⁻¹)).card := by
  classical
  obtain ⟨P, _, hPle⟩ := involution_sylow_le_centralizer hcard hm S hSnc hs
  have hPcard : Nat.card P = 4 := by
    simpa using sylow_two_card (a := 2) (by simpa using hcard) hm P
  have h4dvd : 4 ∣ Nat.card (Subgroup.centralizer ({s} : Set G)) := by
    rw [← hPcard, ← card_subgroupOf_eq_of_le hPle]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨c, hc⟩ := h4dvd
  have hmul := card_conjClass_mul_centralizer s
  rw [hc, hcard] at hmul
  have hqc : ((Finset.univ : Finset G).image (fun g : G => g * s * g⁻¹)).card * c = m := by
    have : 4 * (((Finset.univ : Finset G).image (fun g : G => g * s * g⁻¹)).card * c) = 4 * m := by
      linarith
    omega
  refine ⟨c, hc, hqc, ?_, ?_⟩
  · exact hm.of_dvd_nat ⟨_, by linarith⟩
  · exact hm.of_dvd_nat ⟨_, hqc.symm⟩

private lemma involution_even_edges_ge {G : Type} [Group G] [Fintype G]
    (h1 : H1) (h2 : H2) {s : G} (hs : orderOf s = 2)
    {c : ℕ} (hCcard : Nat.card (Subgroup.centralizer ({s} : Set G)) = 4 * c) (hc : Odd c) :
    open scoped Classical in
    ∑ d ∈ c.divisors, (d.primeFactors.card + 1) ≤
      ∑ L ∈ (Finset.univ : Finset (Subgroup G)).filter
        (fun L : Subgroup G => IsCyclic ↥L ∧ ¬ Odd (Nat.card ↥L) ∧ s ∈ L),
        (Nat.card ↥L).primeFactors.card := by
  classical
  have hF := odd_cyclic_F_ge_F h1 h2 (Subgroup.centralizer ({s} : Set G)) (b := 2)
    (by simpa using hCcard) hc
  refine hF.trans ?_
  let Qs : Subgroup G := Subgroup.zpowers s
  have hQcyc : IsCyclic Qs := Subgroup.isCyclic_zpowers s
  have hQcard : Nat.card Qs = 2 ^ 1 := by rw [Nat.card_zpowers, hs, pow_one]
  have hcent_eq : Subgroup.centralizer (Qs : Set G) = Subgroup.centralizer ({s} : Set G) := by
    ext x
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · intro h y hy; rw [hy]; exact h s (Subgroup.mem_zpowers s)
    · intro h y hy
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact (Commute.zpow_left (h s rfl) k).eq
  let Dom := (Finset.univ : Finset (Subgroup (Subgroup.centralizer ({s} : Set G)))).filter
    (fun H : Subgroup (Subgroup.centralizer ({s} : Set G)) => IsCyclic ↥H ∧ Odd (Nat.card ↥H))
  let Tgt := (Finset.univ : Finset (Subgroup G)).filter
    (fun L : Subgroup G => IsCyclic ↥L ∧ ¬ Odd (Nat.card ↥L) ∧ s ∈ L)
  let fH : Subgroup (Subgroup.centralizer ({s} : Set G)) → Subgroup G :=
    fun H => Qs ⊔ H.map (Subgroup.centralizer ({s} : Set G)).subtype
  have hmap_card : ∀ H : Subgroup (Subgroup.centralizer ({s} : Set G)),
      Nat.card (H.map (Subgroup.centralizer ({s} : Set G)).subtype) = Nat.card H := fun H =>
    Nat.card_congr
      (Subgroup.equivMapOfInjective H (Subgroup.centralizer ({s} : Set G)).subtype Subtype.val_injective).symm
  have hmap_cyc : ∀ H : Subgroup (Subgroup.centralizer ({s} : Set G)), IsCyclic H →
      IsCyclic (H.map (Subgroup.centralizer ({s} : Set G)).subtype) := fun H hH => by
    have : IsCyclic H := hH
    exact isCyclic_of_surjective
      (Subgroup.equivMapOfInjective H (Subgroup.centralizer ({s} : Set G)).subtype Subtype.val_injective).toMonoidHom
      (Subgroup.equivMapOfInjective H (Subgroup.centralizer ({s} : Set G)).subtype Subtype.val_injective).surjective
  have hmem : ∀ H ∈ Dom, fH H ∈ Tgt := by
    intro H hH
    obtain ⟨_, hHcyc, hHodd⟩ := Finset.mem_filter.mp hH
    have hH'le : H.map (Subgroup.centralizer ({s} : Set G)).subtype ≤ Subgroup.centralizer (Qs : Set G) := by
      rw [hcent_eq]; rintro x ⟨y, _, rfl⟩; exact y.2
    obtain ⟨hLcyc, hLcard⟩ := sup_cyclic_two_pow_odd hQcyc (hmap_cyc H hHcyc) hQcard
      (by rw [hmap_card]; exact hHodd) hH'le
    rw [hmap_card] at hLcard
    have hLnotodd : ¬ Odd (Nat.card (fH H)) := by
      rw [hLcard]
      exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_mul_right 2 _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc, hLnotodd,
      Subgroup.mem_sup_left (Subgroup.mem_zpowers s)⟩
  have hinj : Set.InjOn fH (Dom : Set _) := by
    intro H₁ hH₁ H₂ hH₂ heq
    obtain ⟨_, h1cyc, h1odd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH₁)
    obtain ⟨_, h2cyc, h2odd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH₂)
    have h1'le : H₁.map (Subgroup.centralizer ({s} : Set G)).subtype ≤ Subgroup.centralizer (Qs : Set G) := by
      rw [hcent_eq]; rintro x ⟨y, _, rfl⟩; exact y.2
    have h2'le : H₂.map (Subgroup.centralizer ({s} : Set G)).subtype ≤ Subgroup.centralizer (Qs : Set G) := by
      rw [hcent_eq]; rintro x ⟨y, _, rfl⟩; exact y.2
    obtain ⟨hL1cyc, hL1card⟩ := sup_cyclic_two_pow_odd hQcyc (hmap_cyc H₁ h1cyc) hQcard
      (by rw [hmap_card]; exact h1odd) h1'le
    obtain ⟨_, hL2card⟩ := sup_cyclic_two_pow_odd hQcyc (hmap_cyc H₂ h2cyc) hQcard
      (by rw [hmap_card]; exact h2odd) h2'le
    have hcards : Nat.card (H₁.map (Subgroup.centralizer ({s} : Set G)).subtype) =
        Nat.card (H₂.map (Subgroup.centralizer ({s} : Set G)).subtype) := by
      have hc := congrArg (fun L : Subgroup G => Nat.card ↥L) heq
      rw [hL1card, hL2card] at hc
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 1) hc
    have heq' : Qs ⊔ H₁.map (Subgroup.centralizer ({s} : Set G)).subtype =
        Qs ⊔ H₂.map (Subgroup.centralizer ({s} : Set G)).subtype := heq
    have hmap_eq : H₁.map (Subgroup.centralizer ({s} : Set G)).subtype =
        H₂.map (Subgroup.centralizer ({s} : Set G)).subtype :=
      subgroup_card_eq_imp_eq_of_isCyclic hL1cyc le_sup_right (le_sup_right.trans heq'.symm.le) hcards
    exact Subgroup.map_injective (Subgroup.centralizer ({s} : Set G)).subtype_injective hmap_eq
  have hval : ∀ H ∈ Dom,
      ((Nat.card ↥H).primeFactors.card + 1) = (Nat.card ↥(fH H)).primeFactors.card := by
    intro H hH
    obtain ⟨_, hHcyc, hHodd⟩ := Finset.mem_filter.mp hH
    have hH'le : H.map (Subgroup.centralizer ({s} : Set G)).subtype ≤ Subgroup.centralizer (Qs : Set G) := by
      rw [hcent_eq]; rintro x ⟨y, _, rfl⟩; exact y.2
    obtain ⟨_, hLcard⟩ := sup_cyclic_two_pow_odd hQcyc (hmap_cyc H hHcyc) hQcard
      (by rw [hmap_card]; exact hHodd) hH'le
    rw [hmap_card] at hLcard
    have h2H : ¬ 2 ∣ Nat.card H := fun h => (Nat.not_even_iff_odd.mpr hHodd) (even_iff_two_dvd.mpr h)
    rw [hLcard, primeFactors_prime_pow_mul_card Nat.prime_two h2H Nat.card_pos, if_neg (by decide)]
  calc ∑ H ∈ Dom, ((Nat.card ↥H).primeFactors.card + 1)
      = ∑ H ∈ Dom, (Nat.card ↥(fH H)).primeFactors.card := Finset.sum_congr rfl hval
    _ = ∑ L ∈ Dom.image fH, (Nat.card ↥L).primeFactors.card :=
        (Finset.sum_image (f := fun L : Subgroup G => (Nat.card ↥L).primeFactors.card)
          (fun a ha b hb h => hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)).symm
    _ ≤ ∑ L ∈ Tgt, (Nat.card ↥L).primeFactors.card :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)

private lemma unique_involution_in_cyclic {G : Type} [Group G] [Finite G]
    {L : Subgroup G} (hL : IsCyclic L) {s t : G} (hs : orderOf s = 2) (ht : orderOf t = 2)
    (hsL : s ∈ L) (htL : t ∈ L) : s = t := by
  have hz_eq : Subgroup.zpowers s = Subgroup.zpowers t :=
    subgroup_card_eq_imp_eq_of_isCyclic hL (Subgroup.zpowers_le.mpr hsL) (Subgroup.zpowers_le.mpr htL)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hs, ht])
  have hs_mem : s ∈ Subgroup.zpowers t := by rw [← hz_eq]; exact Subgroup.mem_zpowers s
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hs_mem
  have hkt : t ^ (k % (2 : ℤ)) = t ^ k := by
    have htZ : (orderOf t : ℤ) = 2 := by exact_mod_cast ht
    rw [← htZ, zpow_mod_orderOf]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0, zpow_zero] at hkt
    rw [← hkt] at hk
    rw [← hk, orderOf_one] at hs
    omega
  · rw [h1, zpow_one] at hkt
    exact hk.symm.trans hkt.symm

private lemma class_even_edges_ge {G : Type} [Group G] [Fintype G]
    (h1 : H1) (h2 : H2) {s : G} (hs : orderOf s = 2)
    {c : ℕ} (hCcard : Nat.card (Subgroup.centralizer ({s} : Set G)) = 4 * c) (hc : Odd c) :
    open scoped Classical in
    ((Finset.univ : Finset G).image (fun g : G => g * s * g⁻¹)).card *
        (∑ d ∈ c.divisors, (d.primeFactors.card + 1)) ≤
      ∑ L ∈ ((Finset.univ : Finset G).image (fun g : G => g * s * g⁻¹)).biUnion
          (fun t => (Finset.univ : Finset (Subgroup G)).filter
            (fun L : Subgroup G => IsCyclic ↥L ∧ ¬ Odd (Nat.card ↥L) ∧ t ∈ L)),
        (Nat.card ↥L).primeFactors.card := by
  classical
  let Cl := (Finset.univ : Finset G).image (fun g : G => g * s * g⁻¹)
  have hdisj : (Cl : Set G).PairwiseDisjoint (fun t =>
      (Finset.univ : Finset (Subgroup G)).filter
        (fun L : Subgroup G => IsCyclic ↥L ∧ ¬ Odd (Nat.card ↥L) ∧ t ∈ L)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    obtain ⟨_, hLcyc, _, ht1L⟩ := Finset.mem_filter.mp hL1
    obtain ⟨_, _, _, ht2L⟩ := Finset.mem_filter.mp hL2
    obtain ⟨g1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨g2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₂)
    have ho1 : orderOf (g1 * s * g1⁻¹) = 2 := by simpa [MulAut.conj_apply] using (MulAut.conj g1).orderOf_eq s |>.trans hs
    have ho2 : orderOf (g2 * s * g2⁻¹) = 2 := by simpa [MulAut.conj_apply] using (MulAut.conj g2).orderOf_eq s |>.trans hs
    exact hne (unique_involution_in_cyclic hLcyc ho1 ho2 ht1L ht2L)
  rw [Finset.sum_biUnion hdisj]
  calc Cl.card * (∑ d ∈ c.divisors, (d.primeFactors.card + 1))
      = ∑ _t ∈ Cl, (∑ d ∈ c.divisors, (d.primeFactors.card + 1)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ t ∈ Cl, ∑ L ∈ (Finset.univ : Finset (Subgroup G)).filter
          (fun L : Subgroup G => IsCyclic ↥L ∧ ¬ Odd (Nat.card ↥L) ∧ t ∈ L),
          (Nat.card ↥L).primeFactors.card := by
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ht
        have hot : orderOf (g * s * g⁻¹) = 2 := by
          simpa [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq s |>.trans hs
        have hCt : Nat.card (Subgroup.centralizer ({g * s * g⁻¹} : Set G)) = 4 * c := by
          rw [card_centralizer_conj_elem s g, hCcard]
        exact involution_even_edges_ge h1 h2 hot hCt hc

private lemma klein_four_q5_impossible {G : Type} [Group G] [Fintype G]
    {m : ℕ} (hcard : Nat.card G = 4 * m) (hm : Odd m)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S)
    (hsingle : ∀ s t : G, orderOf s = 2 → orderOf t = 2 → ∃ g : G, g * s * g⁻¹ = t)
    (hq5 : open scoped Classical in ((Finset.univ : Finset G).filter (fun x => orderOf x = 2)).card = 5) :
    False := by
  classical
  have hScard : Nat.card S = 4 := by simpa using sylow_two_card (a := 2) (by simpa using hcard) hm S
  let I : Finset G := Finset.univ.filter (fun x => orderOf x = 2)
  let I_in : Finset G := Finset.univ.filter (fun x => x ∈ (S : Subgroup G) ∧ orderOf x = 2)
  let I_out : Finset G := I.filter (fun x => x ∉ (S : Subgroup G))
  have hI_in_card : I_in.card = 3 := klein_four_involutions_card hScard hSnc
  have hI_in_sub : I_in ⊆ I := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩
  have hI_out_eq : I_out = I \ I_in := by
    ext x
    simp only [I_out, I_in, I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    tauto
  have hI_out_card : I_out.card = 2 := by
    rw [hI_out_eq, Finset.card_sdiff_of_subset hI_in_sub, hq5, hI_in_card]
  have hconj_out : ∀ (u : S) (t : I_out), u.1 * t.1 * u.1⁻¹ ∈ I_out := by
    intro u t
    obtain ⟨htI, htnotS⟩ := Finset.mem_filter.mp t.2
    have hot : orderOf t.1 = 2 := (Finset.mem_filter.mp htI).2
    have hconj_ord : orderOf (u.1 * t.1 * u.1⁻¹) = 2 := by
      simpa [MulAut.conj_apply] using (MulAut.conj u.1).orderOf_eq t.1 |>.trans hot
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconj_ord⟩, ?_⟩
    intro hmem
    apply htnotS
    have : t.1 = u.1⁻¹ * (u.1 * t.1 * u.1⁻¹) * u.1 := by group
    rw [this]
    exact (S : Subgroup G).mul_mem ((S : Subgroup G).mul_mem ((S : Subgroup G).inv_mem u.2) hmem) u.2
  let φ : S →* Equiv.Perm I_out :=
    { toFun := fun u =>
        { toFun := fun t => ⟨u.1 * t.1 * u.1⁻¹, hconj_out u t⟩
          invFun := fun t => ⟨u.1⁻¹ * t.1 * u.1, by simpa using hconj_out u⁻¹ t⟩
          left_inv := fun t => Subtype.ext (by group)
          right_inv := fun t => Subtype.ext (by group) }
      map_one' := by ext t; simp
      map_mul' := fun u v => by ext t; simp [mul_assoc] }
  have hcard_lt : Fintype.card (Equiv.Perm I_out) < Fintype.card S := by
    rw [Fintype.card_perm, Fintype.card_coe, hI_out_card, ← Nat.card_eq_fintype_card, hScard]
    decide
  obtain ⟨u, v, huv, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
  let x : S := u * v⁻¹
  have hxne1 : x ≠ 1 := fun h => huv (mul_inv_eq_one.mp h)
  have hφx : φ x = 1 := by rw [map_mul, map_inv, hφeq, mul_inv_cancel]
  have hox : orderOf x.1 = 2 := by
    have hsq := klein_four_sq_eq_one hScard hSnc x
    have hsqG : x.1 ^ 2 = 1 := by simpa using congrArg Subtype.val hsq
    have hdvd : orderOf x.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hsqG
    have hne1 : orderOf x.1 ≠ 1 := fun h => hxne1 (Subtype.ext (orderOf_eq_one_iff.mp h))
    have hpos : 0 < orderOf x.1 := orderOf_pos x.1
    have hle : orderOf x.1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hx_comm_I : ∀ t ∈ I, x.1 * t = t * x.1 := by
    intro t ht
    by_cases htS : t ∈ (S : Subgroup G)
    · exact congrArg Subtype.val (klein_four_comm hScard hSnc x ⟨t, htS⟩)
    · have ht_out : t ∈ I_out := Finset.mem_filter.mpr ⟨ht, htS⟩
      have hfix : (φ x ⟨t, ht_out⟩).1 = t := by rw [hφx]; rfl
      change x.1 * t * x.1⁻¹ = t at hfix
      have := congrArg (· * x.1) hfix
      simpa [mul_assoc] using this
  have hI_comm : ∀ s ∈ I, ∀ t ∈ I, s * t = t * s := by
    intro s hs t ht
    obtain ⟨g, rfl⟩ := hsingle x.1 s hox (Finset.mem_filter.mp hs).2
    have hgt : g⁻¹ * t * g ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [MulAut.conj_apply] using
        (MulAut.conj g⁻¹).orderOf_eq t |>.trans (Finset.mem_filter.mp ht).2
    have hc := hx_comm_I (g⁻¹ * t * g) hgt
    have := congrArg (fun w => g * w * g⁻¹) hc
    simpa [mul_assoc] using this
  let A : Subgroup G := Subgroup.closure (I : Set G)
  have hA_comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
    intro a ha
    refine Subgroup.closure_induction (p := fun a _ => ∀ b ∈ A, a * b = b * a)
      ?_ ?_ ?_ ?_ ha
    · intro s hs b hb
      refine Subgroup.closure_induction (p := fun b _ => s * b = b * s)
        ?_ ?_ ?_ ?_ hb
      · intro t ht; exact hI_comm s (Finset.mem_coe.mp hs) t (Finset.mem_coe.mp ht)
      · simp
      · intro x y _ _ hx hy; rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
      · intro x _ hx; exact (Commute.inv_right hx).eq
    · intro b _; simp
    · intro x y _ _ hx hy b hb; rw [mul_assoc, hy b hb, ← mul_assoc, hx b hb, mul_assoc]
    · intro x _ hx b hb; exact (Commute.inv_left (hx b hb)).eq
  have hA_sq : ∀ a ∈ A, a ^ 2 = 1 := by
    intro a ha
    refine Subgroup.closure_induction (p := fun a _ => a ^ 2 = 1) ?_ ?_ ?_ ?_ ha
    · intro s hs
      have hs2 : orderOf s = 2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
      rw [← hs2, pow_orderOf_eq_one]
    · simp
    · intro x y hx hy hx2 hy2
      have hxy : Commute x y := hA_comm x hx y hy
      rw [hxy.mul_pow, hx2, hy2, mul_one]
    · intro x _ hx2
      rw [inv_pow, hx2, inv_one]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA2 : IsPGroup 2 A := by
    rw [IsPGroup.iff_orderOf]
    intro a
    have hsq : a.1 ^ 2 = 1 := hA_sq a.1 a.2
    have hdvd : orderOf a ∣ 2 := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_dvd_of_pow_eq_one hsq
    have hpos : 0 < orderOf a := orderOf_pos a
    have hle : orderOf a ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf a
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  obtain ⟨S', hAS'⟩ := hA2.exists_le_sylow
  have hA_le4 : Nat.card A ≤ 4 := by
    have hS'card : Nat.card S' = 4 := by simpa using sylow_two_card (a := 2) (by simpa using hcard) hm S'
    rw [← hS'card]
    have hdvd : Nat.card A ∣ Nat.card S' := by
      rw [← card_subgroupOf_eq_of_le hAS']
      exact Subgroup.card_subgroup_dvd_card _
    exact Nat.le_of_dvd (by omega) hdvd
  have hsub_A : insert (1 : G) I ⊆ (Finset.univ : Finset G).filter (fun x => x ∈ A) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxI
    · exact A.one_mem
    · exact Subgroup.subset_closure (Finset.mem_coe.mpr hxI)
  have h1notI : (1 : G) ∉ I := fun h => by
    have := (Finset.mem_filter.mp h).2
    rw [orderOf_one] at this; omega
  have hA_ge6 : 6 ≤ Nat.card A := by
    have hcard_filt : ((Finset.univ : Finset G).filter (fun x => x ∈ A)).card = Nat.card A := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hcard_filt]
    have hle := Finset.card_le_card hsub_A
    rw [Finset.card_insert_of_notMem h1notI, hq5] at hle
    exact hle
  omega

private lemma klein_four_q9_c1_impossible {G : Type} [Group G] [Fintype G]
    (hcard : Nat.card G = 36) (S : Sylow 2 G) (hSnc : ¬ IsCyclic S)
    (hsingle : ∀ s t : G, orderOf s = 2 → orderOf t = 2 → ∃ g : G, g * s * g⁻¹ = t)
    (hcent4 : ∀ s : G, orderOf s = 2 → Nat.card (Subgroup.centralizer ({s} : Set G)) = 4) :
    False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4m : Nat.card G = 4 * 9 := by rw [hcard]
  have hm9 : Odd (9 : ℕ) := by decide
  have hScard : Nat.card S = 4 := by simpa using sylow_two_card (a := 2) (by simpa using h4m) hm9 S
  have hcent_eq_P : ∀ (P : Sylow 2 G) (s : G), s ∈ P → orderOf s = 2 →
      Subgroup.centralizer ({s} : Set G) = P := by
    intro P s hsP hos
    have hPcard : Nat.card P = 4 := by simpa using sylow_two_card (a := 2) (by simpa using h4m) hm9 P
    have hPnc : ¬ IsCyclic P := fun hc => by
      have hiso : P ≃* S := Sylow.equiv P S
      exact hSnc (isCyclic_of_surjective hiso.toMonoidHom hiso.surjective)
    have hPle : (P : Subgroup G) ≤ Subgroup.centralizer ({s} : Set G) := by
      intro x hxP
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact congrArg Subtype.val (klein_four_comm hPcard hPnc ⟨s, hsP⟩ ⟨x, hxP⟩)
    apply le_antisymm _ hPle
    have hsub : (P : Subgroup G).subgroupOf (Subgroup.centralizer ({s} : Set G)) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [card_subgroupOf_eq_of_le hPle, hPcard, hcent4 s hos])
    intro x hx
    have : (⟨x, hx⟩ : Subgroup.centralizer ({s} : Set G)) ∈
        (P : Subgroup G).subgroupOf (Subgroup.centralizer ({s} : Set G)) := by rw [hsub]; trivial
    exact this
  -- Normalizer of S acts transitively on the 3 involutions of S with kernel S
  let I_S : Finset G := Finset.univ.filter (fun s => s ∈ (S : Subgroup G) ∧ orderOf s = 2)
  have hIS_card : I_S.card = 3 := klein_four_involutions_card hScard hSnc
  have hIS_ne : I_S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s0, hs0⟩ := hIS_ne
  obtain ⟨hs0S, hos0⟩ := (Finset.mem_filter.mp hs0).2
  let N := Subgroup.normalizer ((S : Subgroup G) : Set G)
  have hconj_IS : ∀ (u : N) (t : I_S), u.1 * t.1 * u.1⁻¹ ∈ I_S := by
    intro u t
    obtain ⟨htS, hot⟩ := (Finset.mem_filter.mp t.2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Subgroup.mem_normalizer_iff.mp u.2 t.1).mp htS, ?_⟩
    simpa [MulAut.conj_apply] using (MulAut.conj u.1).orderOf_eq t.1 |>.trans hot
  let ψ : N →* Equiv.Perm I_S :=
    { toFun := fun u =>
        { toFun := fun t => ⟨u.1 * t.1 * u.1⁻¹, hconj_IS u t⟩
          invFun := fun t => ⟨u.1⁻¹ * t.1 * u.1, by simpa using hconj_IS u⁻¹ t⟩
          left_inv := fun t => Subtype.ext (by group)
          right_inv := fun t => Subtype.ext (by group) }
      map_one' := by ext t; simp
      map_mul' := fun u v => by ext t; simp [mul_assoc] }
  have hS_le_N : (S : Subgroup G) ≤ N := Subgroup.le_normalizer
  have hker_eq : Nat.card ψ.ker = 4 := by
    have hsub : ψ.ker = (S : Subgroup G).subgroupOf N := by
      ext u
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      constructor
      · intro hu
        have hfix : (ψ u ⟨s0, hs0⟩).1 = s0 := by rw [hu]; rfl
        change u.1 * s0 * u.1⁻¹ = s0 at hfix
        have hu_cent : u.1 ∈ Subgroup.centralizer ({s0} : Set G) := by
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          rw [Set.mem_singleton_iff.mp hy]
          have := congrArg (· * u.1) hfix
          simpa [mul_assoc] using this.symm
        rwa [hcent_eq_P S s0 hs0S hos0] at hu_cent
      · intro huS
        ext t
        have htS : t.1 ∈ (S : Subgroup G) := (Finset.mem_filter.mp t.2).2.1
        have hcomm : u.1 * t.1 = t.1 * u.1 := congrArg Subtype.val (klein_four_comm hScard hSnc ⟨u.1, huS⟩ ⟨t.1, htS⟩)
        change u.1 * t.1 * u.1⁻¹ = t.1
        rw [hcomm, mul_inv_cancel_right]
    rw [hsub, card_subgroupOf_eq_of_le hS_le_N, hScard]
  have htrans : ∀ t : I_S, ∃ u : N, ψ u ⟨s0, hs0⟩ = t := by
    intro t
    obtain ⟨htS, hot⟩ := (Finset.mem_filter.mp t.2).2
    obtain ⟨g, hg⟩ := hsingle s0 t.1 hos0 hot
    have hgN : g ∈ N := by
      have hgS_le : ((g • S : Sylow 2 G) : Subgroup G) ≤ Subgroup.centralizer ({t.1} : Set G) := by
        intro x hx
        have hmem : g⁻¹ * x * g ∈ (S : Subgroup G) := by
          change x ∈ ((g • S : Sylow 2 G) : Set G) at hx
          rw [Sylow.coe_smul, Set.mem_smul_set] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          change g⁻¹ * (g * y * g⁻¹) * g ∈ (S : Subgroup G)
          have heq : g⁻¹ * (g * y * g⁻¹) * g = y := by group
          rw [heq]
          exact hy
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy, ← hg]
        have hcomm : s0 * (g⁻¹ * x * g) = (g⁻¹ * x * g) * s0 :=
          congrArg Subtype.val (klein_four_comm hScard hSnc ⟨s0, hs0S⟩ ⟨g⁻¹ * x * g, hmem⟩)
        have := congrArg (fun w => g * w * g⁻¹) hcomm
        simpa [mul_assoc] using this
      rw [hcent_eq_P S t.1 htS hot] at hgS_le
      have hge : g • S = S := by
        apply Sylow.ext
        have hgScard : Nat.card (g • S : Sylow 2 G) = 4 := by
          simpa using sylow_two_card (a := 2) (by simpa using h4m) hm9 (g • S)
        have htop : ((g • S : Sylow 2 G) : Subgroup G).subgroupOf S = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [card_subgroupOf_eq_of_le hgS_le, hgScard, hScard])
        apply le_antisymm hgS_le
        intro x hx
        have : (⟨x, hx⟩ : S) ∈ ((g • S : Sylow 2 G) : Subgroup G).subgroupOf S := by rw [htop]; trivial
        exact this
      exact Sylow.smul_eq_iff_mem_normalizer.mp hge
    exact ⟨⟨g, hgN⟩, Subtype.ext hg⟩
  have h3_dvd_rng : 3 ∣ Nat.card ψ.range := by
    have hfib : ∀ t : I_S,
        ((Finset.univ : Finset ψ.range).filter (fun σ => σ.1 ⟨s0, hs0⟩ = t)).card =
          ((Finset.univ : Finset ψ.range).filter (fun σ => σ.1 ⟨s0, hs0⟩ = ⟨s0, hs0⟩)).card := by
      intro t
      obtain ⟨u, hu⟩ := htrans t
      let σ0 : ψ.range := ⟨ψ u, ⟨u, rfl⟩⟩
      symm
      refine Finset.card_nbij (fun τ : ψ.range => σ0 * τ) ?_ ?_ ?_
      · intro τ hτ
        have hfix : τ.1 ⟨s0, hs0⟩ = ⟨s0, hs0⟩ := (Finset.mem_filter.mp hτ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change σ0.1 (τ.1 ⟨s0, hs0⟩) = t
        rw [hfix]
        exact hu
      · intro a _ b _ hab
        exact mul_left_cancel hab
      · intro τ hτ
        have hτt : τ.1 ⟨s0, hs0⟩ = t := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
        refine ⟨σ0⁻¹ * τ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), by group⟩
        change σ0.1⁻¹ (τ.1 ⟨s0, hs0⟩) = ⟨s0, hs0⟩
        rw [hτt, ← hu]
        exact Equiv.symm_apply_apply _ _
    have hsum : ∑ t : I_S, ((Finset.univ : Finset ψ.range).filter (fun σ => σ.1 ⟨s0, hs0⟩ = t)).card =
        (Finset.univ : Finset ψ.range).card :=
      (Finset.card_eq_sum_card_fiberwise (f := fun σ : ψ.range => σ.1 ⟨s0, hs0⟩)
        (fun _ _ => Finset.mem_univ _)).symm
    rw [Finset.sum_congr rfl (fun t _ => hfib t), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, hIS_card, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum
    exact ⟨_, hsum.symm⟩
  have hlag : Nat.card N = Nat.card ψ.range * 4 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
    have h2 : Nat.card (N ⧸ ψ.ker) = Nat.card ψ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [h2, hker_eq] at h1
    exact h1
  have hrng_dvd6 : Nat.card ψ.range ∣ 6 := by
    have h1 := Subgroup.card_subgroup_dvd_card ψ.range
    rw [Nat.card_eq_fintype_card (α := Equiv.Perm I_S), Fintype.card_perm, Fintype.card_coe, hIS_card] at h1
    exact h1
  have hrng_dvd9 : Nat.card ψ.range ∣ 9 := by
    have hNdvd : Nat.card N ∣ 36 := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card N
    rw [hlag] at hNdvd
    obtain ⟨k, hk⟩ := hNdvd
    exact ⟨k, by linarith⟩
  have hrng_eq3 : Nat.card ψ.range = 3 := by
    have hle : Nat.card ψ.range ≤ 6 := Nat.le_of_dvd (by decide) hrng_dvd6
    have hpos : 0 < Nat.card ψ.range := Nat.card_pos
    interval_cases h : Nat.card ψ.range <;> simp_all
  have hN12 : Nat.card N = 12 := by rw [hlag, hrng_eq3]
  -- Number of Sylow 2-subgroups is 3
  have hn2_eq3 : Fintype.card (Sylow 2 G) = 3 := by
    have hmul := card_conjugates_eq_index_normalizer (S : Subgroup G)
    rw [hN12, hcard] at hmul
    have himg3 : ((Finset.univ : Finset G).image (fun g : G => (S : Subgroup G).map (MulAut.conj g).toMonoidHom)).card = 3 := by
      omega
    rw [← himg3]
    refine Finset.card_nbij (fun Q : Sylow 2 G => (Q : Subgroup G)) ?_ ?_ ?_
    · intro Q _
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S Q
      refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
      ext x
      change x ∈ ((g • S : Sylow 2 G) : Set G) ↔ x ∈ (S : Subgroup G).map (MulAut.conj g).toMonoidHom
      rw [Sylow.coe_smul, Set.mem_smul_set, Subgroup.mem_map]
      simp [MulAut.conj_apply]
      rfl
    · intro P _ Q _ hPQ
      exact Sylow.ext hPQ
    · intro H hH
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hH)
      refine ⟨g • S, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      ext x
      change x ∈ ((g • S : Sylow 2 G) : Set G) ↔ x ∈ (S : Subgroup G).map (MulAut.conj g).toMonoidHom
      rw [Sylow.coe_smul, Set.mem_smul_set, Subgroup.mem_map]
      simp [MulAut.conj_apply]
      rfl
  -- S acts on Sylow 2 G \ {S} (size 2), so some involution x ∈ S normalizes every Sylow 2-subgroup Q
  let Other : Finset (Sylow 2 G) := Finset.univ.erase S
  have hOther_card : Other.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ S), Finset.card_univ, hn2_eq3]
  have hsmul_other : ∀ (u : S) (Q : Other), u.1 • Q.1 ∈ Other := by
    intro u Q
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hfixS : u.1 • S = S := Sylow.smul_eq_iff_mem_normalizer.mpr (hS_le_N u.2)
    have hQS : Q.1 = S := smul_left_cancel u.1 (heq.trans hfixS.symm)
    exact (Finset.mem_erase.mp Q.2).1 hQS
  let ρ : S →* Equiv.Perm Other :=
    { toFun := fun u =>
        { toFun := fun Q => ⟨u.1 • Q.1, hsmul_other u Q⟩
          invFun := fun Q => ⟨u.1⁻¹ • Q.1, by simpa using hsmul_other u⁻¹ Q⟩
          left_inv := fun Q => Subtype.ext (inv_smul_smul u.1 Q.1)
          right_inv := fun Q => Subtype.ext (smul_inv_smul u.1 Q.1) }
      map_one' := by ext Q; simp
      map_mul' := fun u v => by ext Q; simp [mul_smul] }
  have hcard_lt : Fintype.card (Equiv.Perm Other) < Fintype.card S := by
    rw [Fintype.card_perm, Fintype.card_coe, hOther_card, ← Nat.card_eq_fintype_card, hScard]
    decide
  obtain ⟨u, v, huv, hρeq⟩ := Fintype.exists_ne_map_eq_of_card_lt ρ hcard_lt
  let x : S := u * v⁻¹
  have hxne1 : x ≠ 1 := fun h => huv (mul_inv_eq_one.mp h)
  have hρx : ρ x = 1 := by rw [map_mul, map_inv, hρeq, mul_inv_cancel]
  have hox : orderOf x.1 = 2 := by
    have hsq := klein_four_sq_eq_one hScard hSnc x
    have hsqG : x.1 ^ 2 = 1 := by simpa using congrArg Subtype.val hsq
    have hdvd : orderOf x.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hsqG
    have hne1 : orderOf x.1 ≠ 1 := fun h => hxne1 (Subtype.ext (orderOf_eq_one_iff.mp h))
    have hpos : 0 < orderOf x.1 := orderOf_pos x.1
    have hle : orderOf x.1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp (by omega : 0 < Other.card)
  have hQneS : Q ≠ S := (Finset.mem_erase.mp hQ).1
  have hxQ_fix : x.1 • Q = Q := by
    have := congrArg (fun τ : Equiv.Perm Other => (τ ⟨Q, hQ⟩).1) hρx
    simpa [ρ] using this
  have hxNQ : x.1 ∈ Subgroup.normalizer ((Q : Subgroup G) : Set G) :=
    Sylow.smul_eq_iff_mem_normalizer.mp hxQ_fix
  -- |normalizer Q| = 12 since Q is conjugate to S, so in N_Q / Q (order 3), x has order dividing gcd(2,3) = 1
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S Q
  have hNQ12 : Nat.card (Subgroup.normalizer (((g • S : Sylow 2 G) : Subgroup G) : Set G)) = 12 := by
    have h1 := card_conjugates_eq_index_normalizer ((g • S : Sylow 2 G) : Subgroup G)
    have himg_eq : ((Finset.univ : Finset G).image
        (fun h : G => ((g • S : Sylow 2 G) : Subgroup G).map (MulAut.conj h).toMonoidHom)) =
        ((Finset.univ : Finset G).image (fun h : G => (S : Subgroup G).map (MulAut.conj h).toMonoidHom)) := by
      have hgS_map : ((g • S : Sylow 2 G) : Subgroup G) = (S : Subgroup G).map (MulAut.conj g).toMonoidHom := by
        ext y
        change y ∈ ((g • S : Sylow 2 G) : Set G) ↔ y ∈ (S : Subgroup G).map (MulAut.conj g).toMonoidHom
        rw [Sylow.coe_smul, Set.mem_smul_set, Subgroup.mem_map]
        simp [MulAut.conj_apply]
        rfl
      rw [hgS_map]
      ext H
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, rfl⟩
        refine ⟨h * g, ?_⟩
        ext y
        simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨g * z * g⁻¹, ⟨z, hz, rfl⟩, by group⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by group⟩
      · rintro ⟨h, rfl⟩
        refine ⟨h * g⁻¹, ?_⟩
        ext y
        simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by group⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨g * z * g⁻¹, ⟨z, hz, rfl⟩, by group⟩
    rw [himg_eq] at h1
    have h2 := card_conjugates_eq_index_normalizer (S : Subgroup G)
    rw [hN12, hcard] at h2
    rw [hcard] at h1
    have hc3 : ((Finset.univ : Finset G).image (fun h : G => (S : Subgroup G).map (MulAut.conj h).toMonoidHom)).card = 3 := by
      omega
    rw [hc3] at h1
    omega
  let NQ := Subgroup.normalizer (((g • S : Sylow 2 G) : Subgroup G) : Set G)
  let Q_in : Subgroup NQ := ((g • S : Sylow 2 G) : Subgroup G).subgroupOf NQ
  have hQ_norm : Q_in.Normal := by
    constructor
    intro a ha b
    change b.1 * a.1 * b.1⁻¹ ∈ ((g • S : Sylow 2 G) : Subgroup G)
    exact (Subgroup.mem_normalizer_iff.mp b.2 a.1).mp ha
  have hQcard : Nat.card Q_in = 4 := by
    rw [card_subgroupOf_eq_of_le Subgroup.le_normalizer]
    simpa using sylow_two_card (a := 2) (by simpa using h4m) hm9 (g • S)
  have hquot3 : Nat.card (NQ ⧸ Q_in) = 3 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Q_in
    rw [hNQ12, hQcard] at hlag
    omega
  have hx_in_Q : x.1 ∈ ((g • S : Sylow 2 G) : Subgroup G) := by
    let qx : NQ ⧸ Q_in := QuotientGroup.mk ⟨x.1, hxNQ⟩
    have hq2 : qx ^ 2 = 1 := by
      have hsq : x.1 ^ 2 = 1 := by simpa using congrArg Subtype.val (klein_four_sq_eq_one hScard hSnc x)
      have h1 : (⟨x.1, hxNQ⟩ : NQ) ^ 2 = 1 := Subtype.ext (by simpa using hsq)
      change (QuotientGroup.mk' Q_in ⟨x.1, hxNQ⟩) ^ 2 = 1
      rw [← map_pow, h1, map_one]
    have hq3 : qx ^ 3 = 1 := by
      let : Fintype (NQ ⧸ Q_in) := Fintype.ofFinite _
      have hfc : Fintype.card (NQ ⧸ Q_in) = 3 := by rw [← Nat.card_eq_fintype_card, hquot3]
      rw [← hfc]
      exact pow_card_eq_one
    have hq1 : qx = 1 := by
      calc qx = qx ^ 1 := (pow_one qx).symm
        _ = qx ^ 3 * (qx ^ 2)⁻¹ := by group
        _ = 1 := by rw [hq3, hq2]; simp
    exact (QuotientGroup.eq_one_iff (⟨x.1, hxNQ⟩ : NQ)).mp hq1
  have hQS_eq : (g • S : Sylow 2 G) = S := by
    apply Sylow.ext
    rw [← hcent_eq_P (g • S) x.1 hx_in_Q hox, hcent_eq_P S x.1 x.2 hox]
  exact hQneS hQS_eq

private lemma zmod5_units_sq_card :
    ((Finset.univ : Finset (ZMod 5)ˣ).filter (fun z => z ^ 2 = 1)).card = 2 := by decide

private lemma klein_four_q15_c1_case {G : Type} [Group G] [Fintype G]
    (hcard : Nat.card G = 60) (S : Sylow 2 G) (hSnc : ¬ IsCyclic S)
    (hq15 : open scoped Classical in ((Finset.univ : Finset G).filter (fun x => orderOf x = 2)).card = 15)
    (hcent4 : ∀ s : G, orderOf s = 2 → Nat.card (Subgroup.centralizer ({s} : Set G)) = 4) :
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h4m : Nat.card G = 4 * 15 := by rw [hcard]
  have hm15 : Odd (15 : ℕ) := by decide
  have hScard : Nat.card S = 4 := by simpa using sylow_two_card (a := 2) (by simpa using h4m) hm15 S
  obtain ⟨R⟩ : Nonempty (Sylow 5 G) := inferInstance
  have hRcard : Nat.card R = 5 := by
    simpa using sylow_card_of_mul (p := 5) (a := 1) (m := 12) (by simpa using hcard) (by decide) (by omega) R
  have hmod5 : Nat.card (Sylow 5 G) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
  have hdvd12 : Nat.card (Sylow 5 G) ∣ 12 := by
    have h1 := Sylow.card_dvd_index R
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (R : Subgroup G)
    rw [hcard, hRcard, ← Subgroup.index_eq_card] at hlag
    have hidx : (R : Subgroup G).index = 12 := by omega
    rwa [hidx] at h1
  have hn5_or : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
    have hle : Nat.card (Sylow 5 G) ≤ 12 := Nat.le_of_dvd (by decide) hdvd12
    have hpos : 0 < Nat.card (Sylow 5 G) := Nat.card_pos
    interval_cases h : Nat.card (Sylow 5 G) <;> simp_all [Nat.ModEq]
  have hn5_eq6 : Nat.card (Sylow 5 G) = 6 := by
    rcases hn5_or with h1 | h6
    · exfalso
      have hsub : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp h1).1
      have hRnorm : (R : Subgroup G).Normal := R.normal_of_subsingleton
      have hRcyc : IsCyclic R := isCyclic_of_prime_card (p := 5) hRcard
      obtain ⟨r, hr⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := R)
      have hr_gen : ∀ y : R, y ∈ Subgroup.zpowers r := by
        have htop : Subgroup.zpowers r = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hr])
        intro y; rw [htop]; trivial
      have hfcR : Fintype.card R = 5 := by rw [← Nat.card_eq_fintype_card, hRcard]
      have hord5 : orderOf r.1 = 5 := by rw [Subgroup.orderOf_coe, hr, hRcard]
      have hconj_R : ∀ u : S, u.1 * r.1 * u.1⁻¹ ∈ R := fun u => hRnorm.conj_mem r.1 r.2 u.1
      have huniq : ∀ u : S, ∃! k : ZMod (Fintype.card R), (⟨u.1 * r.1 * u.1⁻¹, hconj_R u⟩ : R) = r ^ k.val :=
        fun u => IsCyclic.unique_zpow_zmod hr_gen ⟨u.1 * r.1 * u.1⁻¹, hconj_R u⟩
      let f0 : S → ZMod (Fintype.card R) := fun u => (huniq u).choose
      have hf0_spec : ∀ u : S, u.1 * r.1 * u.1⁻¹ = r.1 ^ (f0 u).val := fun u => by
        simpa using congrArg Subtype.val (huniq u).choose_spec.1
      have hf0_eq : ∀ (u : S) (k : ZMod (Fintype.card R)), u.1 * r.1 * u.1⁻¹ = r.1 ^ k.val → f0 u = k := by
        intro u k hk
        exact ((huniq u).choose_spec.2 k (Subtype.ext (by simpa using hk))).symm
      have hord_fc : orderOf r.1 = Fintype.card R := by rw [hord5, hfcR]
      have hval1 : r.1 ^ (1 : ZMod (Fintype.card R)).val = r.1 := by
        have h1v : (1 : ZMod (Fintype.card R)).val = 1 % Fintype.card R := by
          rw [← Nat.cast_one, ZMod.val_natCast]
        rw [h1v, ← hord_fc, pow_mod_orderOf, pow_one]
      let φ0 : S →* ZMod (Fintype.card R) :=
        { toFun := f0
          map_one' := by
            apply hf0_eq
            rw [OneMemClass.coe_one, one_mul, inv_one, mul_one, hval1]
          map_mul' := fun u v => by
            apply hf0_eq
            have hmul : (u * v).1 * r.1 * (u * v).1⁻¹ = r.1 ^ ((f0 u).val * (f0 v).val) := by
              calc (u * v).1 * r.1 * (u * v).1⁻¹
                  = u.1 * (v.1 * r.1 * v.1⁻¹) * u.1⁻¹ := by simp [mul_assoc]
                _ = u.1 * r.1 ^ (f0 v).val * u.1⁻¹ := by rw [hf0_spec v]
                _ = (u.1 * r.1 * u.1⁻¹) ^ (f0 v).val := by rw [conj_pow]
                _ = (r.1 ^ (f0 u).val) ^ (f0 v).val := by rw [hf0_spec u]
                _ = r.1 ^ ((f0 u).val * (f0 v).val) := by rw [← pow_mul]
            rw [hmul, ZMod.val_mul]
            set k := (f0 u).val * (f0 v).val
            rw [← hord_fc, pow_mod_orderOf] }
      let eZ5 : ZMod (Fintype.card R) ≃+* ZMod 5 := ZMod.ringEquivCongr hfcR
      let φ : S →* (ZMod 5)ˣ := MonoidHom.toHomUnits (eZ5.toMonoidHom.comp φ0)
      have hSq_card : ((Finset.univ : Finset (ZMod 5)ˣ).filter (fun z => z ^ 2 = 1)).card = 2 := by
        convert zmod5_units_sq_card
      let Sq := (Finset.univ : Finset (ZMod 5)ˣ).filter (fun z => z ^ 2 = 1)
      have hmaps : ∀ u : S, φ u ∈ Sq := by
        intro u
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← map_pow, klein_four_sq_eq_one hScard hSnc u, map_one]
      have hcard_lt : Fintype.card Sq < Fintype.card S := by
        rw [Fintype.card_coe, hSq_card, ← Nat.card_eq_fintype_card, hScard]
        decide
      obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun u : S => (⟨φ u, hmaps u⟩ : Sq)) hcard_lt
      let x : S := u * v⁻¹
      have hxne1 : x ≠ 1 := fun h => huv (mul_inv_eq_one.mp h)
      have hφx : φ x = 1 := by
        have hφeq : φ u = φ v := congrArg Subtype.val heq
        rw [map_mul, map_inv, hφeq, mul_inv_cancel]
      have hox : orderOf x.1 = 2 := by
        have hsqG : x.1 ^ 2 = 1 := by simpa using congrArg Subtype.val (klein_four_sq_eq_one hScard hSnc x)
        have hdvd : orderOf x.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hsqG
        have hne1 : orderOf x.1 ≠ 1 := fun h => hxne1 (Subtype.ext (orderOf_eq_one_iff.mp h))
        have hpos : 0 < orderOf x.1 := orderOf_pos x.1
        have hle : orderOf x.1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
      have hf0x : f0 x = 1 := by
        have h1 : eZ5 (f0 x) = 1 := by simpa [φ, φ0] using congrArg Units.val hφx
        exact eZ5.injective (by rwa [map_one])
      have hrx : x.1 * r.1 * x.1⁻¹ = r.1 := by
        rw [hf0_spec x, hf0x, hval1]
      have hcomm_xr : Commute x.1 r.1 := by
        have := congrArg (· * x.1) hrx
        simpa [Commute, SemiconjBy, mul_assoc] using this
      have hR_le : (R : Subgroup G) ≤ Subgroup.centralizer ({x.1} : Set G) := by
        intro y hy
        rw [Subgroup.mem_centralizer_iff]
        intro z hz
        rw [Set.mem_singleton_iff.mp hz]
        obtain ⟨k, hk⟩ := hr_gen ⟨y, hy⟩
        have hyk : r.1 ^ k = y := by simpa using congrArg Subtype.val hk
        rw [← hyk]
        exact (Commute.zpow_right hcomm_xr k).eq
      have h5dvd4 : 5 ∣ 4 := by
        rw [← hcent4 x.1 hox, ← hRcard, ← card_subgroupOf_eq_of_le hR_le]
        exact Subgroup.card_subgroup_dvd_card _
      omega
    · exact h6
  -- Count 15 subgroups of order 2 and 6 Sylow 5-subgroups of order 5
  have hC60 : edgeCount (Multiplicative (ZMod (Nat.card G))) = 20 := by
    rw [hcard]
    have h := edgeCount_zmod_two_pow_mul (a := 2) (m := 15) (by decide)
    have hB15 : ∑ d ∈ (15 : ℕ).divisors, d.primeFactors.card = 4 := by
      have h1 := B_prime_pow_mul (by decide : Nat.Prime 3) (by decide : ¬ 3 ∣ 5) (by omega) (b := 1)
      have hB5 : ∑ d ∈ (5 : ℕ).divisors, d.primeFactors.card = 1 := by
        have h2 := B_prime_pow_mul (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 1) (by omega) (b := 1)
        simp at h2; exact h2
      have hT5 : (5 : ℕ).divisors.card = 2 := by decide
      change ∑ d ∈ (3 ^ 1 * 5).divisors, d.primeFactors.card = 4
      rw [h1, hB5, hT5]
    have hT15 : (15 : ℕ).divisors.card = 4 := by decide
    have hF15 : ∑ d ∈ (15 : ℕ).divisors, (d.primeFactors.card + 1) = 8 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hB15, hT15]
    change edgeCount (Multiplicative (ZMod (2 ^ 2 * 15))) = 20
    rw [h, hB15, hF15]
  rw [hC60, edgeCount_eq_sum_cyclic]
  let I : Finset G := Finset.univ.filter (fun x => orderOf x = 2)
  let Cyc2 : Finset (Subgroup G) := I.image Subgroup.zpowers
  let Cyc5 : Finset (Subgroup G) := (Finset.univ : Finset (Sylow 5 G)).image (fun P : Sylow 5 G => (P : Subgroup G))
  let Cyc : Finset (Subgroup G) := (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L)
  have hCyc2_card : Cyc2.card = 15 := by
    rw [Finset.card_image_of_injOn, hq15]
    intro s hs t ht heq
    have hos : orderOf s = 2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    have hot : orderOf t = 2 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    exact unique_involution_in_cyclic (Subgroup.isCyclic_zpowers s) hos hot (Subgroup.mem_zpowers s)
      (by rw [heq]; exact Subgroup.mem_zpowers t)
  have hCyc5_card : Cyc5.card = 6 := by
    dsimp only [Cyc5]
    rw [Finset.card_image_of_injective _ (fun P Q h => Sylow.ext h), Finset.card_univ,
      ← Nat.card_eq_fintype_card, hn5_eq6]
  have hCyc2_sub : Cyc2 ⊆ Cyc := by
    intro L hL
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hL
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.isCyclic_zpowers s⟩
  have hCyc5_sub : Cyc5 ⊆ Cyc := by
    intro L hL
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hL
    have hPcard : Nat.card (P : Subgroup G) = 5 := by
      simpa using sylow_card_of_mul (p := 5) (a := 1) (m := 12) (by simpa using hcard) (by decide) (by omega) P
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCyclic_of_prime_card (p := 5) hPcard⟩
  have hdisj : Disjoint Cyc2 Cyc5 := by
    rw [Finset.disjoint_left]
    intro L hL2 hL5
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL2
    obtain ⟨P, _, hLP⟩ := Finset.mem_image.mp hL5
    have h2 : Nat.card (Subgroup.zpowers s) = 2 := by rw [Nat.card_zpowers, (Finset.mem_filter.mp hs).2]
    have h5 : Nat.card (P : Subgroup G) = 5 := by
      simpa using sylow_card_of_mul (p := 5) (a := 1) (m := 12) (by simpa using hcard) (by decide) (by omega) P
    have hc := congrArg (fun K : Subgroup G => Nat.card ↥K) hLP
    omega
  have hsum2 : ∑ L ∈ Cyc2, (Nat.card ↥L).primeFactors.card = 15 := by
    have h1 : ∀ L ∈ Cyc2, (Nat.card ↥L).primeFactors.card = 1 := by
      intro L hL
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hL
      rw [Nat.card_zpowers, (Finset.mem_filter.mp hs).2, Nat.prime_two.primeFactors, Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hCyc2_card, smul_eq_mul, mul_one]
  have hsum5 : ∑ L ∈ Cyc5, (Nat.card ↥L).primeFactors.card = 6 := by
    have h1 : ∀ L ∈ Cyc5, (Nat.card ↥L).primeFactors.card = 1 := by
      intro L hL
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hL
      have hPcard : Nat.card (P : Subgroup G) = 5 := by
        simpa using sylow_card_of_mul (p := 5) (a := 1) (m := 12) (by simpa using hcard) (by decide) (by omega) P
      rw [hPcard, (by decide : Nat.Prime 5).primeFactors, Finset.card_singleton]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, hCyc5_card, smul_eq_mul, mul_one]
  have hle : ∑ L ∈ Cyc2 ∪ Cyc5, (Nat.card ↥L).primeFactors.card ≤ ∑ L ∈ Cyc, (Nat.card ↥L).primeFactors.card :=
    Finset.sum_le_sum_of_subset (Finset.union_subset hCyc2_sub hCyc5_sub)
  rw [Finset.sum_union hdisj, hsum2, hsum5] at hle
  exact (show 20 ≤ 15 + 6 by decide).trans hle

private lemma klein_four_q3_normal_complement
    {G : Type} [Group G] [Fintype G]
    {c : ℕ} (hcard : Nat.card G = 12 * c) (hc : Odd c)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S)
    (hsingle : ∀ s t : G, orderOf s = 2 → orderOf t = 2 → ∃ g : G, g * s * g⁻¹ = t)
    (hq3 : open scoped Classical in ((Finset.univ : Finset G).filter (fun x => orderOf x = 2)).card = 3)
    (hcent : ∀ s : G, orderOf s = 2 → Nat.card (Subgroup.centralizer ({s} : Set G)) = 4 * c) :
    ∃ U : Subgroup G,
      U.Normal ∧ Nat.card U = c ∧ (S : Subgroup G).Normal ∧ (S : Subgroup G) ⊓ U = ⊥ ∧
        (∀ u ∈ U, ∀ s ∈ (S : Subgroup G), u * s = s * u) ∧
        (∀ s : G, orderOf s = 2 → s ∈ (S : Subgroup G)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm_odd : Odd (3 * c) := (by decide : Odd 3).mul hc
  have h4m : Nat.card G = 4 * (3 * c) := by linarith
  have hScard : Nat.card S = 4 := by simpa using sylow_two_card (a := 2) (by simpa using h4m) hm_odd S
  let I : Finset G := Finset.univ.filter (fun x => orderOf x = 2)
  let I_S : Finset G := Finset.univ.filter (fun x => x ∈ (S : Subgroup G) ∧ orderOf x = 2)
  have hI_card : I.card = 3 := hq3
  have hIS_card : I_S.card = 3 := klein_four_involutions_card hScard hSnc
  have hIS_sub : I_S ⊆ I := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩
  have hIS_eq : I_S = I := Finset.eq_of_subset_of_card_le hIS_sub (by rw [hIS_card, hI_card])
  have hI_in_S : ∀ s : G, orderOf s = 2 → s ∈ (S : Subgroup G) := by
    intro s hs
    have hmem : s ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
    rw [← hIS_eq] at hmem
    exact (Finset.mem_filter.mp hmem).2.1
  have hSnorm : (S : Subgroup G).Normal := by
    constructor
    intro x hx g
    by_cases hx1 : x = 1
    · subst hx1; simp [(S : Subgroup G).one_mem]
    · have hox : orderOf x = 2 := by
        have hsqG : x ^ 2 = 1 := by simpa using congrArg Subtype.val (klein_four_sq_eq_one hScard hSnc ⟨x, hx⟩)
        have hdvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsqG
        have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
        have hpos : 0 < orderOf x := orderOf_pos x
        have hle : orderOf x ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
      have hoc : orderOf (g * x * g⁻¹) = 2 := by
        simpa [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq x |>.trans hox
      exact hI_in_S _ hoc
  have hconj_I : ∀ (g : G) (t : I), g * t.1 * g⁻¹ ∈ I := fun g t => by
    have hot : orderOf t.1 = 2 := (Finset.mem_filter.mp t.2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq t.1 |>.trans hot
  let ψ : G →* Equiv.Perm I :=
    { toFun := fun g =>
        { toFun := fun t => ⟨g * t.1 * g⁻¹, hconj_I g t⟩
          invFun := fun t => ⟨g⁻¹ * t.1 * g, by simpa using hconj_I g⁻¹ t⟩
          left_inv := fun t => Subtype.ext (by group)
          right_inv := fun t => Subtype.ext (by group) }
      map_one' := by ext t; simp
      map_mul' := fun g h => by ext t; simp [mul_assoc] }
  let K : Subgroup G := ψ.ker
  have hKnorm : K.Normal := MonoidHom.normal_ker ψ
  have hS_le_K : (S : Subgroup G) ≤ K := by
    intro u hu
    ext t
    have htS : t.1 ∈ (S : Subgroup G) := hI_in_S t.1 (Finset.mem_filter.mp t.2).2
    have hcomm : u * t.1 = t.1 * u := congrArg Subtype.val (klein_four_comm hScard hSnc ⟨u, hu⟩ ⟨t.1, htS⟩)
    change u * t.1 * u⁻¹ = t.1
    rw [hcomm, mul_inv_cancel_right]
  obtain ⟨s0, hs0⟩ := Finset.card_pos.mp (by rw [hI_card]; decide : 0 < I.card)
  have hos0 : orderOf s0 = 2 := (Finset.mem_filter.mp hs0).2
  have hK_le_cent : ∀ s : G, orderOf s = 2 → K ≤ Subgroup.centralizer ({s} : Set G) := by
    intro s hs u hu
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    have hfix : (ψ u ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩).1 = s := by
      rw [MonoidHom.mem_ker.mp hu]; rfl
    change u * s * u⁻¹ = s at hfix
    have := congrArg (· * u) hfix
    simpa [mul_assoc] using this.symm
  have hrng_eq3 : Nat.card ψ.range = 3 := by
    have hlag : Nat.card G = Nat.card ψ.range * Nat.card K := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
      have h2 : Nat.card (G ⧸ K) = Nat.card ψ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
      rwa [h2] at h1
    have hrng_dvd6 : Nat.card ψ.range ∣ 6 := by
      have h1 := Subgroup.card_subgroup_dvd_card ψ.range
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm I), Fintype.card_perm, Fintype.card_coe, hI_card] at h1
      exact h1
    have h4dvdK : 4 ∣ Nat.card K := by
      rw [← hScard, ← card_subgroupOf_eq_of_le hS_le_K]
      exact Subgroup.card_subgroup_dvd_card _
    have hrng_odd : Odd (Nat.card ψ.range) := by
      obtain ⟨k, hk⟩ := h4dvdK
      rw [hk, hcard] at hlag
      have h1 : 3 * c = Nat.card ψ.range * k := by linarith
      exact hm_odd.of_dvd_nat ⟨k, h1⟩
    have h3_dvd : 3 ∣ Nat.card ψ.range := by
      have hfib : ∀ t : I,
          ((Finset.univ : Finset ψ.range).filter (fun σ => σ.1 ⟨s0, hs0⟩ = t)).card =
            ((Finset.univ : Finset ψ.range).filter (fun σ => σ.1 ⟨s0, hs0⟩ = ⟨s0, hs0⟩)).card := by
        intro t
        obtain ⟨g, hg⟩ := hsingle s0 t.1 hos0 (Finset.mem_filter.mp t.2).2
        let σ0 : ψ.range := ⟨ψ g, ⟨g, rfl⟩⟩
        symm
        refine Finset.card_nbij (fun τ : ψ.range => σ0 * τ) ?_ ?_ ?_
        · intro τ hτ
          have hfix : τ.1 ⟨s0, hs0⟩ = ⟨s0, hs0⟩ := (Finset.mem_filter.mp hτ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change σ0.1 (τ.1 ⟨s0, hs0⟩) = t
          rw [hfix]; exact Subtype.ext hg
        · intro a _ b _ hab; exact mul_left_cancel hab
        · intro τ hτ
          have hτt : τ.1 ⟨s0, hs0⟩ = t := (Finset.mem_filter.mp (Finset.mem_coe.mp hτ)).2
          refine ⟨σ0⁻¹ * τ, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), by group⟩
          change σ0.1⁻¹ (τ.1 ⟨s0, hs0⟩) = ⟨s0, hs0⟩
          rw [hτt]
          have : σ0.1 ⟨s0, hs0⟩ = t := Subtype.ext hg
          rw [← this]
          exact Equiv.symm_apply_apply _ _
      have hsum : ∑ t : I, ((Finset.univ : Finset ψ.range).filter (fun σ => σ.1 ⟨s0, hs0⟩ = t)).card =
          (Finset.univ : Finset ψ.range).card :=
        (Finset.card_eq_sum_card_fiberwise (f := fun σ : ψ.range => σ.1 ⟨s0, hs0⟩)
          (fun _ _ => Finset.mem_univ _)).symm
      rw [Finset.sum_congr rfl (fun t _ => hfib t), Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, hI_card, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at hsum
      exact ⟨_, hsum.symm⟩
    have hle : Nat.card ψ.range ≤ 6 := Nat.le_of_dvd (by decide) hrng_dvd6
    have hpos : 0 < Nat.card ψ.range := Nat.card_pos
    interval_cases h : Nat.card ψ.range
    · norm_num at h3_dvd
    · norm_num at h3_dvd
    · rfl
    · norm_num at h3_dvd
    · norm_num at h3_dvd
    · exact ((Nat.not_even_iff_odd.mpr hrng_odd) (by decide)).elim
  have hKcard : Nat.card K = 4 * c := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup K
    have h2 : Nat.card (G ⧸ K) = Nat.card ψ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [h2, hrng_eq3, hcard] at h1
    omega
  -- Schur-Zassenhaus: K = S × U with |U| = c, U normal in G
  let S_K : Subgroup K := (S : Subgroup G).subgroupOf K
  have hSK_norm : S_K.Normal := by
    constructor
    intro a ha b
    change b.1 * a.1 * b.1⁻¹ ∈ (S : Subgroup G)
    exact hSnorm.conj_mem a.1 ha b.1
  have hSK_card : Nat.card S_K = 4 := by rw [card_subgroupOf_eq_of_le hS_le_K, hScard]
  have hSK_idx : S_K.index = c := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup S_K
    rw [← Subgroup.index_eq_card, hKcard, hSK_card] at h1
    omega
  have hcop4c : Nat.Coprime (Nat.card S_K) S_K.index := by
    rw [hSK_card, hSK_idx]
    have h2c : ¬ 2 ∣ c := fun h => (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2c).pow_left 2
  obtain ⟨U_K, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop4c
  let U : Subgroup G := U_K.map K.subtype
  have hU_le_K : U ≤ K := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hUcard : Nat.card U = c := by
    have h1 : Nat.card U = Nat.card U_K :=
      Nat.card_congr (Subgroup.equivMapOfInjective U_K K.subtype Subtype.val_injective).symm
    have h3 : Nat.card S_K * Nat.card U_K = Nat.card K := by
      simpa [Nat.card_prod] using Nat.card_congr (Equiv.ofBijective _ hcomp)
    rw [h1]
    rw [hSK_card, hKcard] at h3
    omega
  have hSU_bot : (S : Subgroup G) ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxS, hxU⟩
    obtain ⟨y, hyU, rfl⟩ := hxU
    have hyS : y ∈ S_K := hxS
    have heq : (⟨y, hyS⟩, (1 : U_K)) = ((1 : S_K), ⟨y, hyU⟩) :=
      hcomp.1 (by show y * 1 = 1 * y; simp)
    have hy1 : y = 1 := congrArg (fun p : S_K × U_K => p.1.1) heq
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hy1)
  have hK_comm_S : ∀ u ∈ K, ∀ s ∈ (S : Subgroup G), u * s = s * u := by
    intro u hu s hs
    by_cases hs1 : s = 1
    · subst hs1; simp
    · have hos : orderOf s = 2 := by
        have hsqG : s ^ 2 = 1 := by simpa using congrArg Subtype.val (klein_four_sq_eq_one hScard hSnc ⟨s, hs⟩)
        have hdvd : orderOf s ∣ 2 := orderOf_dvd_of_pow_eq_one hsqG
        have hne1 : orderOf s ≠ 1 := mt orderOf_eq_one_iff.mp hs1
        have hpos : 0 < orderOf s := orderOf_pos s
        have hle : orderOf s ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        omega
      exact (hK_le_cent s hos hu s rfl).symm
  have hU_char : ∀ x : G, x ∈ U ↔ x ∈ K ∧ Odd (orderOf x) := by
    intro x
    constructor
    · intro hxU
      refine ⟨hU_le_K hxU, ?_⟩
      have hdvd : orderOf x ∣ Nat.card U := by
        have : orderOf (⟨x, hxU⟩ : U) ∣ Nat.card U := orderOf_dvd_natCard _
        rwa [← Subgroup.orderOf_coe] at this
      rw [hUcard] at hdvd
      exact hc.of_dvd_nat hdvd
    · rintro ⟨hxK, hodd⟩
      obtain ⟨⟨s, u⟩, hsu⟩ := hcomp.2 ⟨x, hxK⟩
      have hx_eq : x = s.1.1 * u.1.1 := by
        have := congrArg (fun z : K => z.1) hsu
        simpa using this.symm
      have hcomm : Commute s.1.1 u.1.1 := (hK_comm_S u.1.1 u.1.2 s.1.1 s.2).symm
      have hpow : (s.1.1 * u.1.1) ^ orderOf x = 1 := by rw [← hx_eq, pow_orderOf_eq_one]
      rw [hcomm.mul_pow] at hpow
      have hs_pow : s.1.1 ^ orderOf x = s.1.1 := by
        obtain ⟨k, hk⟩ := hodd
        have hs2 : s.1.1 ^ 2 = 1 := by
          simpa using congrArg Subtype.val (klein_four_sq_eq_one hScard hSnc ⟨s.1.1, s.2⟩)
        rw [hk, pow_add, pow_mul, hs2, one_pow, one_mul, pow_one]
      rw [hs_pow] at hpow
      have hs_inv : s.1.1 = (u.1.1 ^ orderOf x)⁻¹ := eq_inv_of_mul_eq_one_left hpow
      have hs_in_U : s.1.1 ∈ U := by
        rw [hs_inv]
        exact U.inv_mem (U.pow_mem ⟨u.1, u.2, rfl⟩ _)
      have hs_bot : s.1.1 ∈ (S : Subgroup G) ⊓ U := ⟨s.2, hs_in_U⟩
      rw [hSU_bot, Subgroup.mem_bot] at hs_bot
      rw [hx_eq, hs_bot, one_mul]
      exact ⟨u.1, u.2, rfl⟩
  have hUnorm : U.Normal := by
    constructor
    intro x hx g
    rw [hU_char] at hx ⊢
    refine ⟨hKnorm.conj_mem x hx.1 g, ?_⟩
    simpa [MulAut.conj_apply] using ((MulAut.conj g).orderOf_eq x).symm ▸ hx.2
  have _ := hcent
  exact ⟨U, hUnorm, hUcard, hSnorm, hSU_bot, fun u hu => hK_comm_S u (hU_le_K hu), hI_in_S⟩

private lemma klein_four_q3_n3_eq_four
    {G : Type} [Group G] [Fintype G]
    {c : ℕ} (hcard : Nat.card G = 12 * c) (hc : Odd c)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S)
    (hsingle : ∀ s t : G, orderOf s = 2 → orderOf t = 2 → ∃ g : G, g * s * g⁻¹ = t)
    (U : Subgroup G) [hUnorm : U.Normal] (hUcard : Nat.card U = c)
    (hSnorm : (S : Subgroup G).Normal) (hSU_bot : (S : Subgroup G) ⊓ U = ⊥) :
    Nat.card (Sylow 3 (G ⧸ U)) = 4 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hm_odd : Odd (3 * c) := (by decide : Odd 3).mul hc
  have h4m : Nat.card G = 4 * (3 * c) := by linarith
  have hScard : Nat.card S = 4 := by simpa using sylow_two_card (a := 2) (by simpa using h4m) hm_odd S
  have hQcard : Nat.card (G ⧸ U) = 12 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup U
    rw [hcard, hUcard] at h1
    exact Nat.eq_of_mul_eq_mul_right hc0 (by linarith)
  obtain ⟨R0⟩ : Nonempty (Sylow 3 (G ⧸ U)) := inferInstance
  have hR0card : Nat.card R0 = 3 := by
    simpa using sylow_card_of_mul (p := 3) (a := 1) (m := 4) (by simpa using hQcard) (by decide) (by omega) R0
  have hmod3 : Nat.card (Sylow 3 (G ⧸ U)) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 (G ⧸ U)
  have hdvd4 : Nat.card (Sylow 3 (G ⧸ U)) ∣ 4 := by
    have h1 := Sylow.card_dvd_index R0
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (R0 : Subgroup (G ⧸ U))
    rw [hQcard, hR0card, ← Subgroup.index_eq_card] at hlag
    have hidx : (R0 : Subgroup (G ⧸ U)).index = 4 := by omega
    rwa [hidx] at h1
  have hle : Nat.card (Sylow 3 (G ⧸ U)) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
  have hpos : 0 < Nat.card (Sylow 3 (G ⧸ U)) := Nat.card_pos
  have hne1 : Nat.card (Sylow 3 (G ⧸ U)) ≠ 1 := by
    intro h1
    have hsub : Subsingleton (Sylow 3 (G ⧸ U)) := (Nat.card_eq_one_iff_unique.mp h1).1
    let R0s : Subgroup (G ⧸ U) := R0
    have hR0norm : R0s.Normal := R0.normal_of_subsingleton
    let Sbar : Subgroup (G ⧸ U) := (S : Subgroup G).map (QuotientGroup.mk' U)
    have hSbar_norm : Sbar.Normal := by
      constructor
      rintro _ ⟨x, hx, rfl⟩ q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U q
      exact ⟨g * x * g⁻¹, hSnorm.conj_mem x hx g, by simp⟩
    have hSbar_card : Nat.card Sbar = 4 := by
      let fS : ↥(S : Subgroup G) → ↥Sbar := fun x => ⟨QuotientGroup.mk' U x.1, ⟨x.1, x.2, rfl⟩⟩
      have hfS_bij : Function.Bijective fS := by
        constructor
        · intro a b hab
          have hab' : QuotientGroup.mk' U a.1 = QuotientGroup.mk' U b.1 := congrArg Subtype.val hab
          have hq : QuotientGroup.mk' U (a.1 * b.1⁻¹) = 1 := by
            rw [map_mul, map_inv, hab', mul_inv_cancel]
          have hU : a.1 * b.1⁻¹ ∈ U := (QuotientGroup.eq_one_iff _).mp hq
          have hS : a.1 * b.1⁻¹ ∈ (S : Subgroup G) :=
            (S : Subgroup G).mul_mem a.2 ((S : Subgroup G).inv_mem b.2)
          have hbot : a.1 * b.1⁻¹ ∈ (S : Subgroup G) ⊓ U := ⟨hS, hU⟩
          rw [hSU_bot, Subgroup.mem_bot] at hbot
          exact Subtype.ext (mul_inv_eq_one.mp hbot)
        · rintro ⟨_, x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective fS hfS_bij), hScard]
    have hR0_Sbar_bot : R0s ⊓ Sbar = ⊥ := by
      rw [eq_bot_iff]
      intro q ⟨hqR, hqS⟩
      have h3 : orderOf q ∣ 3 := by
        rw [← hR0card]; exact (Subgroup.orderOf_coe (⟨q, hqR⟩ : R0s)) ▸ orderOf_dvd_natCard _
      have h4 : orderOf q ∣ 4 := by
        rw [← hSbar_card]; exact (Subgroup.orderOf_coe (⟨q, hqS⟩ : Sbar)) ▸ orderOf_dvd_natCard _
      have h1 : orderOf q ∣ Nat.gcd 3 4 := Nat.dvd_gcd h3 h4
      rw [show Nat.gcd 3 4 = 1 by decide, Nat.dvd_one, orderOf_eq_one_iff] at h1
      exact Subgroup.mem_bot.mpr h1
    have hR0_comm_Sbar : ∀ r ∈ R0s, ∀ s ∈ Sbar, r * s = s * r := by
      intro r hr s hs
      have hc1 : r * s * r⁻¹ * s⁻¹ ∈ R0s := by
        have : s * r⁻¹ * s⁻¹ ∈ R0s := hR0norm.conj_mem r⁻¹ (R0s.inv_mem hr) s
        have h2 := R0s.mul_mem hr this
        simpa [mul_assoc] using h2
      have hc2 : r * s * r⁻¹ * s⁻¹ ∈ Sbar :=
        Sbar.mul_mem (hSbar_norm.conj_mem s hs r) (Sbar.inv_mem hs)
      have hbot : r * s * r⁻¹ * s⁻¹ ∈ R0s ⊓ Sbar := ⟨hc1, hc2⟩
      rw [hR0_Sbar_bot, Subgroup.mem_bot] at hbot
      calc r * s = (r * s * r⁻¹ * s⁻¹) * (s * r) := by group
        _ = s * r := by rw [hbot, one_mul]
    have hsup_mul : ∀ z ∈ R0s ⊔ Sbar, ∃ r ∈ R0s, ∃ s ∈ Sbar, r * s = z := by
      intro z hz
      rw [Subgroup.sup_eq_closure] at hz
      refine Subgroup.closure_induction
        (p := fun z _ => ∃ r ∈ R0s, ∃ s ∈ Sbar, r * s = z)
        ?_ ?_ ?_ ?_ hz
      · rintro x (hx | hx)
        · exact ⟨x, hx, 1, Sbar.one_mem, mul_one x⟩
        · exact ⟨1, R0s.one_mem, x, hx, one_mul x⟩
      · exact ⟨1, R0s.one_mem, 1, Sbar.one_mem, one_mul 1⟩
      · rintro _ _ _ _ ⟨r₁, hr₁, s₁, hs₁, rfl⟩ ⟨r₂, hr₂, s₂, hs₂, rfl⟩
        exact ⟨r₁ * r₂, R0s.mul_mem hr₁ hr₂, s₁ * s₂, Sbar.mul_mem hs₁ hs₂, by
          rw [mul_assoc, ← mul_assoc r₂, hR0_comm_Sbar r₂ hr₂ s₁ hs₁, mul_assoc, ← mul_assoc r₁]⟩
      · rintro _ _ ⟨r, hr, s, hs, rfl⟩
        exact ⟨r⁻¹, R0s.inv_mem hr, s⁻¹, Sbar.inv_mem hs, by
          rw [mul_inv_rev, hR0_comm_Sbar r⁻¹ (R0s.inv_mem hr) s⁻¹ (Sbar.inv_mem hs)]⟩
    have hsup_top : R0s ⊔ Sbar = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      have hprod : Nat.card ↥(R0s ⊔ Sbar) = Nat.card R0s * Nat.card Sbar := by
        have h1 : Nat.card ↥(R0s ⊔ Sbar) = Nat.card (↥R0s × ↥Sbar) := by
          refine (Nat.card_congr (Equiv.ofBijective
            (fun p : ↥R0s × ↥Sbar => (⟨p.1.1 * p.2.1,
              (R0s ⊔ Sbar).mul_mem (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩ :
                ↥(R0s ⊔ Sbar))) ?_)).symm
          constructor
          · intro a b hab
            have heq : a.1.1 * a.2.1 = b.1.1 * b.2.1 := congrArg Subtype.val hab
            have hinv : b.1.1⁻¹ * a.1.1 = b.2.1 * a.2.1⁻¹ := by
              have := congrArg (fun w => b.1.1⁻¹ * w * a.2.1⁻¹) heq
              simpa [mul_assoc] using this
            have hm1 : b.1.1⁻¹ * a.1.1 ∈ R0s := R0s.mul_mem (R0s.inv_mem b.1.2) a.1.2
            have hm2 : b.1.1⁻¹ * a.1.1 ∈ Sbar := by
              rw [hinv]; exact Sbar.mul_mem b.2.2 (Sbar.inv_mem a.2.2)
            have hbot : b.1.1⁻¹ * a.1.1 ∈ R0s ⊓ Sbar := ⟨hm1, hm2⟩
            rw [hR0_Sbar_bot, Subgroup.mem_bot] at hbot
            have h1eq : a.1 = b.1 := Subtype.ext (inv_mul_eq_one.mp hbot).symm
            have h2eq : a.2 = b.2 := Subtype.ext (by rw [hbot] at hinv; exact (mul_inv_eq_one.mp hinv.symm).symm)
            exact Prod.ext h1eq h2eq
          · intro y
            obtain ⟨r, hr, s, hs, hrs⟩ := hsup_mul y.1 y.2
            exact ⟨(⟨r, hr⟩, ⟨s, hs⟩), Subtype.ext hrs⟩
        rw [h1, Nat.card_prod]
      rw [hprod, hR0card, hSbar_card, hQcard]
    have hQ_comm : ∀ q : G ⧸ U, ∀ s ∈ Sbar, q * s = s * q := by
      intro q s hs
      have hq_mem : q ∈ R0s ⊔ Sbar := by rw [hsup_top]; trivial
      obtain ⟨r, hr, t, ht, rfl⟩ := hsup_mul q hq_mem
      have hts : t * s = s * t := by
        obtain ⟨a, ha, rfl⟩ := ht
        obtain ⟨b, hb, rfl⟩ := hs
        have hcG : a * b = b * a := congrArg Subtype.val (klein_four_comm hScard hSnc ⟨a, ha⟩ ⟨b, hb⟩)
        rw [← map_mul, ← map_mul, hcG]
      rw [mul_assoc, hts, ← mul_assoc, hR0_comm_Sbar r hr s hs, mul_assoc]
    have hS_central : ∀ g : G, ∀ t ∈ (S : Subgroup G), g * t * g⁻¹ = t := by
      intro g t ht
      have hq : QuotientGroup.mk' U g * QuotientGroup.mk' U t =
          QuotientGroup.mk' U t * QuotientGroup.mk' U g :=
        hQ_comm _ _ ⟨t, ht, rfl⟩
      have hcomm_U : g * t * g⁻¹ * t⁻¹ ∈ U := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' U (g * t * g⁻¹ * t⁻¹) = 1
        simp only [map_mul, map_inv, hq]
        group
      have hcomm_S : g * t * g⁻¹ * t⁻¹ ∈ (S : Subgroup G) :=
        (S : Subgroup G).mul_mem (hSnorm.conj_mem t ht g) ((S : Subgroup G).inv_mem ht)
      have hbot : g * t * g⁻¹ * t⁻¹ ∈ (S : Subgroup G) ⊓ U := ⟨hcomm_S, hcomm_U⟩
      rw [hSU_bot, Subgroup.mem_bot] at hbot
      exact mul_inv_eq_one.mp hbot
    let I_S : Finset G := Finset.univ.filter (fun x => x ∈ (S : Subgroup G) ∧ orderOf x = 2)
    have hIS_card : I_S.card = 3 := klein_four_involutions_card hScard hSnc
    obtain ⟨s0, hs0, s1, hs1, hne⟩ := Finset.one_lt_card.mp (by rw [hIS_card]; decide : 1 < I_S.card)
    obtain ⟨_, hs0S, ho0⟩ := Finset.mem_filter.mp hs0
    obtain ⟨_, _, ho1⟩ := Finset.mem_filter.mp hs1
    obtain ⟨g, hg⟩ := hsingle s0 s1 ho0 ho1
    exact hne ((hS_central g s0 hs0S).symm.trans hg)
  interval_cases h : Nat.card (Sylow 3 (G ⧸ U))
  · exact (hne1 rfl).elim
  · norm_num [Nat.ModEq] at hmod3
  · norm_num [Nat.ModEq] at hmod3
  · rfl

private lemma klein_four_q3_case (h1 : H1) (h2 : H2)
    {G : Type} [Group G] [Fintype G]
    {c : ℕ} (hcard : Nat.card G = 12 * c) (hc : Odd c)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S)
    (hsingle : ∀ s t : G, orderOf s = 2 → orderOf t = 2 → ∃ g : G, g * s * g⁻¹ = t)
    (hq3 : open scoped Classical in ((Finset.univ : Finset G).filter (fun x => orderOf x = 2)).card = 3)
    (hcent : ∀ s : G, orderOf s = 2 → Nat.card (Subgroup.centralizer ({s} : Set G)) = 4 * c) :
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hc)
  have hm_odd : Odd (3 * c) := (by decide : Odd 3).mul hc
  obtain ⟨U, hUnorm, hUcard, hSnorm, hSU_bot, hU_comm_S, hI_in_S⟩ :=
    klein_four_q3_normal_complement hcard hc S hSnc hsingle hq3 hcent
  have hn3_eq4 : Nat.card (Sylow 3 (G ⧸ U)) = 4 :=
    klein_four_q3_n3_eq_four hcard hc S hSnc hsingle U hUcard hSnorm hSU_bot
  have hQcard : Nat.card (G ⧸ U) = 12 := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup U
    rw [hcard, hUcard] at h1
    exact Nat.eq_of_mul_eq_mul_right hc0 (by linarith)
  let I : Finset G := Finset.univ.filter (fun x => orderOf x = 2)
  have hI_card : I.card = 3 := hq3
  -- Preimages U_P of the 4 Sylow 3-subgroups of G/U have order 3c = m.
  let U_pre : Sylow 3 (G ⧸ U) → Subgroup G := fun P => (P : Subgroup (G ⧸ U)).comap (QuotientGroup.mk' U)
  have hUpre_card : ∀ P : Sylow 3 (G ⧸ U), Nat.card (U_pre P) = 3 * c := by
    intro P
    have hP3 : Nat.card P = 3 := by
      simpa using sylow_card_of_mul (p := 3) (a := 1) (m := 4) (by simpa using hQcard) (by decide) (by omega) P
    let π : U_pre P →* P :=
      { toFun := fun x => ⟨QuotientGroup.mk' U x.1, x.2⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hsurj : Function.Surjective π := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective U y.1
      refine ⟨⟨g, by simp [U_pre, hg, y.2]⟩, Subtype.ext hg⟩
    have hker : Nat.card π.ker = c := by
      have hsub : π.ker = U.subgroupOf (U_pre P) := by
        ext x
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, OneMemClass.coe_one, π]
        exact QuotientGroup.eq_one_iff x.1
      have hU_le : U ≤ U_pre P := fun x hx => by
        change QuotientGroup.mk' U x ∈ (P : Subgroup (G ⧸ U))
        have hx1 : QuotientGroup.mk' U x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
        rw [hx1]
        exact (P : Subgroup (G ⧸ U)).one_mem
      rw [hsub, card_subgroupOf_eq_of_le hU_le, hUcard]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    have hq : Nat.card (U_pre P ⧸ π.ker) = Nat.card P :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
    rw [hq, hP3, hker] at hlag
    exact hlag
  have hUpre_inter : ∀ P₁ P₂ : Sylow 3 (G ⧸ U), P₁ ≠ P₂ → U_pre P₁ ⊓ U_pre P₂ = U := by
    intro P₁ P₂ hne
    have hP1 : Nat.card P₁ = 3 := by
      simpa using sylow_card_of_mul (p := 3) (a := 1) (m := 4) (by simpa using hQcard) (by decide) (by omega) P₁
    have hP2 : Nat.card P₂ = 3 := by
      simpa using sylow_card_of_mul (p := 3) (a := 1) (m := 4) (by simpa using hQcard) (by decide) (by omega) P₂
    have hbot : (P₁ : Subgroup (G ⧸ U)) ⊓ (P₂ : Subgroup (G ⧸ U)) = ⊥ := by
      rw [eq_bot_iff]
      intro q ⟨hq1, hq2⟩
      by_contra hqne1
      have hoq : orderOf q = 3 := by
        have hdvd : orderOf q ∣ 3 := by
          rw [← hP1]; exact (Subgroup.orderOf_coe (⟨q, hq1⟩ : P₁)) ▸ orderOf_dvd_natCard _
        have hne1 : orderOf q ≠ 1 := mt orderOf_eq_one_iff.mp (fun h => hqne1 (Subgroup.mem_bot.mpr h))
        have hpos : 0 < orderOf q := orderOf_pos q
        have hle : orderOf q ≤ 3 := Nat.le_of_dvd (by decide) hdvd
        interval_cases h : orderOf q
        · exact (hne1 rfl).elim
        · norm_num at hdvd
        · rfl
      have h1eq : Subgroup.zpowers q = P₁ :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hq1) (by rw [Nat.card_zpowers, hoq, hP1])
      have h2eq : Subgroup.zpowers q = P₂ :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hq2) (by rw [Nat.card_zpowers, hoq, hP2])
      exact hne (Sylow.ext (h1eq.symm.trans h2eq))
    ext x
    simp only [Subgroup.mem_inf, U_pre, Subgroup.mem_comap]
    constructor
    · intro ⟨h1, h2⟩
      have : QuotientGroup.mk' U x ∈ (P₁ : Subgroup (G ⧸ U)) ⊓ (P₂ : Subgroup (G ⧸ U)) := ⟨h1, h2⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact (QuotientGroup.eq_one_iff x).mp this
    · intro hxU
      have h1 : QuotientGroup.mk' U x = 1 := (QuotientGroup.eq_one_iff x).mpr hxU
      rw [h1]
      exact ⟨(P₁ : Subgroup (G ⧸ U)).one_mem, (P₂ : Subgroup (G ⧸ U)).one_mem⟩
  -- Every odd-order cyclic subgroup of G is either in U (all 4 U_P) or in a unique U_P
  let CycOdd : Finset (Subgroup G) :=
    (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic ↥H ∧ Odd (Nat.card ↥H))
  let CycEven : Finset (Subgroup G) :=
    (Finset.univ : Finset (Subgroup G)).filter (fun H : Subgroup G => IsCyclic ↥H ∧ ¬ Odd (Nat.card ↥H))
  let CycU : Finset (Subgroup G) := CycOdd.filter (fun H : Subgroup G => H ≤ U)
  have hodd_count : ∀ H ∈ CycOdd,
      ((Finset.univ : Finset (Sylow 3 (G ⧸ U))).filter (fun P => H ≤ U_pre P)).card =
        if H ≤ U then 4 else 1 := by
    intro H hH
    obtain ⟨_, _, hHodd⟩ := Finset.mem_filter.mp hH
    by_cases hHU : H ≤ U
    · rw [if_pos hHU]
      have hall : (Finset.univ : Finset (Sylow 3 (G ⧸ U))).filter (fun P => H ≤ U_pre P) = Finset.univ := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro x hx
        change QuotientGroup.mk' U x ∈ (P : Subgroup (G ⧸ U))
        have hx1 : QuotientGroup.mk' U x = 1 := (QuotientGroup.eq_one_iff x).mpr (hHU hx)
        rw [hx1]
        exact (P : Subgroup (G ⧸ U)).one_mem
      rw [hall, Finset.card_univ, ← Nat.card_eq_fintype_card, hn3_eq4]
    · rw [if_neg hHU]
      let Hbar : Subgroup (G ⧸ U) := H.map (QuotientGroup.mk' U)
      have hHbar_dvd_H : Nat.card Hbar ∣ Nat.card H := by
        let φ : H →* Hbar :=
          { toFun := fun x => ⟨QuotientGroup.mk' U x.1, ⟨x.1, x.2, rfl⟩⟩
            map_one' := by ext; simp
            map_mul' := fun x y => by ext; simp }
        have hsurj : Function.Surjective φ := by
          rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
        rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv] at hlag
        exact ⟨Nat.card φ.ker, hlag⟩
      have hHbar_dvd12 : Nat.card Hbar ∣ 12 := by
        rw [← hQcard]; exact Subgroup.card_subgroup_dvd_card Hbar
      have hHbar_odd : Odd (Nat.card Hbar) := hHodd.of_dvd_nat hHbar_dvd_H
      have hHbar_ne1 : Nat.card Hbar ≠ 1 := by
        intro h1
        apply hHU
        intro x hx
        have hmem : QuotientGroup.mk' U x ∈ Hbar := ⟨x, hx, rfl⟩
        have hbot : Hbar = ⊥ := Subgroup.eq_bot_of_card_eq Hbar h1
        rw [hbot, Subgroup.mem_bot] at hmem
        exact (QuotientGroup.eq_one_iff x).mp hmem
      have hHbar3 : Nat.card Hbar = 3 := by
        have hle : Nat.card Hbar ≤ 12 := Nat.le_of_dvd (by decide) hHbar_dvd12
        have hpos : 0 < Nat.card Hbar := Nat.card_pos
        interval_cases h : Nat.card Hbar
        · exact (hHbar_ne1 rfl).elim
        · exact ((Nat.not_even_iff_odd.mpr hHbar_odd) (by decide)).elim
        · rfl
        · exact ((Nat.not_even_iff_odd.mpr hHbar_odd) (by decide)).elim
        · norm_num at hHbar_dvd12
        · exact ((Nat.not_even_iff_odd.mpr hHbar_odd) (by decide)).elim
        · norm_num at hHbar_dvd12
        · exact ((Nat.not_even_iff_odd.mpr hHbar_odd) (by decide)).elim
        · norm_num at hHbar_dvd12
        · exact ((Nat.not_even_iff_odd.mpr hHbar_odd) (by decide)).elim
        · norm_num at hHbar_dvd12
        · exact ((Nat.not_even_iff_odd.mpr hHbar_odd) (by decide)).elim
      have hHbar_p : IsPGroup 3 Hbar := IsPGroup.of_card (by rw [hHbar3, pow_one])
      obtain ⟨P0, hP0⟩ := hHbar_p.exists_le_sylow
      have hHP0 : H ≤ U_pre P0 := fun x hx => hP0 ⟨x, hx, rfl⟩
      have hsing : (Finset.univ : Finset (Sylow 3 (G ⧸ U))).filter (fun P => H ≤ U_pre P) = {P0} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hHP
          by_contra hne
          have hinf : H ≤ U_pre P ⊓ U_pre P0 := le_inf hHP hHP0
          rw [hUpre_inter P P0 hne] at hinf
          exact hHU hinf
        · rintro rfl; exact hHP0
      rw [hsing, Finset.card_singleton]
  -- Double counting ∑ P, edgeCount (U_pre P) = (odd edges of G) + 3 * (edges of U)
  have hUpre_edges : ∀ P : Sylow 3 (G ⧸ U),
      edgeCount (U_pre P) =
        ∑ H ∈ CycOdd.filter (fun H : Subgroup G => H ≤ U_pre P), (Nat.card ↥H).primeFactors.card := by
    intro P
    rw [edgeCount_eq_sum_cyclic]
    refine Finset.sum_nbij (fun L => L.map (U_pre P).subtype) ?_ ?_ ?_ ?_
    · intro L hL
      have hLcyc : IsCyclic L := (Finset.mem_filter.mp hL).2
      have hcardL : Nat.card (L.map (U_pre P).subtype) = Nat.card L :=
        Nat.card_congr (Subgroup.equivMapOfInjective L (U_pre P).subtype Subtype.val_injective).symm
      have hLodd : Odd (Nat.card (L.map (U_pre P).subtype)) := by
        rw [hcardL]
        have hdvd : Nat.card L ∣ Nat.card (U_pre P) := Subgroup.card_subgroup_dvd_card L
        rw [hUpre_card P] at hdvd
        exact hm_odd.of_dvd_nat hdvd
      have hLcyc' : IsCyclic (L.map (U_pre P).subtype) := by
        have : IsCyclic L := hLcyc
        exact isCyclic_of_surjective
          (Subgroup.equivMapOfInjective L (U_pre P).subtype Subtype.val_injective).toMonoidHom
          (Subgroup.equivMapOfInjective L (U_pre P).subtype Subtype.val_injective).surjective
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc', hLodd⟩, ?_⟩
      rintro x ⟨y, _, rfl⟩; exact y.2
    · intro L₁ _ L₂ _ heq
      exact Subgroup.map_injective (U_pre P).subtype_injective heq
    · intro H hH
      obtain ⟨hHodd, hHle⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hH)
      have hHcyc : IsCyclic H := (Finset.mem_filter.mp hHodd).2.1
      let L : Subgroup (U_pre P) := H.subgroupOf (U_pre P)
      have hmap : L.map (U_pre P).subtype = H := by
        ext x
        simp only [L, Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
        exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ hy, fun hx => ⟨⟨x, hHle hx⟩, hx, rfl⟩⟩
      have hLcyc : IsCyclic L := by
        have : IsCyclic H := hHcyc
        exact isCyclic_of_surjective
          ((Subgroup.equivMapOfInjective L (U_pre P).subtype Subtype.val_injective).trans
            (MulEquiv.subgroupCongr hmap)).symm.toMonoidHom
          ((Subgroup.equivMapOfInjective L (U_pre P).subtype Subtype.val_injective).trans
            (MulEquiv.subgroupCongr hmap)).symm.surjective
      exact ⟨L, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc⟩), hmap⟩
    · intro L _
      have hcardL : Nat.card (L.map (U_pre P).subtype) = Nat.card L :=
        Nat.card_congr (Subgroup.equivMapOfInjective L (U_pre P).subtype Subtype.val_injective).symm
      rw [hcardL]
  have hodd_sum_id :
      ∑ P : Sylow 3 (G ⧸ U), edgeCount (U_pre P) =
        (∑ H ∈ CycOdd, (Nat.card ↥H).primeFactors.card) +
          3 * (∑ H ∈ CycU, (Nat.card ↥H).primeFactors.card) := by
    have h1 : ∑ P : Sylow 3 (G ⧸ U), edgeCount (U_pre P) =
        ∑ P : Sylow 3 (G ⧸ U), ∑ H ∈ CycOdd, if H ≤ U_pre P then (Nat.card ↥H).primeFactors.card else 0 := by
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [hUpre_edges P, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    have h2 : ∀ H ∈ CycOdd,
        ∑ P : Sylow 3 (G ⧸ U), (if H ≤ U_pre P then (Nat.card ↥H).primeFactors.card else 0) =
          (Nat.card ↥H).primeFactors.card + if H ≤ U then 3 * (Nat.card ↥H).primeFactors.card else 0 := by
      intro H hH
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hodd_count H hH]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  -- Even-order edges of G: 3 * (∑ H ∈ CycU, (ω(|H|) + 1))
  have heven_ge : 3 * (∑ H ∈ CycU, ((Nat.card ↥H).primeFactors.card + 1)) ≤
      ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := by
    have hdisj : (I : Set G).PairwiseDisjoint (fun s => CycEven.filter (fun L : Subgroup G => s ∈ L)) := by
      intro s₁ hs₁ s₂ hs₂ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro L h1L h2L
      obtain ⟨hL1, hs1L⟩ := Finset.mem_filter.mp h1L
      obtain ⟨_, hs2L⟩ := Finset.mem_filter.mp h2L
      have hLcyc : IsCyclic L := (Finset.mem_filter.mp hL1).2.1
      have ho1 : orderOf s₁ = 2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
      have ho2 : orderOf s₂ = 2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
      exact hne (unique_involution_in_cyclic hLcyc ho1 ho2 hs1L hs2L)
    have hsub_even : I.biUnion (fun s => CycEven.filter (fun L : Subgroup G => s ∈ L)) ⊆ CycEven := by
      intro L hL
      obtain ⟨s, _, hLs⟩ := Finset.mem_biUnion.mp hL
      exact (Finset.mem_filter.mp hLs).1
    have hper_s : ∀ s ∈ I, ∑ H ∈ CycU, ((Nat.card ↥H).primeFactors.card + 1) ≤
        ∑ L ∈ CycEven.filter (fun L : Subgroup G => s ∈ L), (Nat.card ↥L).primeFactors.card := by
      intro s hs
      have hos : orderOf s = 2 := (Finset.mem_filter.mp hs).2
      let Qs : Subgroup G := Subgroup.zpowers s
      have hQcyc : IsCyclic Qs := Subgroup.isCyclic_zpowers s
      have hQcard' : Nat.card Qs = 2 ^ 1 := by rw [Nat.card_zpowers, hos, pow_one]
      have hU_cent : ∀ H ∈ CycU, H ≤ Subgroup.centralizer (Qs : Set G) := by
        intro H hH x hx y hy
        have hxU : x ∈ U := (Finset.mem_filter.mp hH).2 hx
        have hyS : y ∈ (S : Subgroup G) := Subgroup.zpowers_le.mpr (hI_in_S s hos) hy
        exact (hU_comm_S x hxU y hyS).symm
      let fH : Subgroup G → Subgroup G := fun H => Qs ⊔ H
      have hmem : ∀ H ∈ CycU, fH H ∈ CycEven.filter (fun L : Subgroup G => s ∈ L) := by
        intro H hH
        obtain ⟨hHodd, _⟩ := Finset.mem_filter.mp hH
        obtain ⟨_, hHcyc, hHo⟩ := Finset.mem_filter.mp hHodd
        obtain ⟨hLcyc, hLcard⟩ := sup_cyclic_two_pow_odd hQcyc hHcyc hQcard' hHo (hU_cent H hH)
        have hLnotodd : ¬ Odd (Nat.card (fH H)) := by
          rw [hLcard]
          exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_mul_right 2 _))
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc, hLnotodd⟩,
          Subgroup.mem_sup_left (Subgroup.mem_zpowers s)⟩
      have hinj : Set.InjOn fH (CycU : Set _) := by
        intro H₁ hH₁ H₂ hH₂ heq
        have h1m := Finset.mem_coe.mp hH₁
        have h2m := Finset.mem_coe.mp hH₂
        obtain ⟨_, h1cyc, h1o⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h1m).1
        obtain ⟨_, h2cyc, h2o⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h2m).1
        obtain ⟨hL1cyc, hL1card⟩ := sup_cyclic_two_pow_odd hQcyc h1cyc hQcard' h1o (hU_cent H₁ h1m)
        obtain ⟨_, hL2card⟩ := sup_cyclic_two_pow_odd hQcyc h2cyc hQcard' h2o (hU_cent H₂ h2m)
        have hcards : Nat.card H₁ = Nat.card H₂ := by
          have hc := congrArg (fun L : Subgroup G => Nat.card ↥L) heq
          rw [hL1card, hL2card] at hc
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 1) hc
        have heq' : Qs ⊔ H₁ = Qs ⊔ H₂ := heq
        exact subgroup_card_eq_imp_eq_of_isCyclic hL1cyc le_sup_right (le_sup_right.trans heq'.symm.le) hcards
      have hval : ∀ H ∈ CycU, ((Nat.card ↥H).primeFactors.card + 1) = (Nat.card ↥(fH H)).primeFactors.card := by
        intro H hH
        obtain ⟨_, hHcyc, hHo⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hH).1
        obtain ⟨_, hLcard⟩ := sup_cyclic_two_pow_odd hQcyc hHcyc hQcard' hHo (hU_cent H hH)
        have h2H : ¬ 2 ∣ Nat.card H := fun h => (Nat.not_even_iff_odd.mpr hHo) (even_iff_two_dvd.mpr h)
        rw [hLcard, primeFactors_prime_pow_mul_card Nat.prime_two h2H Nat.card_pos, if_neg (by decide)]
      calc ∑ H ∈ CycU, ((Nat.card ↥H).primeFactors.card + 1)
          = ∑ H ∈ CycU, (Nat.card ↥(fH H)).primeFactors.card := Finset.sum_congr rfl hval
        _ = ∑ L ∈ CycU.image fH, (Nat.card ↥L).primeFactors.card :=
            (Finset.sum_image (f := fun L : Subgroup G => (Nat.card ↥L).primeFactors.card)
              (fun a ha b hb h => hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)).symm
        _ ≤ ∑ L ∈ CycEven.filter (fun L : Subgroup G => s ∈ L), (Nat.card ↥L).primeFactors.card :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmem)
    calc 3 * (∑ H ∈ CycU, ((Nat.card ↥H).primeFactors.card + 1))
        = ∑ _s ∈ I, (∑ H ∈ CycU, ((Nat.card ↥H).primeFactors.card + 1)) := by
            rw [Finset.sum_const, hI_card, smul_eq_mul]
      _ ≤ ∑ s ∈ I, ∑ L ∈ CycEven.filter (fun L : Subgroup G => s ∈ L), (Nat.card ↥L).primeFactors.card :=
            Finset.sum_le_sum hper_s
      _ = ∑ L ∈ I.biUnion (fun s => CycEven.filter (fun L : Subgroup G => s ∈ L)),
            (Nat.card ↥L).primeFactors.card := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := Finset.sum_le_sum_of_subset hsub_even
  -- Lower bounds from Amiri on each U_pre P and on U
  have hUpre_B : ∀ P : Sylow 3 (G ⧸ U),
      ∑ d ∈ (3 * c).divisors, d.primeFactors.card ≤ edgeCount (U_pre P) := by
    intro P
    have hB := odd_cyclic_edges_ge_B h1 h2 (U_pre P) (b := 0) (by simpa using hUpre_card P) hm_odd
    rw [edgeCount_eq_sum_cyclic]
    refine hB.trans ?_
    exact Finset.sum_le_sum_of_subset fun L hL =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2.1⟩
  have hsum_Upre_ge : 4 * (∑ d ∈ (3 * c).divisors, d.primeFactors.card) ≤
      ∑ P : Sylow 3 (G ⧸ U), edgeCount (U_pre P) := by
    calc 4 * (∑ d ∈ (3 * c).divisors, d.primeFactors.card)
        = ∑ _P : Sylow 3 (G ⧸ U), (∑ d ∈ (3 * c).divisors, d.primeFactors.card) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hn3_eq4, smul_eq_mul]
      _ ≤ ∑ P : Sylow 3 (G ⧸ U), edgeCount (U_pre P) := Finset.sum_le_sum fun P _ => hUpre_B P
  have hCycU_ge_T : c.divisors.card ≤ CycU.card := by
    have hT := odd_cyclic_count_ge_T h1 h2 U (b := 0) (by simpa using hUcard) hc
    refine hT.trans ?_
    have hinj_card : ((Finset.univ : Finset (Subgroup U)).filter (fun L : Subgroup U => IsCyclic ↥L ∧ Odd (Nat.card ↥L))).card ≤
        CycU.card := by
      have hsub : ((Finset.univ : Finset (Subgroup U)).filter (fun L : Subgroup U => IsCyclic ↥L ∧ Odd (Nat.card ↥L))).image
          (fun L => L.map U.subtype) ⊆ CycU := by
        intro H hH
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hH
        obtain ⟨_, hLcyc, hLodd⟩ := Finset.mem_filter.mp hL
        have hcardL : Nat.card (L.map U.subtype) = Nat.card L :=
          Nat.card_congr (Subgroup.equivMapOfInjective L U.subtype Subtype.val_injective).symm
        have hLcyc' : IsCyclic (L.map U.subtype) := by
          have : IsCyclic L := hLcyc
          exact isCyclic_of_surjective
            (Subgroup.equivMapOfInjective L U.subtype Subtype.val_injective).toMonoidHom
            (Subgroup.equivMapOfInjective L U.subtype Subtype.val_injective).surjective
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc', by rwa [hcardL]⟩, ?_⟩
        rintro x ⟨y, _, rfl⟩; exact y.2
      calc ((Finset.univ : Finset (Subgroup U)).filter (fun L : Subgroup U => IsCyclic ↥L ∧ Odd (Nat.card ↥L))).card
          = (((Finset.univ : Finset (Subgroup U)).filter (fun L : Subgroup U => IsCyclic ↥L ∧ Odd (Nat.card ↥L))).image
              (fun L => L.map U.subtype)).card :=
              (Finset.card_image_of_injective _ (Subgroup.map_injective U.subtype_injective)).symm
        _ ≤ CycU.card := Finset.card_le_card hsub
    exact hinj_card
  -- Final assembly
  have hedge_split : edgeCount G =
      (∑ H ∈ CycOdd, (Nat.card ↥H).primeFactors.card) +
        (∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card) := by
    rw [edgeCount_eq_sum_cyclic]
    have hCyc : (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L) =
        CycOdd ∪ CycEven := by
      ext L; simp only [CycOdd, CycEven, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint CycOdd CycEven := by
      rw [Finset.disjoint_left]
      intro L h1L h2L
      exact (Finset.mem_filter.mp h2L).2.2 (Finset.mem_filter.mp h1L).2.2
    rw [hCyc, Finset.sum_union hdisj]
  have hCycU_sum : ∑ H ∈ CycU, ((Nat.card ↥H).primeFactors.card + 1) =
      (∑ H ∈ CycU, (Nat.card ↥H).primeFactors.card) + CycU.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hmain_ge : 4 * (∑ d ∈ (3 * c).divisors, d.primeFactors.card) + 3 * c.divisors.card ≤ edgeCount G := by
    rw [hCycU_sum] at heven_ge
    omega
  have hT_le : (3 * c).divisors.card ≤ 2 * c.divisors.card := T_prime_mul_le (by decide : Nat.Prime 3) hc0
  have hB_ge : c.divisors.card ≤ ∑ d ∈ (3 * c).divisors, d.primeFactors.card := B_three_mul_ge_T hc0
  have htarget : edgeCount (Multiplicative (ZMod (Nat.card G))) =
      3 * (∑ d ∈ (3 * c).divisors, d.primeFactors.card) + 2 * (3 * c).divisors.card := by
    have h2pow : Nat.card G = 2 ^ 2 * (3 * c) := by linarith
    rw [h2pow, edgeCount_zmod_two_pow_mul hm_odd, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    ring
  rw [htarget]
  omega

private lemma klein_four_case (h1 : H1) (h2 : H2)
    (G : Type) [Group G] [Fintype G]
    {m : ℕ} (hcard : Nat.card G = 4 * m) (hm : Odd m)
    (S : Sylow 2 G) (hSnc : ¬ IsCyclic S) :
    edgeCount (Multiplicative (ZMod (Nat.card G))) ≤ edgeCount G := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hScard : Nat.card S = 4 := by simpa using sylow_two_card (a := 2) (by simpa using hcard) hm S
  let I : Finset G := Finset.univ.filter (fun x => orderOf x = 2)
  let I_S : Finset G := Finset.univ.filter (fun x => x ∈ (S : Subgroup G) ∧ orderOf x = 2)
  have hIS_card : I_S.card = 3 := klein_four_involutions_card hScard hSnc
  obtain ⟨s0, hs0_mem⟩ := Finset.card_pos.mp (by omega : 0 < I_S.card)
  have hos0 : orderOf s0 = 2 := (Finset.mem_filter.mp hs0_mem).2.2
  let Cl0 : Finset G := Finset.univ.image (fun g : G => g * s0 * g⁻¹)
  obtain ⟨c0, hC0card, hq0c0, hc0_odd, hq0_odd⟩ := involution_centralizer_split hcard hm S hSnc hos0
  have hc0_pos : 0 < c0 := Nat.pos_of_ne_zero (by rintro rfl; simp at hc0_odd)
  have htarget : edgeCount (Multiplicative (ZMod (Nat.card G))) =
      (∑ d ∈ m.divisors, d.primeFactors.card) + 2 * (∑ d ∈ m.divisors, (d.primeFactors.card + 1)) := by
    have h2pow : Nat.card G = 2 ^ 2 * m := by linarith
    rw [h2pow, edgeCount_zmod_two_pow_mul hm]
  let CycOdd : Finset (Subgroup G) :=
    (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L ∧ Odd (Nat.card ↥L))
  let CycEven : Finset (Subgroup G) :=
    (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L ∧ ¬ Odd (Nat.card ↥L))
  have hedge_split : edgeCount G =
      (∑ L ∈ CycOdd, (Nat.card ↥L).primeFactors.card) +
        (∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card) := by
    rw [edgeCount_eq_sum_cyclic]
    have hCyc : (Finset.univ : Finset (Subgroup G)).filter (fun L : Subgroup G => IsCyclic ↥L) =
        CycOdd ∪ CycEven := by
      ext L; simp only [CycOdd, CycEven, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint CycOdd CycEven := by
      rw [Finset.disjoint_left]
      intro L h1L h2L
      exact (Finset.mem_filter.mp h2L).2.2 (Finset.mem_filter.mp h1L).2.2
    rw [hCyc, Finset.sum_union hdisj]
  have hodd_ge : ∑ d ∈ m.divisors, d.primeFactors.card ≤ ∑ L ∈ CycOdd, (Nat.card ↥L).primeFactors.card :=
    odd_cyclic_edges_ge_B h1 h2 G (b := 2) (by simpa using hcard) hm
  by_cases htwo : ∃ s1 ∈ I, s1 ∉ Cl0
  · -- Two or more involution classes
    obtain ⟨s1, hs1I, hs1not⟩ := htwo
    have hos1 : orderOf s1 = 2 := (Finset.mem_filter.mp hs1I).2
    let Cl1 : Finset G := Finset.univ.image (fun g : G => g * s1 * g⁻¹)
    obtain ⟨c1, hC1card, hq1c1, hc1_odd, hq1_odd⟩ := involution_centralizer_split hcard hm S hSnc hos1
    have hc1_pos : 0 < c1 := Nat.pos_of_ne_zero (by rintro rfl; simp at hc1_odd)
    have hCl_disj : Disjoint Cl0 Cl1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp hx0
      obtain ⟨g1, _, hgx⟩ := Finset.mem_image.mp hx1
      apply hs1not
      refine Finset.mem_image.mpr ⟨g1⁻¹ * g0, Finset.mem_univ _, ?_⟩
      have := congrArg (fun w => g1⁻¹ * w * g1) hgx
      simpa [mul_assoc] using this.symm
    let E0 := Cl0.biUnion (fun t => CycEven.filter (fun L : Subgroup G => t ∈ L))
    let E1 := Cl1.biUnion (fun t => CycEven.filter (fun L : Subgroup G => t ∈ L))
    have hE_disj : Disjoint E0 E1 := by
      rw [Finset.disjoint_left]
      intro L hL0 hL1
      obtain ⟨t0, ht0, hLt0⟩ := Finset.mem_biUnion.mp hL0
      obtain ⟨t1, ht1, hLt1⟩ := Finset.mem_biUnion.mp hL1
      obtain ⟨hLcyc0, ht0L⟩ := Finset.mem_filter.mp hLt0
      obtain ⟨_, ht1L⟩ := Finset.mem_filter.mp hLt1
      have hLcyc : IsCyclic L := (Finset.mem_filter.mp hLcyc0).2.1
      obtain ⟨g0, _, rfl⟩ := Finset.mem_image.mp ht0
      obtain ⟨g1, _, rfl⟩ := Finset.mem_image.mp ht1
      have ho0 : orderOf (g0 * s0 * g0⁻¹) = 2 := by
        simpa [MulAut.conj_apply] using (MulAut.conj g0).orderOf_eq s0 |>.trans hos0
      have ho1 : orderOf (g1 * s1 * g1⁻¹) = 2 := by
        simpa [MulAut.conj_apply] using (MulAut.conj g1).orderOf_eq s1 |>.trans hos1
      have heq := unique_involution_in_cyclic hLcyc ho0 ho1 ht0L ht1L
      exact Finset.disjoint_left.mp hCl_disj ht0 (heq ▸ ht1)
    have hE0_sub : E0 ⊆ CycEven := fun L hL => by
      obtain ⟨_, _, hLt⟩ := Finset.mem_biUnion.mp hL; exact (Finset.mem_filter.mp hLt).1
    have hE1_sub : E1 ⊆ CycEven := fun L hL => by
      obtain ⟨_, _, hLt⟩ := Finset.mem_biUnion.mp hL; exact (Finset.mem_filter.mp hLt).1
    have hE0_eq : E0 = Cl0.biUnion (fun t => (Finset.univ : Finset (Subgroup G)).filter
        (fun L : Subgroup G => IsCyclic ↥L ∧ ¬ Odd (Nat.card ↥L) ∧ t ∈ L)) := by
      ext L; simp [E0, CycEven, and_assoc]
    have hE1_eq : E1 = Cl1.biUnion (fun t => (Finset.univ : Finset (Subgroup G)).filter
        (fun L : Subgroup G => IsCyclic ↥L ∧ ¬ Odd (Nat.card ↥L) ∧ t ∈ L)) := by
      ext L; simp [E1, CycEven, and_assoc]
    have h0_ge : ∑ d ∈ m.divisors, (d.primeFactors.card + 1) ≤ ∑ L ∈ E0, (Nat.card ↥L).primeFactors.card := by
      rw [hE0_eq]
      calc ∑ d ∈ m.divisors, (d.primeFactors.card + 1)
          = ∑ d ∈ (Cl0.card * c0).divisors, (d.primeFactors.card + 1) := by rw [hq0c0]
        _ ≤ Cl0.card * (∑ d ∈ c0.divisors, (d.primeFactors.card + 1)) := F_odd_mul_le hq0_odd hc0_pos
        _ ≤ _ := class_even_edges_ge h1 h2 hos0 hC0card hc0_odd
    have h1_ge : ∑ d ∈ m.divisors, (d.primeFactors.card + 1) ≤ ∑ L ∈ E1, (Nat.card ↥L).primeFactors.card := by
      rw [hE1_eq]
      calc ∑ d ∈ m.divisors, (d.primeFactors.card + 1)
          = ∑ d ∈ (Cl1.card * c1).divisors, (d.primeFactors.card + 1) := by rw [hq1c1]
        _ ≤ Cl1.card * (∑ d ∈ c1.divisors, (d.primeFactors.card + 1)) := F_odd_mul_le hq1_odd hc1_pos
        _ ≤ _ := class_even_edges_ge h1 h2 hos1 hC1card hc1_odd
    have heven_ge : 2 * (∑ d ∈ m.divisors, (d.primeFactors.card + 1)) ≤ ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := by
      calc 2 * (∑ d ∈ m.divisors, (d.primeFactors.card + 1))
          ≤ (∑ L ∈ E0, (Nat.card ↥L).primeFactors.card) + (∑ L ∈ E1, (Nat.card ↥L).primeFactors.card) := by omega
        _ = ∑ L ∈ E0 ∪ E1, (Nat.card ↥L).primeFactors.card := (Finset.sum_union hE_disj).symm
        _ ≤ ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := Finset.sum_le_sum_of_subset (Finset.union_subset hE0_sub hE1_sub)
    rw [htarget, hedge_split]
    omega
  · -- Single conjugacy class of involutions: I = Cl0
    push Not at htwo
    have hI_eq_Cl0 : I = Cl0 := by
      apply Finset.Subset.antisymm htwo
      intro x hx
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [MulAut.conj_apply] using (MulAut.conj g).orderOf_eq s0 |>.trans hos0
    have hsingle : ∀ s t : G, orderOf s = 2 → orderOf t = 2 → ∃ g : G, g * s * g⁻¹ = t := by
      intro s t hs ht
      have hsCl : s ∈ Cl0 := hI_eq_Cl0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
      have htCl : t ∈ Cl0 := hI_eq_Cl0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
      obtain ⟨g1, _, rfl⟩ := Finset.mem_image.mp hsCl
      obtain ⟨g2, _, rfl⟩ := Finset.mem_image.mp htCl
      exact ⟨g2 * g1⁻¹, by group⟩
    have hcent_all : ∀ s : G, orderOf s = 2 → Nat.card (Subgroup.centralizer ({s} : Set G)) = 4 * c0 := by
      intro s hs
      obtain ⟨g, rfl⟩ := hsingle s0 s hos0 hs
      rw [card_centralizer_conj_elem s0 g, hC0card]
    have hq_ge3 : 3 ≤ Cl0.card := by
      have hsub : I_S ⊆ I := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩
      rw [← hI_eq_Cl0, ← hIS_card]
      exact Finset.card_le_card hsub
    have heven_class_ge : Cl0.card * (∑ d ∈ c0.divisors, (d.primeFactors.card + 1)) ≤
        ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := by
      refine (class_even_edges_ge h1 h2 hos0 hC0card hc0_odd).trans ?_
      refine Finset.sum_le_sum_of_subset ?_
      intro L hL
      obtain ⟨_, _, hLt⟩ := Finset.mem_biUnion.mp hL
      obtain ⟨_, hLcyc, hLno, _⟩ := Finset.mem_filter.mp hLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLcyc, hLno⟩
    have hq0c0' : Cl0.card * c0 = m := hq0c0
    by_cases hsmall : Cl0.card = 3 ∨ Cl0.card = 5 ∨ Cl0.card = 9 ∨ Cl0.card = 15
    · rcases hsmall with hq3 | hq5 | hq9 | hq15
      · have hm3 : m = 3 * c0 := by rw [← hq0c0', hq3]
        exact klein_four_q3_case h1 h2 (by linarith) hc0_odd S hSnc hsingle
          (by change I.card = 3; rw [hI_eq_Cl0, hq3]) hcent_all
      · exact (klein_four_q5_impossible hcard hm S hSnc hsingle (by change I.card = 5; rw [hI_eq_Cl0, hq5])).elim
      · by_cases hc1 : c0 = 1
        · have hm9 : m = 9 := by rw [← hq0c0', hq9, hc1, mul_one]
          exact (klein_four_q9_c1_impossible (by linarith) S hSnc hsingle
            (fun s hs => by rw [hcent_all s hs, hc1, mul_one])).elim
        · have hF9 := F_nine_mul_le hc0_pos
          have hT3 := three_mul_T_le_two_mul_F (show 1 < c0 by omega)
          have hm9 : m = 9 * c0 := by rw [← hq0c0', hq9]
          rw [htarget, hedge_split, hm9]
          rw [hm9] at hodd_ge
          rw [hq9] at heven_class_ge
          omega
      · by_cases hc1 : c0 = 1
        · have hm15 : m = 15 := by rw [← hq0c0', hq15, hc1, mul_one]
          exact klein_four_q15_c1_case (by linarith) S hSnc (by change I.card = 15; rw [hI_eq_Cl0, hq15])
            (fun s hs => by rw [hcent_all s hs, hc1, mul_one])
        · have hF15 := F_fifteen_mul_le hc0_pos
          have hT3 := three_mul_T_le_two_mul_F (show 1 < c0 by omega)
          have hm15 : m = 15 * c0 := by rw [← hq0c0', hq15]
          rw [htarget, hedge_split, hm15]
          rw [hm15] at hodd_ge
          rw [hq15] at heven_class_ge
          omega
    · push Not at hsmall
      have h2Fq : 2 * (∑ d ∈ Cl0.card.divisors, (d.primeFactors.card + 1)) ≤ Cl0.card :=
        two_mul_F_le_of_odd_not_mem hq0_odd hq_ge3 hsmall.1 hsmall.2.1 hsmall.2.2.1 hsmall.2.2.2
      have hq0_pos : 0 < Cl0.card := by omega
      have hFmul : ∑ d ∈ m.divisors, (d.primeFactors.card + 1) ≤
          (∑ r ∈ Cl0.card.divisors, (r.primeFactors.card + 1)) *
            (∑ s ∈ c0.divisors, (s.primeFactors.card + 1)) := by
        rw [← hq0c0']
        exact F_mul_le_mul hq0_pos hc0_pos
      have heven_ge : 2 * (∑ d ∈ m.divisors, (d.primeFactors.card + 1)) ≤
          ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := by
        calc 2 * (∑ d ∈ m.divisors, (d.primeFactors.card + 1))
            ≤ (2 * (∑ r ∈ Cl0.card.divisors, (r.primeFactors.card + 1))) *
                (∑ s ∈ c0.divisors, (s.primeFactors.card + 1)) := by
                rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hFmul
          _ ≤ Cl0.card * (∑ s ∈ c0.divisors, (s.primeFactors.card + 1)) := Nat.mul_le_mul_right _ h2Fq
          _ ≤ ∑ L ∈ CycEven, (Nat.card ↥L).primeFactors.card := heven_class_ge
      rw [htarget, hedge_split]
      omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2302_05784.main := by
  intro h1 h2 G _ _ hGeven
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨a, m, hcard, hm⟩ := card_two_part_split (Nat.card_pos (α := G))
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have h0 : a = 0 := by omega
    rw [h0, pow_zero, one_mul] at hcard
    rw [hcard] at hGeven
    exact (Nat.not_even_iff_odd.mpr hm) hGeven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S⟩ : Nonempty (Sylow 2 G) := inferInstance
  by_cases hScyc : IsCyclic S
  · exact cyclic_sylow_two_case h1 h2 G hcard ha1 hm S hScyc
  · by_cases ha3 : 3 ≤ a
    · exact noncyclic_ge_three_case h1 h2 G hcard ha3 hm S hScyc
    · have ha2 : a = 2 := by
        by_contra hne2
        have ha_eq1 : a = 1 := by omega
        have hScard : Nat.card S = 2 := by
          have := sylow_two_card hcard hm S
          rwa [ha_eq1, pow_one] at this
        exact hScyc (isCyclic_of_prime_card (p := 2) hScard)
      have h4m : Nat.card G = 4 * m := by rw [hcard, ha2]; ring
      exact klein_four_case h1 h2 G h4m hm S hScyc

end OMA.R_arxiv_2302_05784_R2
