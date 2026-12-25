import FormalConjectures.ErdosProblems.«168»

-- Reduction Erdos168.erdos_168.parts.ii.R2 of Erdős Problem 168 — ii
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
# Graham–Spencer–Witsenhausen 3-Smooth Reduction & Li–Li–Yang Closed-Form Bridge

Proves unconditionally the full Graham–Spencer–Witsenhausen (1977) multiplicative-ray theorem:
1. Every `n ∈ {1, ..., N}` factors uniquely as `m * 2^a * 3^b` with `gcd(m, 6) = 1`, splitting
   `Erdos168.F N` across independent 3-smooth rays:
   `F N = ∑_{m ≤ N, gcd(m, 6) = 1} g (N / m)`.
2. Abel summation, the coprime-to-6 count estimate `|C(X) - X/3| ≤ 2/3`, the 3-smooth count bound
   `|S3(N)| ≤ (log_2 N + 1)^2 = o(N)`, and `∑_{a,b ≥ 0} 2^(-a) 3^(-b) = 3` prove convergence:
   `Filter.Tendsto (fun N => (F N : ℝ) / N) atTop (𝓝 (1 - (1 / 3) * ∑' s, (tau s - tau (s - 1)) / s))`,
   where `tau t = |S3(t)| - g(t)` is the minimum corner hitting-set size of the 3-smooth staircase.

This reduces `Erdos168.erdos_168.parts.ii` (`Irrational (limsup (F N / N))`) to two orthogonal steps:
- `H1`: Exact 3-colour closed-form formula for `tau t` (Li–Li–Yang, arXiv:2612.11149):
  `tau t = min_{c ∈ {0,1,2}} (N_c(t) - γ_c(t))` for every `t : ℕ`, purely finite combinatorics.
- `H2`: Irrationality of the resulting explicit closed-form 3-smooth series
  `1 - (1 / 3) * ∑' s : ℕ, ((phi s : ℝ) - phi (s - 1)) / s`, free of `F`, `limsup`, and hitting sets.
-/

namespace OMA.R_Erdos168_erdos_168_parts_ii_R2

open Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ t : ℕ,
    let S3 : Finset ℕ := (Finset.Icc 1 t).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)
    let tau : ℕ := S3.card - (S3.powerset.filter Erdos168.NonTernary).sup Finset.card
    let ell (b : ℕ) : ℕ := if 3 ^ b ≤ t then Nat.log 2 (t / 3 ^ b) + 1 else 0
    let Nc (c : ℕ) : ℕ := ∑ b ∈ Finset.range (t + 1), (ell b + 2 - (c + b) % 3) / 3
    let gam (c : ℕ) : ℕ :=
      let d0 := ell 0 - ell 1
      let d1 := ell 1 - ell 2
      let d2 := ell 2 - ell 3
      if (d0 = 2 ∧ c = (ell 0 - 1) % 3) ∨
         (d0 = 1 ∧ d1 = 2 ∧ d2 = 2 ∧ c = ell 0 % 3) then 1 else 0
    tau = min (Nc 0 - gam 0) (min (Nc 1 - gam 1) (Nc 2 - gam 2))

def H2 : Prop :=
  let ell (t b : ℕ) : ℕ := if 3 ^ b ≤ t then Nat.log 2 (t / 3 ^ b) + 1 else 0
  let Nc (t c : ℕ) : ℕ := ∑ b ∈ Finset.range (t + 1), (ell t b + 2 - (c + b) % 3) / 3
  let gam (t c : ℕ) : ℕ :=
    let d0 := ell t 0 - ell t 1
    let d1 := ell t 1 - ell t 2
    let d2 := ell t 2 - ell t 3
    if (d0 = 2 ∧ c = (ell t 0 - 1) % 3) ∨
       (d0 = 1 ∧ d1 = 2 ∧ d2 = 2 ∧ c = ell t 0 % 3) then 1 else 0
  let phi (t : ℕ) : ℕ := min (Nc t 0 - gam t 0) (min (Nc t 1 - gam t 1) (Nc t 2 - gam t 2))
  Irrational (1 - (1 / 3 : ℝ) * ∑' s : ℕ, (((phi s : ℝ) - (phi (s - 1) : ℝ)) / (s : ℝ)))

section Helpers

private lemma coprime_six_iff (m : ℕ) : Nat.Coprime m 6 ↔ ¬ (2 ∣ m) ∧ ¬ (3 ∣ m) := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right,
    Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 2)),
    Nat.coprime_comm.trans (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3))]

private lemma coprime_six_mod (m : ℕ) : Nat.Coprime m 6 ↔ m % 6 = 1 ∨ m % 6 = 5 := by
  rw [coprime_six_iff]
  omega

private lemma factor_23_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ m a b : ℕ, 1 ≤ m ∧ Nat.Coprime m 6 ∧ n = m * (2 ^ a * 3 ^ b) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      have hk1 : 1 ≤ k := by omega
      have hlt : k < 2 * k := by omega
      obtain ⟨m, a, b, hm1, hmc, hkm⟩ := ih k hlt hk1
      refine ⟨m, a + 1, b, hm1, hmc, ?_⟩
      rw [hkm, pow_succ]
      ring
    · by_cases h3 : 3 ∣ n
      · obtain ⟨k, rfl⟩ := h3
        have hk1 : 1 ≤ k := by omega
        have hlt : k < 3 * k := by omega
        obtain ⟨m, a, b, hm1, hmc, hkm⟩ := ih k hlt hk1
        refine ⟨m, a, b + 1, hm1, hmc, ?_⟩
        rw [hkm, pow_succ]
        ring
      · refine ⟨n, 0, 0, hn, (coprime_six_iff n).2 ⟨h2, h3⟩, ?_⟩
        simp

private lemma not_two_dvd_mul_pow3 {m b : ℕ} (hm : Nat.Coprime m 6) : ¬ (2 ∣ m * 3 ^ b) := by
  intro hd
  rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 2)).1 hd with h1 | h2
  · exact ((coprime_six_iff m).1 hm).1 h1
  · have h23 : 2 ∣ 3 := (Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 2)) h2
    omega

private lemma factor_23_unique {m1 m2 a1 a2 b1 b2 : ℕ}
    (hm1 : Nat.Coprime m1 6) (hm2 : Nat.Coprime m2 6)
    (heq : m1 * (2 ^ a1 * 3 ^ b1) = m2 * (2 ^ a2 * 3 ^ b2)) :
    m1 = m2 ∧ a1 = a2 ∧ b1 = b2 := by
  have ha : a1 = a2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : 2 ^ a1 * (m1 * 3 ^ b1) = 2 ^ a1 * (m2 * (2 ^ (a2 - a1) * 3 ^ b2)) := by
        have hpow : 2 ^ a2 = 2 ^ a1 * 2 ^ (a2 - a1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        calc 2 ^ a1 * (m1 * 3 ^ b1) = m1 * (2 ^ a1 * 3 ^ b1) := by ring
          _ = m2 * (2 ^ a2 * 3 ^ b2) := heq
          _ = 2 ^ a1 * (m2 * (2 ^ (a2 - a1) * 3 ^ b2)) := by rw [hpow]; ring
      have hcan : m1 * 3 ^ b1 = m2 * (2 ^ (a2 - a1) * 3 ^ b2) :=
        Nat.eq_of_mul_eq_mul_left (by positivity) hmul
      have hd2 : 2 ∣ m1 * 3 ^ b1 := by
        rw [hcan]
        have hpos : 1 ≤ a2 - a1 := by omega
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
      exact not_two_dvd_mul_pow3 hm1 hd2
    · have hmul : 2 ^ a2 * (m2 * 3 ^ b2) = 2 ^ a2 * (m1 * (2 ^ (a1 - a2) * 3 ^ b1)) := by
        have hpow : 2 ^ a1 = 2 ^ a2 * 2 ^ (a1 - a2) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        calc 2 ^ a2 * (m2 * 3 ^ b2) = m2 * (2 ^ a2 * 3 ^ b2) := by ring
          _ = m1 * (2 ^ a1 * 3 ^ b1) := heq.symm
          _ = 2 ^ a2 * (m1 * (2 ^ (a1 - a2) * 3 ^ b1)) := by rw [hpow]; ring
      have hcan : m2 * 3 ^ b2 = m1 * (2 ^ (a1 - a2) * 3 ^ b1) :=
        Nat.eq_of_mul_eq_mul_left (by positivity) hmul
      have hd2 : 2 ∣ m2 * 3 ^ b2 := by
        rw [hcan]
        have hpos : 1 ≤ a1 - a2 := by omega
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) _
      exact not_two_dvd_mul_pow3 hm2 hd2
  subst ha
  have heq3 : m1 * 3 ^ b1 = m2 * 3 ^ b2 := by
    have hmul : 2 ^ a1 * (m1 * 3 ^ b1) = 2 ^ a1 * (m2 * 3 ^ b2) := by
      calc 2 ^ a1 * (m1 * 3 ^ b1) = m1 * (2 ^ a1 * 3 ^ b1) := by ring
        _ = m2 * (2 ^ a1 * 3 ^ b2) := heq
        _ = 2 ^ a1 * (m2 * 3 ^ b2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hb : b1 = b2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul : 3 ^ b1 * m1 = 3 ^ b1 * (m2 * 3 ^ (b2 - b1)) := by
        have hpow : 3 ^ b2 = 3 ^ b1 * 3 ^ (b2 - b1) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        calc 3 ^ b1 * m1 = m1 * 3 ^ b1 := by ring
          _ = m2 * 3 ^ b2 := heq3
          _ = 3 ^ b1 * (m2 * 3 ^ (b2 - b1)) := by rw [hpow]; ring
      have hcan : m1 = m2 * 3 ^ (b2 - b1) := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
      have hd3 : 3 ∣ m1 := by
        rw [hcan]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      exact ((coprime_six_iff m1).1 hm1).2 hd3
    · have hmul : 3 ^ b2 * m2 = 3 ^ b2 * (m1 * 3 ^ (b1 - b2)) := by
        have hpow : 3 ^ b1 = 3 ^ b2 * 3 ^ (b1 - b2) := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        calc 3 ^ b2 * m2 = m2 * 3 ^ b2 := by ring
          _ = m1 * 3 ^ b1 := heq3.symm
          _ = 3 ^ b2 * (m1 * 3 ^ (b1 - b2)) := by rw [hpow]; ring
      have hcan : m2 = m1 * 3 ^ (b1 - b2) := Nat.eq_of_mul_eq_mul_left (by positivity) hmul
      have hd3 : 3 ∣ m2 := by
        rw [hcan]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      exact ((coprime_six_iff m2).1 hm2).2 hd3
  subst hb
  have hm : m1 = m2 := Nat.eq_of_mul_eq_mul_right (by positivity) heq3
  exact ⟨hm, rfl, rfl⟩

private lemma factor_23_s_unique {m1 m2 s1 s2 : ℕ}
    (hm1 : Nat.Coprime m1 6) (hm2 : Nat.Coprime m2 6)
    (hs1 : ∃ a b : ℕ, s1 = 2 ^ a * 3 ^ b) (hs2 : ∃ a b : ℕ, s2 = 2 ^ a * 3 ^ b)
    (heq : m1 * s1 = m2 * s2) : m1 = m2 ∧ s1 = s2 := by
  obtain ⟨a1, b1, rfl⟩ := hs1
  obtain ⟨a2, b2, rfl⟩ := hs2
  obtain ⟨hm, ha, hb⟩ := factor_23_unique hm1 hm2 heq
  exact ⟨hm, by rw [ha, hb]⟩

private lemma F_eq_sum_g (N : ℕ) :
    Erdos168.F N =
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m 6),
        (((Finset.Icc 1 (N / m)).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).powerset.filter
          Erdos168.NonTernary).sup Finset.card := by
  let S3 (t : ℕ) : Finset ℕ := (Finset.Icc 1 t).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)
  let g (t : ℕ) : ℕ := ((S3 t).powerset.filter Erdos168.NonTernary).sup Finset.card
  let MN : Finset ℕ := (Finset.Icc 1 N).filter (fun m => Nat.Coprime m 6)
  change Erdos168.F N = ∑ m ∈ MN, g (N / m)
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro S hS
    rw [Erdos168.mem_IntervalNonTernarySets_iff] at hS
    let Sm (m : ℕ) : Finset ℕ := (S3 (N / m)).filter (fun s => m * s ∈ S)
    have hsub : S ⊆ MN.biUnion (fun m => (Sm m).image (fun s => m * s)) := by
      intro n hn
      have hnIcc := hS.2 hn
      rw [Finset.mem_Icc] at hnIcc
      obtain ⟨m, a, b, hm1, hmc, hnm⟩ := factor_23_exists n hnIcc.1
      have hspos : 1 ≤ 2 ^ a * 3 ^ b := Nat.succ_le_of_lt (by positivity)
      have hmle : m ≤ N := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ m * (2 ^ a * 3 ^ b) := Nat.mul_le_mul_left m hspos
          _ = n := hnm.symm
          _ ≤ N := hnIcc.2
      have hsle : 2 ^ a * 3 ^ b ≤ N / m := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        rw [mul_comm, ← hnm]
        exact hnIcc.2
      rw [Finset.mem_biUnion]
      refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm1, hmle⟩, hmc⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨2 ^ a * 3 ^ b, ?_, hnm.symm⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hspos, hsle⟩, ⟨a, b, rfl⟩⟩, ?_⟩
      rwa [← hnm]
    calc S.card
        ≤ (MN.biUnion (fun m => (Sm m).image (fun s => m * s))).card := Finset.card_le_card hsub
      _ ≤ ∑ m ∈ MN, ((Sm m).image (fun s => m * s)).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ MN, (Sm m).card := Finset.sum_le_sum (fun m _ => Finset.card_image_le)
      _ ≤ ∑ m ∈ MN, g (N / m) := by
        refine Finset.sum_le_sum ?_
        intro m _
        have hmem : Sm m ∈ (S3 (N / m)).powerset.filter Erdos168.NonTernary := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro x
          by_cases hx1 : x ∈ Sm m
          · by_cases hx2 : 2 * x ∈ Sm m
            · right; right
              intro hx3
              have h1 : m * x ∈ S := (Finset.mem_filter.1 hx1).2
              have h2 : 2 * (m * x) ∈ S := by
                have := (Finset.mem_filter.1 hx2).2
                rwa [show m * (2 * x) = 2 * (m * x) by ring] at this
              have h3 : 3 * (m * x) ∈ S := by
                have := (Finset.mem_filter.1 hx3).2
                rwa [show m * (3 * x) = 3 * (m * x) by ring] at this
              rcases hS.1 (m * x) with c1 | c2 | c3
              · exact c1 h1
              · exact c2 h2
              · exact c3 h3
            · exact Or.inr (Or.inl hx2)
          · exact Or.inl hx1
        exact Finset.le_sup (f := Finset.card) hmem
  · have hex : ∀ m : ℕ, ∃ A : Finset ℕ,
        A ∈ (S3 (N / m)).powerset.filter Erdos168.NonTernary ∧ A.card = g (N / m) := by
      intro m
      have hne : ((S3 (N / m)).powerset.filter Erdos168.NonTernary).Nonempty := by
        refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), ?_⟩⟩
        intro n
        exact Or.inl (Finset.notMem_empty n)
      obtain ⟨A, hAmem, hAeq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
      exact ⟨A, hAmem, hAeq.symm⟩
    choose Am hAm_mem hAm_card using hex
    let S : Finset ℕ := MN.biUnion (fun m => (Am m).image (fun s => m * s))
    have hdisj : Set.PairwiseDisjoint (MN : Set ℕ) (fun m => (Am m).image (fun s => m * s)) := by
      intro m1 hm1 m2 hm2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_image] at hx1 hx2
      obtain ⟨s1, hs1, rfl⟩ := hx1
      obtain ⟨s2, hs2, hms⟩ := hx2
      have hm1c : Nat.Coprime m1 6 := (Finset.mem_filter.1 hm1).2
      have hm2c : Nat.Coprime m2 6 := (Finset.mem_filter.1 hm2).2
      have hA1 : s1 ∈ S3 (N / m1) := Finset.mem_powerset.1 (Finset.mem_filter.1 (hAm_mem m1)).1 hs1
      have hA2 : s2 ∈ S3 (N / m2) := Finset.mem_powerset.1 (Finset.mem_filter.1 (hAm_mem m2)).1 hs2
      have hsm1 : ∃ a b : ℕ, s1 = 2 ^ a * 3 ^ b := (Finset.mem_filter.1 hA1).2
      have hsm2 : ∃ a b : ℕ, s2 = 2 ^ a * 3 ^ b := (Finset.mem_filter.1 hA2).2
      exact hne (factor_23_s_unique hm1c hm2c hsm1 hsm2 hms.symm).1
    have hScard : S.card = ∑ m ∈ MN, g (N / m) := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl ?_
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
      rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.eq_of_mul_eq_mul_left (by omega) hxy)]
      exact hAm_card m
    have hSsub : S ⊆ Finset.Icc 1 N := by
      intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨m, hm, hxm⟩ := hx
      rw [Finset.mem_image] at hxm
      obtain ⟨s, hs, rfl⟩ := hxm
      have hmI := Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1
      have hA : s ∈ S3 (N / m) := Finset.mem_powerset.1 (Finset.mem_filter.1 (hAm_mem m)).1 hs
      have hsI := Finset.mem_Icc.1 (Finset.mem_filter.1 hA).1
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · have hmpos : 0 < m := by omega
        have hspos : 0 < s := by omega
        exact Nat.succ_le_of_lt (Nat.mul_pos hmpos hspos)
      · calc m * s ≤ m * (N / m) := Nat.mul_le_mul_left m hsI.2
          _ ≤ N := Nat.mul_div_le N m
    have hSnt : Erdos168.NonTernary S := by
      intro n
      by_cases h1 : n ∈ S
      · by_cases h2 : 2 * n ∈ S
        · right; right
          intro h3
          rw [Finset.mem_biUnion] at h1 h2 h3
          obtain ⟨m1, hm1, hx1⟩ := h1
          obtain ⟨m2, hm2, hx2⟩ := h2
          obtain ⟨m3, hm3, hx3⟩ := h3
          rw [Finset.mem_image] at hx1 hx2 hx3
          obtain ⟨s1, hs1, hms1⟩ := hx1
          obtain ⟨s2, hs2, hms2⟩ := hx2
          obtain ⟨s3, hs3, hms3⟩ := hx3
          have hm1c : Nat.Coprime m1 6 := (Finset.mem_filter.1 hm1).2
          have hm2c : Nat.Coprime m2 6 := (Finset.mem_filter.1 hm2).2
          have hm3c : Nat.Coprime m3 6 := (Finset.mem_filter.1 hm3).2
          have hsm1 : ∃ a b : ℕ, s1 = 2 ^ a * 3 ^ b :=
            (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 (hAm_mem m1)).1 hs1)).2
          have hsm2 : ∃ a b : ℕ, s2 = 2 ^ a * 3 ^ b :=
            (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 (hAm_mem m2)).1 hs2)).2
          have hsm3 : ∃ a b : ℕ, s3 = 2 ^ a * 3 ^ b :=
            (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 (hAm_mem m3)).1 hs3)).2
          have hsm1_2 : ∃ a b : ℕ, 2 * s1 = 2 ^ a * 3 ^ b := by
            obtain ⟨a, b, rfl⟩ := hsm1
            exact ⟨a + 1, b, by rw [pow_succ]; ring⟩
          have hsm1_3 : ∃ a b : ℕ, 3 * s1 = 2 ^ a * 3 ^ b := by
            obtain ⟨a, b, rfl⟩ := hsm1
            exact ⟨a, b + 1, by rw [pow_succ]; ring⟩
          have heq2 : m1 * (2 * s1) = m2 * s2 := by
            calc m1 * (2 * s1) = 2 * (m1 * s1) := by ring
              _ = 2 * n := by rw [hms1]
              _ = m2 * s2 := hms2.symm
          have heq3 : m1 * (3 * s1) = m3 * s3 := by
            calc m1 * (3 * s1) = 3 * (m1 * s1) := by ring
              _ = 3 * n := by rw [hms1]
              _ = m3 * s3 := hms3.symm
          obtain ⟨hm12, hs12⟩ := factor_23_s_unique hm1c hm2c hsm1_2 hsm2 heq2
          obtain ⟨hm13, hs13⟩ := factor_23_s_unique hm1c hm3c hsm1_3 hsm3 heq3
          have hnt1 : Erdos168.NonTernary (Am m1) := (Finset.mem_filter.1 (hAm_mem m1)).2
          have h2in : 2 * s1 ∈ Am m1 := by rw [hm12, hs12]; exact hs2
          have h3in : 3 * s1 ∈ Am m1 := by rw [hm13, hs13]; exact hs3
          rcases hnt1 s1 with c1 | c2 | c3
          · exact c1 hs1
          · exact c2 h2in
          · exact c3 h3in
        · exact Or.inr (Or.inl h2)
      · exact Or.inl h1
    rw [← hScard]
    exact Finset.le_sup (f := Finset.card)
      ((Erdos168.mem_IntervalNonTernarySets_iff N S).2 ⟨hSnt, hSsub⟩)

private lemma S3_succ (s : ℕ) (hs : 1 ≤ s) :
    ((Finset.Icc 1 s).filter (fun x => ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)) =
      if (∃ a b : ℕ, s = 2 ^ a * 3 ^ b) then
        insert s ((Finset.Icc 1 (s - 1)).filter (fun x => ∃ a b : ℕ, x = 2 ^ a * 3 ^ b))
      else
        ((Finset.Icc 1 (s - 1)).filter (fun x => ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)) := by
  split_ifs with hsm
  · ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      by_cases hxs : x = s
      · exact Or.inl hxs
      · exact Or.inr ⟨⟨h1, by omega⟩, hx⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hx⟩)
      · exact ⟨⟨hs, le_rfl⟩, hsm⟩
      · exact ⟨⟨h1, by omega⟩, hx⟩
  · ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      have hne : x ≠ s := fun hxs => hsm (hxs ▸ hx)
      exact ⟨⟨h1, by omega⟩, hx⟩
    · rintro ⟨⟨h1, h2⟩, hx⟩
      exact ⟨⟨h1, by omega⟩, hx⟩

private lemma g_step_props (s : ℕ) (hs : 1 ≤ s) :
    let S3 (t : ℕ) : Finset ℕ := (Finset.Icc 1 t).filter (fun x => ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)
    let g (t : ℕ) : ℕ := ((S3 t).powerset.filter Erdos168.NonTernary).sup Finset.card
    g (s - 1) ≤ g s ∧
    (¬ (∃ a b : ℕ, s = 2 ^ a * 3 ^ b) → g s = g (s - 1) ∧ (S3 s).card = (S3 (s - 1)).card) ∧
    ((∃ a b : ℕ, s = 2 ^ a * 3 ^ b) → g s ≤ g (s - 1) + 1 ∧ (S3 s).card = (S3 (s - 1)).card + 1) := by
  intro S3 g
  have hsub : S3 (s - 1) ⊆ S3 s := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  have hmono : g (s - 1) ≤ g s := by
    refine Finset.sup_mono ?_
    intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
    exact ⟨hA.1.trans hsub, hA.2⟩
  refine ⟨hmono, ?_, ?_⟩
  · intro hnsm
    have hSeq : S3 s = S3 (s - 1) := by
      have := S3_succ s hs
      simpa [S3, hnsm] using this
    exact ⟨by simp only [g, hSeq], by rw [hSeq]⟩
  · intro hsm
    have hSeq : S3 s = insert s (S3 (s - 1)) := by
      have := S3_succ s hs
      simpa [S3, hsm] using this
    have hnotmem : s ∉ S3 (s - 1) := by
      intro hmem
      have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hmem).1).2
      omega
    have hcard : (S3 s).card = (S3 (s - 1)).card + 1 := by
      rw [hSeq, Finset.card_insert_of_notMem hnotmem]
    have hgle : g s ≤ g (s - 1) + 1 := by
      refine Finset.sup_le ?_
      intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      have hAsub : A.erase s ⊆ S3 (s - 1) := by
        intro x hx
        have hne : x ≠ s := (Finset.mem_erase.1 hx).1
        have hxS : x ∈ S3 s := hA.1 (Finset.mem_erase.1 hx).2
        rw [hSeq, Finset.mem_insert] at hxS
        exact hxS.resolve_left hne
      have hAnt : Erdos168.NonTernary (A.erase s) := by
        intro n
        rcases hA.2 n with c1 | c2 | c3
        · exact Or.inl (fun h => c1 (Finset.mem_of_mem_erase h))
        · exact Or.inr (Or.inl (fun h => c2 (Finset.mem_of_mem_erase h)))
        · exact Or.inr (Or.inr (fun h => c3 (Finset.mem_of_mem_erase h)))
      have hle : (A.erase s).card ≤ g (s - 1) :=
        Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hAsub, hAnt⟩)
      have herase : A.card ≤ (A.erase s).card + 1 := by
        by_cases hsin : s ∈ A
        · have := Finset.card_erase_add_one hsin; omega
        · rw [Finset.erase_eq_of_notMem hsin]; omega
      omega
    exact ⟨hgle, hcard⟩

private lemma g_le_card_S3 (t : ℕ) :
    (((Finset.Icc 1 t).filter (fun x => ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)).powerset.filter
      Erdos168.NonTernary).sup Finset.card ≤
      ((Finset.Icc 1 t).filter (fun x => ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)).card := by
  refine Finset.sup_le ?_
  intro A hA
  exact Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)

private lemma g_eq_sum_delta (M : ℕ) :
    let S3 (t : ℕ) : Finset ℕ := (Finset.Icc 1 t).filter (fun x => ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)
    let g (t : ℕ) : ℕ := ((S3 t).powerset.filter Erdos168.NonTernary).sup Finset.card
    g M = ∑ s ∈ Finset.Icc 1 M, (g s - g (s - 1)) := by
  intro S3 g
  induction M with
  | zero =>
    have hS0 : S3 0 = ∅ := by simp [S3]
    simp [g, hS0]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ← ih]
    have hmono : g k ≤ g (k + 1) := by
      have h := (g_step_props (k + 1) (by omega)).1
      simpa only [Nat.add_sub_cancel] using h
    simp only [Nat.add_sub_cancel]
    omega

private lemma F_eq_sum_delta_C (N : ℕ) :
    let S3 (t : ℕ) : Finset ℕ := (Finset.Icc 1 t).filter (fun x => ∃ a b : ℕ, x = 2 ^ a * 3 ^ b)
    let g (t : ℕ) : ℕ := ((S3 t).powerset.filter Erdos168.NonTernary).sup Finset.card
    let C (X : ℕ) : ℕ := ((Finset.Icc 1 X).filter (fun m => Nat.Coprime m 6)).card
    Erdos168.F N = ∑ s ∈ Finset.Icc 1 N, (g s - g (s - 1)) * C (N / s) := by
  intro S3 g C
  let MN : Finset ℕ := (Finset.Icc 1 N).filter (fun m => Nat.Coprime m 6)
  rw [F_eq_sum_g N]
  have h1 : ∑ m ∈ MN, g (N / m) =
      ∑ m ∈ MN, ∑ s ∈ Finset.Icc 1 N, if s ≤ N / m then g s - g (s - 1) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hgd : g (N / m) = ∑ s ∈ Finset.Icc 1 (N / m), (g s - g (s - 1)) := g_eq_sum_delta (N / m)
    rw [hgd]
    have hsub : Finset.Icc 1 (N / m) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self N m)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_Icc, Finset.mem_filter]
    have hle : N / m ≤ N := Nat.div_le_self N m
    omega
  rw [show ∑ m ∈ (Finset.Icc 1 N).filter (fun m => Nat.Coprime m 6),
        (((Finset.Icc 1 (N / m)).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).powerset.filter
          Erdos168.NonTernary).sup Finset.card = ∑ m ∈ MN, g (N / m) from rfl]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [Finset.mem_Icc] at hs
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  congr 1
  ext m
  simp only [MN, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hm1, _⟩, hmc⟩, hsle⟩
    have hms : m * s ≤ N := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < m)).1 hsle
      rwa [mul_comm] at this
    exact ⟨⟨hm1, (Nat.le_div_iff_mul_le (by omega : 0 < s)).2 hms⟩, hmc⟩
  · rintro ⟨⟨hm1, hmle⟩, hmc⟩
    have hms : m * s ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < s)).1 hmle
    have hmN : m ≤ N := le_trans hmle (Nat.div_le_self N s)
    refine ⟨⟨⟨hm1, hmN⟩, hmc⟩, (Nat.le_div_iff_mul_le (by omega : 0 < m)).2 ?_⟩
    rwa [mul_comm]

private lemma C_step (X : ℕ) :
    ((Finset.Icc 1 (X + 1)).filter (fun m => Nat.Coprime m 6)).card =
      ((Finset.Icc 1 X).filter (fun m => Nat.Coprime m 6)).card +
        if (X + 1) % 6 = 1 ∨ (X + 1) % 6 = 5 then 1 else 0 := by
  have hIcc : Finset.Icc 1 (X + 1) = insert (X + 1) (Finset.Icc 1 X) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : X + 1 ∉ Finset.Icc 1 X := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with h1 h2 h2
  · rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.1 h).1)]
  · exact absurd ((coprime_six_mod (X + 1)).1 h1) h2
  · exact absurd ((coprime_six_mod (X + 1)).2 h2) h1
  · simp

private lemma C_approx_int (X : ℕ) :
    let C (Y : ℕ) : ℕ := ((Finset.Icc 1 Y).filter (fun m => Nat.Coprime m 6)).card
    (-1 : ℤ) ≤ 3 * (C X : ℤ) - (X : ℤ) ∧ 3 * (C X : ℤ) - (X : ℤ) ≤ 2 := by
  intro C
  induction X using Nat.strongRecOn with
  | ind X ih =>
    by_cases h6 : 6 ≤ X
    · obtain ⟨k, rfl⟩ : ∃ k, X = k + 6 := ⟨X - 6, by omega⟩
      have hstep : C (k + 6) = C k + 2 := by
        have s1 := C_step k
        have s2 := C_step (k + 1)
        have s3 := C_step (k + 2)
        have s4 := C_step (k + 3)
        have s5 := C_step (k + 4)
        have s6 := C_step (k + 5)
        change C (k + 1) = C k + if (k + 1) % 6 = 1 ∨ (k + 1) % 6 = 5 then 1 else 0 at s1
        change C (k + 2) = C (k + 1) + if (k + 2) % 6 = 1 ∨ (k + 2) % 6 = 5 then 1 else 0 at s2
        change C (k + 3) = C (k + 2) + if (k + 3) % 6 = 1 ∨ (k + 3) % 6 = 5 then 1 else 0 at s3
        change C (k + 4) = C (k + 3) + if (k + 4) % 6 = 1 ∨ (k + 4) % 6 = 5 then 1 else 0 at s4
        change C (k + 5) = C (k + 4) + if (k + 5) % 6 = 1 ∨ (k + 5) % 6 = 5 then 1 else 0 at s5
        change C (k + 6) = C (k + 5) + if (k + 6) % 6 = 1 ∨ (k + 6) % 6 = 5 then 1 else 0 at s6
        have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
        rcases hmod with h | h | h | h | h | h
        all_goals
          rw [Nat.add_mod, h] at s1 s2 s3 s4 s5 s6
          norm_num at s1 s2 s3 s4 s5 s6
          omega
      have hih := ih k (by omega)
      omega
    · have h0 : C 0 = 0 := by simp [C]
      have s1 := C_step 0
      have s2 := C_step 1
      have s3 := C_step 2
      have s4 := C_step 3
      have s5 := C_step 4
      change C 1 = C 0 + if (0 + 1) % 6 = 1 ∨ (0 + 1) % 6 = 5 then 1 else 0 at s1
      change C 2 = C 1 + if (1 + 1) % 6 = 1 ∨ (1 + 1) % 6 = 5 then 1 else 0 at s2
      change C 3 = C 2 + if (2 + 1) % 6 = 1 ∨ (2 + 1) % 6 = 5 then 1 else 0 at s3
      change C 4 = C 3 + if (3 + 1) % 6 = 1 ∨ (3 + 1) % 6 = 5 then 1 else 0 at s4
      change C 5 = C 4 + if (4 + 1) % 6 = 1 ∨ (4 + 1) % 6 = 5 then 1 else 0 at s5
      norm_num at s1 s2 s3 s4 s5
      interval_cases X <;> omega

private lemma C_div_approx (N s : ℕ) (hs : 1 ≤ s) :
    let C (Y : ℕ) : ℕ := ((Finset.Icc 1 Y).filter (fun m => Nat.Coprime m 6)).card
    |(C (N / s) : ℝ) - (N : ℝ) / (3 * (s : ℝ))| ≤ 1 := by
  intro C
  have hcap := C_approx_int (N / s)
  dsimp only at hcap
  obtain ⟨hlo, hhi⟩ := hcap
  have hloR : (-1 : ℝ) ≤ 3 * (C (N / s) : ℝ) - ((N / s : ℕ) : ℝ) := by
    dsimp only [C]; exact_mod_cast hlo
  have hhiR : 3 * (C (N / s) : ℝ) - ((N / s : ℕ) : ℝ) ≤ 2 := by
    dsimp only [C]; exact_mod_cast hhi
  have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hdiv1 : ((N / s : ℕ) : ℝ) * (s : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N s
  have hdiv2 : (N : ℝ) < (((N / s : ℕ) : ℝ) + 1) * (s : ℝ) := by
    have hmod : N % s < s := Nat.mod_lt N (by omega)
    have hdm : s * (N / s) + N % s = N := Nat.div_add_mod N s
    have hnat : N < (N / s + 1) * s := by nlinarith
    exact_mod_cast hnat
  have hq1 : ((N / s : ℕ) : ℝ) ≤ (N : ℝ) / (s : ℝ) := (le_div_iff₀ hspos).2 hdiv1
  have hq2 : (N : ℝ) / (s : ℝ) < ((N / s : ℕ) : ℝ) + 1 := (div_lt_iff₀ hspos).2 hdiv2
  have hdiv3 : (N : ℝ) / (3 * (s : ℝ)) = ((N : ℝ) / (s : ℝ)) / 3 := by ring
  rw [hdiv3, abs_le]
  constructor <;> linarith

private lemma cube_le_32_pow2 (k : ℕ) : (k + 1) ^ 3 ≤ 32 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    by_cases hn : n ≤ 3
    · interval_cases n <;> norm_num
    · have hge : 4 ≤ n := by omega
      have hsq : 4 * n ^ 2 ≤ n ^ 3 := by nlinarith
      have hstep : (n + 2) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith
      calc (n + 1 + 1) ^ 3 = (n + 2) ^ 3 := by ring
        _ ≤ 2 * (n + 1) ^ 3 := hstep
        _ ≤ 2 * (32 * 2 ^ n) := Nat.mul_le_mul_left 2 ih
        _ = 32 * 2 ^ (n + 1) := by rw [pow_succ]; ring

private lemma S3_card_le_log_sq (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).card ≤
      (Nat.log 2 N + 1) ^ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · let K := Nat.log 2 N + 1
    have hsub : ((Finset.Icc 1 N).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)) ⊆
        ((Finset.range K) ×ˢ (Finset.range K)).image (fun p : ℕ × ℕ => 2 ^ p.1 * 3 ^ p.2) := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      obtain ⟨a, b, rfl⟩ := hs.2
      rw [Finset.mem_image]
      refine ⟨(a, b), Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, rfl⟩
      · have ha : 2 ^ a ≤ N := by
          calc 2 ^ a = 2 ^ a * 1 := (mul_one _).symm
            _ ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
            _ ≤ N := hs.1.2
        exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) ha)
      · have hb : 2 ^ b ≤ N := by
          calc 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
            _ = 1 * 3 ^ b := (one_mul _).symm
            _ ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity))
            _ ≤ N := hs.1.2
        exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hb)
    calc ((Finset.Icc 1 N).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).card
        ≤ (((Finset.range K) ×ˢ (Finset.range K)).image
            (fun p : ℕ × ℕ => 2 ^ p.1 * 3 ^ p.2)).card := Finset.card_le_card hsub
      _ ≤ ((Finset.range K) ×ˢ (Finset.range K)).card := Finset.card_image_le
      _ = K ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]

private lemma card_S3_div_tendsto_zero :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (32 / ε)
  refine ⟨2 ^ K, ?_⟩
  intro N hN
  have hNpos : 1 ≤ N := le_trans (Nat.succ_le_of_lt (by positivity) : 1 ≤ 2 ^ K) hN
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : K ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN
  have hcard : (((Finset.Icc 1 N).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).card : ℝ) ≤
      ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast S3_card_le_log_sq N
  have hcube : ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 3 ≤ 32 * (N : ℝ) := by
    have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hnat : (Nat.log 2 N + 1) ^ 3 ≤ 32 * N :=
      le_trans (cube_le_32_pow2 (Nat.log 2 N)) (Nat.mul_le_mul_left 32 hpow)
    exact_mod_cast hnat
  have hlpos : (0 : ℝ) < ((Nat.log 2 N + 1 : ℕ) : ℝ) := by positivity
  have hnonneg : (0 : ℝ) ≤
      (((Finset.Icc 1 N).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).card : ℝ) / (N : ℝ) := by
    positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hle1 : (((Finset.Icc 1 N).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).card : ℝ) / (N : ℝ) ≤
      32 / ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hNposR hlpos]
    calc (((Finset.Icc 1 N).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)).card : ℝ) *
            ((Nat.log 2 N + 1 : ℕ) : ℝ)
        ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 * ((Nat.log 2 N + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hcard (le_of_lt hlpos)
      _ = ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 3 := by ring
      _ ≤ 32 * (N : ℝ) := hcube
  have hlt2 : 32 / ((Nat.log 2 N + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hlpos]
    have hKlt : 32 < (K : ℝ) * ε := (div_lt_iff₀ hε).1 hK
    have hKle : (K : ℝ) ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ Nat.log 2 N + 1)
    nlinarith
  exact lt_of_le_of_lt hle1 hlt2

private lemma hasSum_smooth_inv :
    HasSum (fun s : ℕ => if 1 ≤ s ∧ ∃ a b : ℕ, s = 2 ^ a * 3 ^ b then (1 : ℝ) / (s : ℝ) else 0) 3 := by
  let indS3 (s : ℕ) : ℝ := if 1 ≤ s ∧ ∃ a b : ℕ, s = 2 ^ a * 3 ^ b then (1 : ℝ) / (s : ℝ) else 0
  have hnonneg : ∀ s : ℕ, 0 ≤ indS3 s := by
    intro s
    dsimp only [indS3]
    split_ifs <;> positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  let f : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * 3 ^ p.2
  have hfinj : Function.Injective f := by
    intro p1 p2 hp
    have h1 : Nat.Coprime 1 6 := Nat.coprime_one_left 6
    have heq : 1 * (2 ^ p1.1 * 3 ^ p1.2) = 1 * (2 ^ p2.1 * 3 ^ p2.2) := by
      simpa [f] using hp
    obtain ⟨_, ha, hb⟩ := factor_23_unique h1 h1 heq
    exact Prod.ext ha hb
  have hbox_sum : ∀ K : ℕ,
      ∑ s ∈ ((Finset.range K) ×ˢ (Finset.range K)).image f, (1 : ℝ) / (s : ℝ) =
        (∑ a ∈ Finset.range K, ((1 / 2 : ℝ) ^ a)) * (∑ b ∈ Finset.range K, ((1 / 3 : ℝ) ^ b)) := by
    intro K
    rw [Finset.sum_image (fun x _ y _ hxy => hfinj hxy), Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    simp only [f, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, mul_inv]
  have hbox_le3 : ∀ K : ℕ,
      ∑ s ∈ ((Finset.range K) ×ˢ (Finset.range K)).image f, (1 : ℝ) / (s : ℝ) ≤ 3 := by
    intro K
    rw [hbox_sum K]
    have h2 : ∑ a ∈ Finset.range K, (1 / 2 : ℝ) ^ a ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
      linarith
    have h3 : ∑ b ∈ Finset.range K, (1 / 3 : ℝ) ^ b ≤ 3 / 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ K := by positivity
      have hdiv : ((1 / 3 : ℝ) ^ K - 1) / (1 / 3 - 1) = 3 / 2 - (3 / 2) * (1 / 3 : ℝ) ^ K := by ring
      linarith
    have h2nn : 0 ≤ ∑ a ∈ Finset.range K, (1 / 2 : ℝ) ^ a :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    nlinarith
  have hpart_eq : ∀ N : ℕ,
      ∑ s ∈ Finset.range N, indS3 s =
        ∑ s ∈ (Finset.Icc 1 (N - 1)).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b), (1 : ℝ) / (s : ℝ) := by
    intro N
    dsimp only [indS3]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hlt, h1, hsm⟩
      exact ⟨⟨h1, by omega⟩, hsm⟩
    · rintro ⟨⟨h1, h2⟩, hsm⟩
      exact ⟨by omega, h1, hsm⟩
  have hpart_le3 : ∀ N : ℕ, ∑ s ∈ Finset.range N, indS3 s ≤ 3 := by
    intro N
    rw [hpart_eq N]
    by_cases hN : N ≤ 1
    · have : Finset.Icc 1 (N - 1) = ∅ := by ext x; simp; omega
      rw [this]; simp
    · let K := Nat.log 2 (N - 1) + 1
      have hsub : ((Finset.Icc 1 (N - 1)).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)) ⊆
          ((Finset.range K) ×ˢ (Finset.range K)).image f := by
        intro s hs
        rw [Finset.mem_filter, Finset.mem_Icc] at hs
        obtain ⟨a, b, rfl⟩ := hs.2
        rw [Finset.mem_image]
        refine ⟨(a, b), Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩, rfl⟩
        · have ha : 2 ^ a ≤ N - 1 := by
            calc 2 ^ a = 2 ^ a * 1 := (mul_one _).symm
              _ ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (by positivity))
              _ ≤ N - 1 := hs.1.2
          exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) ha)
        · have hb : 2 ^ b ≤ N - 1 := by
            calc 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by norm_num) b
              _ = 1 * 3 ^ b := (one_mul _).symm
              _ ≤ 2 ^ a * 3 ^ b := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity))
              _ ≤ N - 1 := hs.1.2
          exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hb)
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (hbox_le3 K)
  have hbox_tend : Filter.Tendsto
      (fun K : ℕ => ∑ s ∈ ((Finset.range K) ×ˢ (Finset.range K)).image f, (1 : ℝ) / (s : ℝ))
      Filter.atTop (𝓝 3) := by
    have h2 : Filter.Tendsto (fun K : ℕ => ∑ a ∈ Finset.range K, (1 / 2 : ℝ) ^ a)
        Filter.atTop (𝓝 2) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).tendsto_sum_nat
      rwa [show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num] at h
    have h3 : Filter.Tendsto (fun K : ℕ => ∑ b ∈ Finset.range K, (1 / 3 : ℝ) ^ b)
        Filter.atTop (𝓝 (3 / 2)) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) < 1)).tendsto_sum_nat
      rwa [show (1 - (1 / 3 : ℝ))⁻¹ = (3 / 2 : ℝ) by norm_num] at h
    have hmul := h2.mul h3
    rw [show (2 : ℝ) * (3 / 2 : ℝ) = 3 by norm_num] at hmul
    exact hmul.congr (fun K => (hbox_sum K).symm)
  rw [Metric.tendsto_atTop] at hbox_tend ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hbox_tend ε hε
  refine ⟨6 ^ K + 1, ?_⟩
  intro N hN
  have hsub : ((Finset.range K) ×ˢ (Finset.range K)).image f ⊆
      (Finset.Icc 1 (N - 1)).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b) := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hs
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.succ_le_of_lt (by dsimp only [f]; positivity), ?_⟩, ⟨a, b, rfl⟩⟩
    have hle : 2 ^ a * 3 ^ b ≤ 6 ^ K := by
      calc 2 ^ a * 3 ^ b ≤ 2 ^ K * 3 ^ K :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (le_of_lt hab.1))
              (Nat.pow_le_pow_right (by norm_num) (le_of_lt hab.2))
        _ = (2 * 3) ^ K := (Nat.mul_pow 2 3 K).symm
        _ = 6 ^ K := by norm_num
    dsimp only [f]
    omega
  have hge : ∑ s ∈ ((Finset.range K) ×ˢ (Finset.range K)).image f, (1 : ℝ) / (s : ℝ) ≤
      ∑ s ∈ Finset.range N, indS3 s := by
    rw [hpart_eq N]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hle : ∑ s ∈ Finset.range N, indS3 s ≤ 3 := hpart_le3 N
  have hKdist := hK K le_rfl
  rw [Real.dist_eq] at hKdist ⊢
  rw [abs_lt] at hKdist ⊢
  constructor <;> linarith

end Helpers

theorem main : H1 → H2 → type_of% @Erdos168.erdos_168.parts.ii := by
  intro h1 h2
  let S3 (t : ℕ) : Finset ℕ := (Finset.Icc 1 t).filter (fun s => ∃ a b : ℕ, s = 2 ^ a * 3 ^ b)
  let g (t : ℕ) : ℕ := ((S3 t).powerset.filter Erdos168.NonTernary).sup Finset.card
  let tau (t : ℕ) : ℕ := (S3 t).card - g t
  let C (X : ℕ) : ℕ := ((Finset.Icc 1 X).filter (fun m => Nat.Coprime m 6)).card
  let indS3 (s : ℕ) : ℝ := if 1 ≤ s ∧ ∃ a b : ℕ, s = 2 ^ a * 3 ^ b then (1 : ℝ) / (s : ℝ) else 0
  let u (s : ℕ) : ℝ := ((g s : ℝ) - (g (s - 1) : ℝ)) / (s : ℝ)
  let v (s : ℕ) : ℝ := ((tau s : ℝ) - (tau (s - 1) : ℝ)) / (s : ℝ)
  have hu_nn : ∀ s : ℕ, 0 ≤ u s := by
    intro s
    by_cases hs : s = 0
    · subst hs; simp [u]
    · have hmono := (g_step_props s (by omega)).1
      dsimp only at hmono
      have hge : (g (s - 1) : ℝ) ≤ (g s : ℝ) := by exact_mod_cast hmono
      have : (0 : ℝ) ≤ (g s : ℝ) - (g (s - 1) : ℝ) := by linarith
      dsimp only [u]; positivity
  have hv_nn : ∀ s : ℕ, 0 ≤ v s := by
    intro s
    by_cases hs : s = 0
    · subst hs; simp [v]
    · have hprops : g (s - 1) ≤ g s ∧
          (¬ (∃ a b : ℕ, s = 2 ^ a * 3 ^ b) → g s = g (s - 1) ∧ (S3 s).card = (S3 (s - 1)).card) ∧
          ((∃ a b : ℕ, s = 2 ^ a * 3 ^ b) → g s ≤ g (s - 1) + 1 ∧ (S3 s).card = (S3 (s - 1)).card + 1) :=
        g_step_props s (by omega)
      have hg1 : g s ≤ (S3 s).card := g_le_card_S3 s
      have hg0 : g (s - 1) ≤ (S3 (s - 1)).card := g_le_card_S3 (s - 1)
      have htle : tau (s - 1) ≤ tau s := by
        by_cases hsm : ∃ a b : ℕ, s = 2 ^ a * 3 ^ b
        · obtain ⟨hgle, hceq⟩ := hprops.2.2 hsm
          dsimp only [tau]; omega
        · obtain ⟨hgeq, hceq⟩ := hprops.2.1 hsm
          dsimp only [tau]; omega
      have hge : (tau (s - 1) : ℝ) ≤ (tau s : ℝ) := by exact_mod_cast htle
      have : (0 : ℝ) ≤ (tau s : ℝ) - (tau (s - 1) : ℝ) := by linarith
      dsimp only [v]; positivity
  have huv : ∀ s : ℕ, u s + v s = indS3 s := by
    intro s
    by_cases hs : s = 0
    · subst hs; simp [u, v, indS3]
    · have hs1 : 1 ≤ s := by omega
      have hprops : g (s - 1) ≤ g s ∧
          (¬ (∃ a b : ℕ, s = 2 ^ a * 3 ^ b) → g s = g (s - 1) ∧ (S3 s).card = (S3 (s - 1)).card) ∧
          ((∃ a b : ℕ, s = 2 ^ a * 3 ^ b) → g s ≤ g (s - 1) + 1 ∧ (S3 s).card = (S3 (s - 1)).card + 1) :=
        g_step_props s hs1
      have hg1 : g s ≤ (S3 s).card := g_le_card_S3 s
      have hg0 : g (s - 1) ≤ (S3 (s - 1)).card := g_le_card_S3 (s - 1)
      by_cases hsm : ∃ a b : ℕ, s = 2 ^ a * 3 ^ b
      · obtain ⟨hgle, hceq⟩ := hprops.2.2 hsm
        have hsum_nat : (g s - g (s - 1)) + (tau s - tau (s - 1)) = 1 := by
          dsimp only [tau]; omega
        have hsum_R : ((g s : ℝ) - (g (s - 1) : ℝ)) + ((tau s : ℝ) - (tau (s - 1) : ℝ)) = 1 := by
          have h1 : (g (s - 1) : ℝ) ≤ (g s : ℝ) := by exact_mod_cast hprops.1
          have h2 : (tau (s - 1) : ℝ) ≤ (tau s : ℝ) := by
            have : tau (s - 1) ≤ tau s := by dsimp only [tau]; omega
            exact_mod_cast this
          have h3 : (g s : ℝ) + (tau s : ℝ) = ((S3 s).card : ℝ) := by
            have : g s + tau s = (S3 s).card := by dsimp only [tau]; omega
            exact_mod_cast this
          have h4 : (g (s - 1) : ℝ) + (tau (s - 1) : ℝ) = ((S3 (s - 1)).card : ℝ) := by
            have : g (s - 1) + tau (s - 1) = (S3 (s - 1)).card := by dsimp only [tau]; omega
            exact_mod_cast this
          have h5 : ((S3 s).card : ℝ) = ((S3 (s - 1)).card : ℝ) + 1 := by exact_mod_cast hceq
          linarith
        dsimp only [u, v, indS3]
        rw [if_pos ⟨hs1, hsm⟩, ← add_div, hsum_R]
      · obtain ⟨hgeq, hceq⟩ := hprops.2.1 hsm
        have hteq : tau s = tau (s - 1) := by dsimp only [tau]; rw [hgeq, hceq]
        dsimp only [u, v, indS3]
        rw [if_neg (fun h => hsm h.2), hgeq, hteq]
        simp
  have hsum_ind : HasSum indS3 3 := hasSum_smooth_inv
  have hsum_u : Summable u :=
    Summable.of_nonneg_of_le hu_nn (fun s => by linarith [hv_nn s, huv s]) hsum_ind.summable
  have hsum_v : Summable v :=
    Summable.of_nonneg_of_le hv_nn (fun s => by linarith [hu_nn s, huv s]) hsum_ind.summable
  have htsum_rel : (1 / 3 : ℝ) * ∑' s : ℕ, u s = 1 - (1 / 3 : ℝ) * ∑' s : ℕ, v s := by
    have hadd : (∑' s : ℕ, u s) + (∑' s : ℕ, v s) = 3 := by
      rw [← hsum_u.tsum_add hsum_v]
      simp_rw [huv]
      exact hsum_ind.tsum_eq
    linarith
  have hdiff_zero : Filter.Tendsto
      (fun N : ℕ => ((Erdos168.F N : ℝ) / (N : ℝ)) -
        (1 / 3 : ℝ) * ∑ s ∈ Finset.range (N + 1), u s) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ card_S3_div_tendsto_zero
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hF := F_eq_sum_delta_C N
    dsimp only at hF
    have hFR : (Erdos168.F N : ℝ) =
        ∑ s ∈ Finset.Icc 1 N, ((g s : ℝ) - (g (s - 1) : ℝ)) * (C (N / s) : ℝ) := by
      rw [hF, Nat.cast_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hmono := (g_step_props s hs.1).1
      dsimp only at hmono
      rw [Nat.cast_mul, Nat.cast_sub hmono]
    have hrange_eq : ∑ s ∈ Finset.range (N + 1), u s = ∑ s ∈ Finset.Icc 1 N, u s := by
      rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < N + 1)]
      have hu0 : u 0 = 0 := by simp [u]
      have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := rfl
      rw [hu0, zero_add, hIco]
    have hdiff_eq : ((Erdos168.F N : ℝ) / (N : ℝ)) - (1 / 3 : ℝ) * ∑ s ∈ Finset.range (N + 1), u s =
        (∑ s ∈ Finset.Icc 1 N,
          ((g s : ℝ) - (g (s - 1) : ℝ)) * ((C (N / s) : ℝ) - (N : ℝ) / (3 * (s : ℝ)))) / (N : ℝ) := by
      rw [hrange_eq, hFR, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro s hs
      rw [Finset.mem_Icc] at hs
      have hsne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      dsimp only [u]
      field_simp
    rw [Real.norm_eq_abs, hdiff_eq, abs_div, abs_of_pos hNpos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hNpos)
    calc |∑ s ∈ Finset.Icc 1 N,
            ((g s : ℝ) - (g (s - 1) : ℝ)) * ((C (N / s) : ℝ) - (N : ℝ) / (3 * (s : ℝ)))|
        ≤ ∑ s ∈ Finset.Icc 1 N,
            |((g s : ℝ) - (g (s - 1) : ℝ)) * ((C (N / s) : ℝ) - (N : ℝ) / (3 * (s : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.Icc 1 N, ((g s : ℝ) - (g (s - 1) : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro s hs
        rw [Finset.mem_Icc] at hs
        have hmono := (g_step_props s hs.1).1
        dsimp only at hmono
        have hdnn : (0 : ℝ) ≤ (g s : ℝ) - (g (s - 1) : ℝ) := by
          have : (g (s - 1) : ℝ) ≤ (g s : ℝ) := by exact_mod_cast hmono
          linarith
        rw [abs_mul, abs_of_nonneg hdnn]
        have hcap := C_div_approx N s hs.1
        dsimp only at hcap
        nlinarith
      _ = (g N : ℝ) := by
        have htel := g_eq_sum_delta N
        change g N = ∑ s ∈ Finset.Icc 1 N, (g s - g (s - 1)) at htel
        rw [htel, Nat.cast_sum]
        refine Finset.sum_congr rfl ?_
        intro s hs
        rw [Finset.mem_Icc] at hs
        have hmono := (g_step_props s hs.1).1
        dsimp only at hmono
        exact (Nat.cast_sub hmono).symm
      _ ≤ ((S3 N).card : ℝ) := by exact_mod_cast g_le_card_S3 N
  have hu_tend : Filter.Tendsto
      (fun N : ℕ => (1 / 3 : ℝ) * ∑ s ∈ Finset.range (N + 1), u s)
      Filter.atTop (𝓝 ((1 / 3 : ℝ) * ∑' s : ℕ, u s)) := by
    have h1 := hsum_u.hasSum.tendsto_sum_nat
    have h2 : Filter.Tendsto (fun N : ℕ => ∑ s ∈ Finset.range (N + 1), u s)
        Filter.atTop (𝓝 (∑' s : ℕ, u s)) :=
      h1.comp (Filter.tendsto_add_atTop_nat 1)
    exact h2.const_mul (1 / 3 : ℝ)
  have hF_tend : Filter.Tendsto (fun N : ℕ => (Erdos168.F N : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 (1 - (1 / 3 : ℝ) * ∑' s : ℕ, v s)) := by
    have hsum_t := hdiff_zero.add hu_tend
    rw [zero_add, htsum_rel] at hsum_t
    simpa [sub_add_cancel] using hsum_t
  have hlim_eq : Filter.atTop.limsup (fun N : ℕ => ((Erdos168.F N : ℝ) / (N : ℝ))) =
      1 - (1 / 3 : ℝ) * ∑' s : ℕ, v s := hF_tend.limsup_eq
  show Irrational (Filter.atTop.limsup (fun N : ℕ => ((Erdos168.F N : ℝ) / (N : ℝ))))
  rw [hlim_eq]
  have htau_eq : ∀ t : ℕ, tau t =
      let ell (b : ℕ) : ℕ := if 3 ^ b ≤ t then Nat.log 2 (t / 3 ^ b) + 1 else 0
      let Nc (c : ℕ) : ℕ := ∑ b ∈ Finset.range (t + 1), (ell b + 2 - (c + b) % 3) / 3
      let gam (c : ℕ) : ℕ :=
        let d0 := ell 0 - ell 1
        let d1 := ell 1 - ell 2
        let d2 := ell 2 - ell 3
        if (d0 = 2 ∧ c = (ell 0 - 1) % 3) ∨
           (d0 = 1 ∧ d1 = 2 ∧ d2 = 2 ∧ c = ell 0 % 3) then 1 else 0
      min (Nc 0 - gam 0) (min (Nc 1 - gam 1) (Nc 2 - gam 2)) := h1
  dsimp only [v]
  simp_rw [htau_eq]
  exact h2

end OMA.R_Erdos168_erdos_168_parts_ii_R2
