import OMAReductions.R_arxiv_2610_41155_R1
-- Credit: @Apolynoid

-- Step arxiv-2610.41155.R1.H1: hypothesis H1 of reduction arxiv-2610.41155.R1
-- Hook shapes positivity (Bhattacharya, Dai, Hou and Tong, arXiv:2610.41155, Theorem 1.1 / 6.1)

namespace Arxiv261041155H1

open scoped BigOperators
open Polynomial

/-! ### Hoisted definitions -/

private noncomputable def qInt (m : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range m, Polynomial.X ^ k

private noncomputable def qFact (m : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range m, qInt (j + 1)

private noncomputable def qBinom : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qBinom n (k + 1) + Polynomial.X ^ (n - k) * qBinom n k

private noncomputable def qBinomK {K : Type*} [CommRing K] (n k : ℕ) (q : K) : K :=
  (qBinom n k).eval₂ (Int.castRingHom K) q

private def qFactK {K : Type*} [CommRing K] (m : ℕ) (q : K) : K :=
  ∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), q ^ k

private def PolyNonneg (p : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, 0 ≤ p.coeff j

private def qPochInv {K : Type*} [Field K] (a q : K) (m : ℕ) : K :=
  ∏ j ∈ Finset.range m, (1 - a * q ^ (-(j : ℤ)))

private noncomputable def Fpoly {K : Type*} [Field K] (r s : ℕ) (q t : K) : Polynomial K :=
  ∑ α ∈ Finset.range r, ∑ β ∈ Finset.range (s + 1),
    Polynomial.C
      (qPochInv (q ^ (-((r - α : ℕ) : ℤ)) * t) q (s - β) *
        q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((r + s : ℕ) : ℤ) +
             ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (s : ℤ)) *
        qBinomK (r - 1) α q * qBinomK s β q) *
    Polynomial.X ^ (α + β)

private noncomputable def Spoly {K : Type*} [Field K] (n m : ℕ) (q t : K) : Polynomial K :=
  ∑ r ∈ Finset.range (m + 1),
    Polynomial.C
      (qBinomK m r q *
        qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
        q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + m : ℕ) : ℤ))) *
    Polynomial.X ^ r

private def gammaK {K : Type*} [CommRing K] (m : ℕ) (q t : K) : K :=
  ∏ i ∈ Finset.range (m - 1), (q ^ (i + 1) - t)

private noncomputable def CnkK {K : Type*} [CommRing K] (n k : ℕ) (q t : K) : K :=
  gammaK (n - k) q t *
    ∑ i ∈ Finset.range (k + 1), qBinomK (n - 1 - i) (n - k - 1) q * t ^ i

private noncomputable def CnkPoly (n k : ℕ) : Polynomial ℤ :=
  (∏ i ∈ Finset.range (n - k - 1), ((Polynomial.X + 1) ^ (i + 1) - Polynomial.X)) *
    ∑ i ∈ Finset.range (k + 1),
      (qBinom (n - 1 - i) (n - k - 1)).comp (Polynomial.X + 1) * Polynomial.X ^ i

private def invFin {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card

private def hlSum {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (α : Fin n → ℕ) (u : K) : K :=
  ∑ sigma : Equiv.Perm (Fin n),
    (∏ i, y (sigma i) ^ α i) *
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))

private def hlNorm {K : Type*} [CommRing K] {n : ℕ} (p : Fin n → Fin n) (u : K) : K :=
  ∏ a : Fin n, qFactK (Finset.univ.filter fun i : Fin n => p i = a).card u

private def hlP {K : Type*} [Field K] {n : ℕ} (y : Fin n → K) (p : Fin n → Fin n) (u : K) : K :=
  hlSum y (fun i => (p i).val) u / hlNorm p u

private def elemSymm {K : Type*} [CommRing K] {n : ℕ} (m : ℕ) (y : Fin n → K) : K :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ S, y i

private def invCount {n : ℕ} (α : Fin n → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ α p.1 < α p.2).card

private def partsM (d m : ℕ) : Finset (Fin (d + 1) → Fin (d + 1)) :=
  Finset.univ.filter fun p => Antitone p ∧ (∑ i, (p i).val) = m

private def singleRowPart (d m : ℕ) : Fin (d + 1) → Fin (d + 1) :=
  fun i => if i = 0 then ⟨min m d, by omega⟩ else 0

private def singleColPart (d m : ℕ) : Fin (d + 1) → Fin (d + 1) :=
  fun i => if i.val < m then ⟨min 1 d, by omega⟩ else 0

private def hookPart (d k : ℕ) : Fin (d + 1) → Fin (d + 1) :=
  fun i => if i = 0 then ⟨min (d - k) d, by omega⟩
    else if i.val ≤ k then ⟨min 1 d, by omega⟩ else 0

private def partMult {n : ℕ} (p : Fin n → Fin n) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (p i).val = r).card

private def partGe {n : ℕ} (p : Fin n → Fin n) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun i => r ≤ (p i).val).card

private def partLen {n : ℕ} (p : Fin n → Fin n) : ℕ :=
  partGe p 1

private def partN {n : ℕ} (p : Fin n → Fin n) : ℕ :=
  ∑ i : Fin n, i.val * (p i).val

private def extraN {n : ℕ} (p : Fin n → Fin n) : ℕ :=
  ∑ i : Fin n, if 2 ≤ (p i).val then i.val * ((p i).val - 2) else 0

private def isVertStrip {n : ℕ} (nu mu : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, (mu i).val = (nu i).val ∨ (mu i).val = (nu i).val + 1

private instance {n : ℕ} (nu mu : Fin n → Fin n) : Decidable (isVertStrip nu mu) :=
  Fintype.decidableForallFintype

private noncomputable def psiPrime {K : Type*} [CommRing K] {n : ℕ}
    (mu nu : Fin n → Fin n) (u : K) : K :=
  ∏ r ∈ Finset.Icc 1 n, qBinomK (partMult mu r) (partGe mu r - partGe nu r) u

private def bRowK {K : Type*} [CommRing K] {n : ℕ} (mu : Fin n → Fin n) (q t : K) : K :=
  q ^ (partN mu - partLen mu * (partLen mu - 1) / 2) * gammaK (partLen mu) q t

private noncomputable def bHookK {K : Type*} [CommRing K] {d : ℕ}
    (m k : ℕ) (mu : Fin (d + 1) → Fin (d + 1)) (q t : K) : K :=
  if partGe mu 2 = 0 then
    CnkK m k q t
  else
    let L := partGe mu 2
    let m1 := partMult mu 1
    ∑ α ∈ Finset.range L, ∑ β ∈ Finset.range (m1 + 1),
      if α + β = k then
        q ^ (extraN mu + (L - α) * (L - α - 1) / 2 + β * (L - 1 - α)) *
        (∏ j ∈ Finset.range (L - 1), (q ^ (j + 1) - t)) *
        (∏ j ∈ Finset.range (m1 - β), (q ^ (L - α + j) - t)) *
        qBinomK (L - 1) α q * qBinomK m1 β q
      else 0

private noncomputable def bHookPoly {d : ℕ}
    (m k : ℕ) (mu : Fin (d + 1) → Fin (d + 1)) : Polynomial ℤ :=
  if partGe mu 2 = 0 then
    CnkPoly m k
  else
    let L := partGe mu 2
    let m1 := partMult mu 1
    ∑ α ∈ Finset.range L, ∑ β ∈ Finset.range (m1 + 1),
      if α + β = k then
        (Polynomial.X + 1) ^ (extraN mu + (L - α) * (L - α - 1) / 2 + β * (L - 1 - α)) *
        (∏ j ∈ Finset.range (L - 1), ((Polynomial.X + 1) ^ (j + 1) - Polynomial.X)) *
        (∏ j ∈ Finset.range (m1 - β), ((Polynomial.X + 1) ^ (L - α + j) - Polynomial.X)) *
        (qBinom (L - 1) α).comp (Polynomial.X + 1) *
        (qBinom m1 β).comp (Polynomial.X + 1)
      else 0

/-! ### Section 1: q-Binomials, q-Pascal, q-Binomial Theorem, and Polynomial Nonnegativity -/

private lemma tri_succ (b : ℕ) : (b + 1) * b / 2 = b * (b - 1) / 2 + b := by
  cases b with
  | zero => rfl
  | succ b =>
    have h1 : (b + 2) * (b + 1) = (b + 1) * b + 2 * (b + 1) := by ring
    rw [show b + 1 - 1 = b by omega, h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private lemma tri_succ_up (r : ℕ) : (r + 1) * (r + 2) / 2 = r * (r + 1) / 2 + (r + 1) := by
  have h := tri_succ (r + 1)
  have h1 : (r + 1) * (r + 2) = (r + 2) * (r + 1) := by ring
  have h2 : (r + 1) * (r + 1 - 1) = r * (r + 1) := by
    rw [show r + 1 - 1 = r by omega]; ring
  rw [h1, h, h2]

private lemma polyNonneg_zero : PolyNonneg 0 := by
  intro j; simp

private lemma polyNonneg_one : PolyNonneg 1 := by
  intro j; simp [Polynomial.coeff_one]; split_ifs <;> omega

private lemma polyNonneg_X : PolyNonneg Polynomial.X := by
  intro j; simp [Polynomial.coeff_X]; split_ifs <;> omega

private lemma polyNonneg_add {p q : Polynomial ℤ} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p + q) := by
  intro j
  rw [Polynomial.coeff_add]
  exact add_nonneg (hp j) (hq j)

private lemma polyNonneg_mul {p q : Polynomial ℤ} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p * q) := by
  intro j
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

private lemma polyNonneg_pow {p : Polynomial ℤ} (hp : PolyNonneg p) (n : ℕ) :
    PolyNonneg (p ^ n) := by
  induction n with
  | zero => simpa using polyNonneg_one
  | succ n ih => rw [pow_succ]; exact polyNonneg_mul ih hp

private lemma polyNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, PolyNonneg (f i)) : PolyNonneg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using polyNonneg_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact polyNonneg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma polyNonneg_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, PolyNonneg (f i)) : PolyNonneg (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using polyNonneg_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact polyNonneg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma polyNonneg_comp {p q : Polynomial ℤ} (hp : PolyNonneg p) (hq : PolyNonneg q) :
    PolyNonneg (p.comp q) := by
  rw [Polynomial.comp_eq_sum_left]
  refine polyNonneg_sum _ _ fun j _ => ?_
  intro k
  rw [Polynomial.coeff_C_mul]
  exact mul_nonneg (hp j) (polyNonneg_pow hq j k)

private lemma polyNonneg_X_add_one : PolyNonneg (Polynomial.X + 1) :=
  polyNonneg_add polyNonneg_X polyNonneg_one

private lemma polyNonneg_X_add_one_pow_sub_X {e : ℕ} (he : 1 ≤ e) :
    PolyNonneg ((Polynomial.X + 1) ^ e - Polynomial.X) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  clear he
  induction m with
  | zero =>
    have : (Polynomial.X + 1 : Polynomial ℤ) ^ 1 - Polynomial.X = 1 := by ring
    rw [this]; exact polyNonneg_one
  | succ m ih =>
    have hsplit : (Polynomial.X + 1 : Polynomial ℤ) ^ (m + 2) - Polynomial.X =
        ((Polynomial.X + 1) ^ (m + 1) - Polynomial.X) +
        Polynomial.X * (Polynomial.X + 1) ^ (m + 1) := by ring
    rw [hsplit]
    exact polyNonneg_add ih (polyNonneg_mul polyNonneg_X (polyNonneg_pow polyNonneg_X_add_one _))

private lemma polyNonneg_qBinom (n k : ℕ) : PolyNonneg (qBinom n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa [qBinom] using polyNonneg_one
    | succ k => simpa [qBinom] using polyNonneg_zero
  | succ n ih =>
    cases k with
    | zero => simpa [qBinom] using polyNonneg_one
    | succ k =>
      simp only [qBinom]
      exact polyNonneg_add (ih (k + 1)) (polyNonneg_mul (polyNonneg_pow polyNonneg_X _) (ih k))

private lemma polyNonneg_CnkPoly (n k : ℕ) : PolyNonneg (CnkPoly n k) := by
  unfold CnkPoly
  refine polyNonneg_mul ?_ ?_
  · refine polyNonneg_prod _ _ fun i _ => polyNonneg_X_add_one_pow_sub_X (by omega)
  · refine polyNonneg_sum _ _ fun i _ =>
      polyNonneg_mul (polyNonneg_comp (polyNonneg_qBinom _ _) polyNonneg_X_add_one)
        (polyNonneg_pow polyNonneg_X _)

private lemma qBinom_zero_right (n : ℕ) : qBinom n 0 = 1 := by
  cases n <;> rfl

private lemma qBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) : qBinom n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rfl
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [qBinom, ih (by omega : n < m + 1), ih (by omega : n < m), mul_zero, add_zero]

private lemma qBinom_self (n : ℕ) : qBinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qBinom, qBinom_eq_zero_of_lt (Nat.lt_succ_self n), Nat.sub_self, pow_zero, one_mul,
      zero_add, ih]

private lemma qBinom_pascal_alt (n k : ℕ) :
    qBinom (n + 1) (k + 1) = Polynomial.X ^ (k + 1) * qBinom n (k + 1) + qBinom n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qBinom]
    | succ k => simp [qBinom]
  | succ n ih =>
    by_cases hkn : n + 1 < k
    · rw [qBinom_eq_zero_of_lt (by omega : n + 2 < k + 1),
          qBinom_eq_zero_of_lt (by omega : n + 1 < k + 1),
          qBinom_eq_zero_of_lt hkn]
      ring
    · by_cases hkeq : k = n + 1
      · subst hkeq
        rw [qBinom_self, qBinom_eq_zero_of_lt (Nat.lt_succ_self (n + 1)), qBinom_self]
        ring
      · have hkn' : k ≤ n := by omega
        cases k with
        | zero =>
          have h1 : qBinom (n + 2) 1 = qBinom (n + 1) 1 + Polynomial.X ^ (n + 1) * 1 := by
            simp [qBinom, qBinom_zero_right]
          have h2 : qBinom (n + 1) 1 = Polynomial.X ^ 1 * qBinom n 1 + 1 := by
            simpa [qBinom_zero_right] using ih 0
          have h3 : qBinom (n + 1) 1 = qBinom n 1 + Polynomial.X ^ n * 1 := by
            simp [qBinom, qBinom_zero_right]
          rw [qBinom_zero_right]
          linear_combination h1 + h2 - Polynomial.X * h3
        | succ k =>
          have hlhs : qBinom (n + 2) (k + 2) =
              qBinom (n + 1) (k + 2) + Polynomial.X ^ (n - k) * qBinom (n + 1) (k + 1) := by
            simp only [qBinom, show n + 1 - (k + 1) = n - k by omega]
          have h_ih1 := ih (k + 1)
          have h_ih2 := ih k
          have hrhs1 : qBinom (n + 1) (k + 2) =
              qBinom n (k + 2) + Polynomial.X ^ (n - (k + 1)) * qBinom n (k + 1) := by
            simp only [qBinom]
          have hrhs2 : qBinom (n + 1) (k + 1) =
              qBinom n (k + 1) + Polynomial.X ^ (n - k) * qBinom n k := by
            simp only [qBinom]
          have hexp1 : Polynomial.X ^ (k + 2) * (Polynomial.X ^ (n - (k + 1)) * qBinom n (k + 1)) =
              Polynomial.X ^ (n + 1) * qBinom n (k + 1) := by
            rw [← mul_assoc, ← pow_add, show k + 2 + (n - (k + 1)) = n + 1 by omega]
          have hexp2 : Polynomial.X ^ (n - k) * (Polynomial.X ^ (k + 1) * qBinom n (k + 1)) =
              Polynomial.X ^ (n + 1) * qBinom n (k + 1) := by
            rw [← mul_assoc, ← pow_add, show n - k + (k + 1) = n + 1 by omega]
          linear_combination hlhs + h_ih1 + Polynomial.X ^ (n - k) * h_ih2
            - Polynomial.X ^ (k + 2) * hrhs1 - hrhs2 + hexp2 - hexp1

private lemma qBinom_symm {n k : ℕ} (hk : k ≤ n) : qBinom n (n - k) = qBinom n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [qBinom_self, qBinom_zero_right]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [qBinom_self, qBinom_zero_right]
      · have hklt : k < n := by omega
        have hsub1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have hsub2 : n - (k + 1) + 1 = n - k := by omega
        rw [hsub1, qBinom_pascal_alt, hsub2, ih (by omega : k ≤ n), ih (by omega : k + 1 ≤ n)]
        simp only [qBinom]
        ring

private lemma qInt_succ (m : ℕ) : qInt (m + 1) = qInt m + Polynomial.X ^ m := by
  simp [qInt, Finset.sum_range_succ]

private lemma qInt_add (a b : ℕ) : qInt a + Polynomial.X ^ a * qInt b = qInt (a + b) := by
  induction b with
  | zero => simp [qInt]
  | succ b ih =>
    rw [qInt_succ, mul_add, ← add_assoc, ih, ← pow_add, show a + (b + 1) = (a + b) + 1 by omega,
      qInt_succ]

private lemma qFact_succ (m : ℕ) : qFact (m + 1) = qFact m * qInt (m + 1) := by
  simp [qFact, Finset.prod_range_succ]

private lemma qBinom_mul_qFact {n k : ℕ} (hk : k ≤ n) :
    qBinom n k * qFact k * qFact (n - k) = qFact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [qBinom, qFact]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom, qFact]
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub1]
        simp only [qBinom]
        have h1 := ih hkn
        have h2 := ih (show k ≤ n by omega)
        have hfact_sub : qFact (n - k) = qFact (n - (k + 1)) * qInt (n - k) := by
          conv_lhs => rw [hsub2, qFact_succ, ← hsub2]
        have hqint_split : qInt (n - k) + Polynomial.X ^ (n - k) * qInt (k + 1) = qInt (n + 1) := by
          rw [qInt_add, show n - k + (k + 1) = n + 1 by omega]
        rw [qFact_succ k] at h1
        rw [hfact_sub] at h2
        rw [add_mul, add_mul, hfact_sub, qFact_succ k, qFact_succ n]
        linear_combination qInt (n - k) * h1 +
          Polynomial.X ^ (n - k) * qInt (k + 1) * h2 +
          qFact n * hqint_split
      · have hkeq : k = n := by omega
        subst hkeq
        simp [qBinom_self, qFact]

private lemma qBinomK_zero_right {K : Type*} [CommRing K] (n : ℕ) (q : K) :
    qBinomK n 0 q = 1 := by
  simp [qBinomK, qBinom_zero_right]

private lemma qBinomK_eq_zero_of_lt {K : Type*} [CommRing K] {n k : ℕ} (h : n < k) (q : K) :
    qBinomK n k q = 0 := by
  simp [qBinomK, qBinom_eq_zero_of_lt h]

private lemma qBinomK_self {K : Type*} [CommRing K] (n : ℕ) (q : K) :
    qBinomK n n q = 1 := by
  simp [qBinomK, qBinom_self]

private lemma qBinomK_symm {K : Type*} [CommRing K] {n k : ℕ} (hk : k ≤ n) (q : K) :
    qBinomK n (n - k) q = qBinomK n k q := by
  simp [qBinomK, qBinom_symm hk]

private lemma qBinomK_pascal {K : Type*} [CommRing K] (n k : ℕ) (q : K) :
    qBinomK (n + 1) (k + 1) q = qBinomK n (k + 1) q + q ^ (n - k) * qBinomK n k q := by
  simp [qBinomK, qBinom, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X]

private lemma qBinomK_pascal_alt {K : Type*} [CommRing K] (n k : ℕ) (q : K) :
    qBinomK (n + 1) (k + 1) q = q ^ (k + 1) * qBinomK n (k + 1) q + qBinomK n k q := by
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom K) q) (qBinom_pascal_alt n k)
  simpa [qBinomK, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X] using h

private lemma qBinomK_mul_qFactK {K : Type*} [CommRing K] {n k : ℕ} (hk : k ≤ n) (q : K) :
    qBinomK n k q * qFactK k q * qFactK (n - k) q = qFactK n q := by
  have hev : ∀ m : ℕ, (qFact m).eval₂ (Int.castRingHom K) q = qFactK m q := by
    intro m
    simp [qFact, qFactK, qInt, Polynomial.eval₂_finsetProd, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom K) q) (qBinom_mul_qFact hk)
  simpa [qBinomK, Polynomial.eval₂_mul, hev] using h

-- Inversion sum over k-subsets of Fin n equals qBinomK n k q
private lemma invFin_image_castSucc {n : ℕ} (T : Finset (Fin n)) :
    invFin (T.image Fin.castSucc) = invFin T := by
  unfold invFin
  refine Finset.card_bij (fun p hp => (p.1.castLT (by
      have hp' := (Finset.mem_filter.mp hp).2
      have := p.2.isLt
      have : p.1.val < p.2.val := hp'.1
      omega), p.2.castLT (by
      have hp2 := (Finset.mem_filter.mp hp).2.2.2
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hp2
      rw [← hy]; exact y.isLt))) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hp.2.2
    refine ⟨hp.1, ?_, ?_⟩
    · intro hmem
      apply hp.2.1
      refine Finset.mem_image.mpr ⟨_, hmem, ?_⟩
      ext; rfl
    · have : p.2.castLT (by rw [← hy_eq]; exact y.isLt) = y := by
        ext; simp [← hy_eq]
      rw [this]; exact hy
  · intro p1 _ p2 _ heq
    simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLT] at heq
    exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.1.castSucc, q.2.castSucc), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨Fin.castSucc_lt_castSucc_iff.mpr hq.1, ?_, ⟨q.2, hq.2.2, rfl⟩⟩
      rintro ⟨y, hy, hy_eq⟩
      exact hq.2.1 (Fin.castSucc_injective n hy_eq ▸ hy)
    · ext <;> rfl

private lemma invFin_insert_last {n : ℕ} (T : Finset (Fin n)) :
    invFin (insert (Fin.last n) (T.image Fin.castSucc)) = invFin T + (n - T.card) := by
  let S := insert (Fin.last n) (T.image Fin.castSucc)
  let P1 := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    fun p => p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S ∧ p.2 ≠ Fin.last n
  let P2 := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
    fun p => p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S ∧ p.2 = Fin.last n
  have hunion : ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
      fun p => p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S) = P1 ∪ P2 := by
    ext p; simp only [P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [P1, P2, Finset.mem_filter] at h1 h2; exact h1.2.2.2.2 h2.2.2.2.2
  change ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
      fun p => p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card = invFin T + (n - T.card)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hP1 : P1.card = invFin T := by
    rw [← invFin_image_castSucc T]
    unfold invFin
    congr 1; ext p
    simp only [P1, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, h1, h2 | h2, hne⟩
      · exact absurd h2 hne
      · exact ⟨hlt, fun hm => h1 (Or.inr hm), h2⟩
    · rintro ⟨hlt, h1, h2⟩
      have hne : p.2 ≠ Fin.last n := by
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h2
        rw [← hy]; exact Fin.castSucc_ne_last y
      have h1ne : p.1 ≠ Fin.last n := by
        intro heq; rw [heq] at hlt; exact absurd hlt (not_lt.mpr (Fin.le_last p.2))
      exact ⟨hlt, by rintro (h | h); exact h1ne h; exact h1 h, Or.inr h2, hne⟩
  have hP2 : P2.card = n - T.card := by
    have hcomp : (Finset.univ \ T).card = n - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [← hcomp]
    refine Finset.card_bij (fun p hp => p.1.castLT (by
        have hp' : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2.1
        have := p.2.isLt
        omega)) ?_ ?_ ?_
    · intro p hp
      simp only [P2, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hp
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hmem
      apply hp.2.1
      right
      refine Finset.mem_image.mpr ⟨_, hmem, ?_⟩
      ext; rfl
    · intro p1 hp1 p2 hp2 heq
      simp only [P2, Finset.mem_filter] at hp1 hp2
      simp only [Fin.ext_iff, Fin.val_castLT] at heq
      exact Prod.ext (Fin.ext heq) (hp1.2.2.2.2.trans hp2.2.2.2.2.symm)
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
      refine ⟨(x.castSucc, Fin.last n), ?_, by ext; rfl⟩
      simp only [P2, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      refine ⟨Fin.castSucc_lt_last x, ?_, Or.inl trivial, trivial⟩
      rintro (h | ⟨y, hy, hy_eq⟩)
      · exact Fin.castSucc_ne_last x h
      · exact hx (Fin.castSucc_injective n hy_eq ▸ hy)
  rw [hP1, hP2]

private lemma sum_pow_invFin {K : Type*} [CommRing K] (n k : ℕ) (q : K) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, q ^ (invFin S) = qBinomK n k q := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qBinomK_zero_right, invFin]
    | succ k =>
      have : (Finset.univ : Finset (Fin 0)).powersetCard (k + 1) = ∅ := by
        rw [Finset.powersetCard_eq_empty]; simp
      rw [this, Finset.sum_empty, qBinomK_eq_zero_of_lt (Nat.succ_pos k)]
  | succ n ih =>
    cases k with
    | zero => simp [qBinomK_zero_right, invFin]
    | succ k =>
      let A := ((Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1)).filter
        (fun S => Fin.last n ∉ S)
      let B := ((Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1)).filter
        (fun S => Fin.last n ∈ S)
      have hsplit : (Finset.univ : Finset (Fin (n + 1))).powersetCard (k + 1) = A ∪ B := by
        ext S; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]; intro S hA hB
        simp only [A, B, Finset.mem_filter] at hA hB; exact hA.2 hB.2
      rw [hsplit, Finset.sum_union hdisj, qBinomK_pascal]
      have hA : ∑ S ∈ A, q ^ invFin S = qBinomK n (k + 1) q := by
        rw [← ih (k + 1)]
        symm
        refine Finset.sum_bij (fun T _ => T.image Fin.castSucc) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_image]
          refine ⟨by rw [Finset.card_image_of_injective _ (Fin.castSucc_injective n), hT.2], ?_⟩
          rintro ⟨y, _, hy⟩; exact Fin.castSucc_ne_last y hy
        · intro T1 _ T2 _ heq
          ext x
          have := Finset.ext_iff.mp heq x.castSucc
          simp [Finset.mem_image] at this
          exact this
        · intro S hS
          simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
          let T := S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
          have himg : T.image Fin.castSucc = S := by
            ext x
            simp only [T, Finset.mem_image, Finset.mem_preimage]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              refine Fin.lastCases (fun h => absurd h hS.2) (fun y h => ⟨y, h, rfl⟩) x hx
          refine ⟨T, ?_, himg⟩
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective n), himg, hS.1]
        · intro T _; rw [invFin_image_castSucc]
      have hB : ∑ S ∈ B, q ^ invFin S = q ^ (n - k) * qBinomK n k q := by
        rw [← ih k, Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun T _ => insert (Fin.last n) (T.image Fin.castSucc)) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hnot : Fin.last n ∉ T.image Fin.castSucc := by
            simp only [Finset.mem_image]; rintro ⟨y, _, hy⟩; exact Fin.castSucc_ne_last y hy
          simp only [B, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_insert]
          exact ⟨by rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ (Fin.castSucc_injective n), hT.2], Or.inl trivial⟩
        · intro T1 _ T2 _ heq
          ext x
          have := Finset.ext_iff.mp heq x.castSucc
          simp [Finset.mem_insert, Finset.mem_image, Fin.castSucc_ne_last] at this
          exact this
        · intro S hS
          simp only [B, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
          let T := (S.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn
          have himg : T.image Fin.castSucc = S.erase (Fin.last n) := by
            ext x
            simp only [T, Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · rintro ⟨hne, hx⟩
              refine Fin.lastCases (fun h _ => absurd rfl h) (fun y h1 h2 => ⟨y, ⟨h1, h2⟩, rfl⟩)
                x hne hx
          have hins : insert (Fin.last n) (T.image Fin.castSucc) = S := by
            rw [himg, Finset.insert_erase hS.2]
          refine ⟨T, ?_, hins⟩
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hcard := Finset.card_image_of_injective T (Fin.castSucc_injective n)
          rw [himg, Finset.card_erase_of_mem hS.2, hS.1] at hcard
          omega
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          rw [invFin_insert_last, hT.2, pow_add, mul_comm]
      rw [hA, hB]

/-! ### Section 2: Lemma 6.7 (q-Binomial Theorem), Lemma 6.9 (F recurrence), Lemma 6.10 (S recurrence), Prop 6.11, Prop 6.12 -/

private lemma qPochInv_zero {K : Type*} [Field K] (a q : K) : qPochInv a q 0 = 1 := by
  simp [qPochInv]

private lemma qPochInv_succ {K : Type*} [Field K] (a q : K) (m : ℕ) :
    qPochInv a q (m + 1) = qPochInv a q m * (1 - a * q ^ (-(m : ℤ))) := by
  simp [qPochInv, Finset.prod_range_succ]

private lemma qBinom_prod {K : Type*} [CommRing K] (m : ℕ) (q : K) :
    ∏ j ∈ Finset.range m, (1 + Polynomial.C (q ^ j) * Polynomial.X) =
      ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (q ^ (r * (r - 1) / 2) * qBinomK m r q) * Polynomial.X ^ r := by
  induction m with
  | zero => simp [qBinomK_zero_right]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ' _ (m + 1)]
    conv_lhs => rw [Finset.sum_range_succ' _ m]
    simp only [Nat.zero_mul, Nat.zero_div, pow_zero, qBinomK_zero_right, mul_one, map_one]
    -- Reindex right-hand side sum over r ∈ range (m+1) as split sum
    have hsplit : ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (q ^ ((r + 1) * (r + 1 - 1) / 2) * qBinomK (m + 1) (r + 1) q) *
          Polynomial.X ^ (r + 1) =
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (q ^ ((r + 1) * r / 2) * qBinomK m (r + 1) q) * Polynomial.X ^ (r + 1)) +
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C (q ^ ((r + 1) * r / 2) * (q ^ (m - r) * qBinomK m r q)) *
            Polynomial.X ^ (r + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show r + 1 - 1 = r by omega, qBinomK_pascal, mul_add, map_add, add_mul]
    rw [hsplit]
    have h1 : ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (q ^ ((r + 1) * r / 2) * qBinomK m (r + 1) q) * Polynomial.X ^ (r + 1) =
        ∑ r ∈ Finset.range m,
          Polynomial.C (q ^ ((r + 1) * (r + 1 - 1) / 2) * qBinomK m (r + 1) q) *
            Polynomial.X ^ (r + 1) := by
      rw [Finset.sum_range_succ _ m, qBinomK_eq_zero_of_lt (Nat.lt_succ_self m), mul_zero, map_zero,
        zero_mul, add_zero]
      refine Finset.sum_congr rfl fun r _ => by simp
    have h2 : ∑ r ∈ Finset.range (m + 1),
        Polynomial.C (q ^ (r * (r - 1) / 2) * qBinomK m r q) * Polynomial.X ^ r *
          (Polynomial.C (q ^ m) * Polynomial.X) =
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (q ^ ((r + 1) * r / 2) * (q ^ (m - r) * qBinomK m r q)) *
            Polynomial.X ^ (r + 1) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hexp : q ^ (r * (r - 1) / 2) * q ^ m = q ^ ((r + 1) * r / 2) * q ^ (m - r) := by
        rw [← pow_add, ← pow_add, tri_succ r]; congr 1; omega
      have hmul : (q ^ (r * (r - 1) / 2) * qBinomK m r q) * q ^ m =
          q ^ ((r + 1) * r / 2) * (q ^ (m - r) * qBinomK m r q) := by
        linear_combination qBinomK m r q * hexp
      rw [pow_succ, ← mul_assoc]
      calc Polynomial.C (q ^ (r * (r - 1) / 2) * qBinomK m r q) * Polynomial.X ^ r *
              Polynomial.C (q ^ m) * Polynomial.X
          = Polynomial.C (q ^ (r * (r - 1) / 2) * qBinomK m r q * q ^ m) *
              Polynomial.X ^ r * Polynomial.X := by simp only [map_mul]; ring
        _ = Polynomial.C (q ^ ((r + 1) * r / 2) * (q ^ (m - r) * qBinomK m r q)) *
              (Polynomial.X ^ r * Polynomial.X) := by rw [hmul, mul_assoc]
    rw [h1, h2]
    ring

-- Lemma 6.7: prod_{j=a}^{b-1} (1 + q^{-j} X) = sum_{r=0}^{b-a} q^{C(r+1,2) - b*r} [b-a, r]_q X^r
private lemma qBinom_prod_inv {K : Type*} [Field K] {a b : ℕ} (hab : a ≤ b) (q : K) (hq : q ≠ 0) :
    ∏ j ∈ Finset.Ico a b, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) =
      ∑ r ∈ Finset.range (b - a + 1),
        Polynomial.C
          (q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (b : ℤ) * (r : ℤ)) * qBinomK (b - a) r q) *
        Polynomial.X ^ r := by
  have hcomp := congrArg (fun P => P.comp (Polynomial.C (q ^ (-((b - 1 : ℕ) : ℤ))) * Polynomial.X))
    (qBinom_prod (b - a) q)
  by_cases hba : a = b
  · subst hba; simp [qBinomK_zero_right]
  · have hb1 : 1 ≤ b := by omega
    have hpow_comp : ∀ (c : K) (e : ℕ),
        (Polynomial.C c * Polynomial.X ^ e).comp
          (Polynomial.C (q ^ (-((b - 1 : ℕ) : ℤ))) * Polynomial.X) =
        Polynomial.C (c * q ^ (-((b - 1 : ℕ) : ℤ) * (e : ℤ))) * Polynomial.X ^ e := by
      intro c e
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← zpow_natCast, ← zpow_mul]
    have hlhs : (∏ j ∈ Finset.range (b - a), (1 + Polynomial.C (q ^ j) * Polynomial.X)).comp
          (Polynomial.C (q ^ (-((b - 1 : ℕ) : ℤ))) * Polynomial.X) =
        ∏ j ∈ Finset.Ico a b, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
      rw [Polynomial.prod_comp]
      refine Finset.prod_bij (fun j _ => b - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_range] at hj1 hj2; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨b - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.X_comp, ← mul_assoc, ← map_mul, ← zpow_natCast, ← zpow_add₀ hq]
        have hexp : (j : ℤ) + -((b - 1 : ℕ) : ℤ) = -((b - 1 - j : ℕ) : ℤ) := by
          have h1 : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
          have h2 : ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - (j : ℤ) := by omega
          linarith
        rw [hexp]
    have hrhs : (∑ r ∈ Finset.range (b - a + 1),
          Polynomial.C (q ^ (r * (r - 1) / 2) * qBinomK (b - a) r q) * Polynomial.X ^ r).comp
          (Polynomial.C (q ^ (-((b - 1 : ℕ) : ℤ))) * Polynomial.X) =
        ∑ r ∈ Finset.range (b - a + 1),
          Polynomial.C
            (q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (b : ℤ) * (r : ℤ)) * qBinomK (b - a) r q) *
          Polynomial.X ^ r := by
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hpow_comp]
      congr 2
      have htri : ((r * (r + 1) / 2 : ℕ) : ℤ) = ((r * (r - 1) / 2 : ℕ) : ℤ) + (r : ℤ) := by
        have hnat : r * (r + 1) / 2 = r * (r - 1) / 2 + r := by
          have := tri_succ r
          rw [mul_comm r (r + 1)]; exact this
        exact_mod_cast hnat
      have hexp : q ^ (r * (r - 1) / 2) * q ^ (-((b - 1 : ℕ) : ℤ) * (r : ℤ)) =
          q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (b : ℤ) * (r : ℤ)) := by
        rw [← zpow_natCast, ← zpow_add₀ hq]
        congr 1
        have hb' : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
        rw [htri, hb']; ring
      linear_combination qBinomK (b - a) r q * hexp
    rw [← hlhs, ← hrhs]
    exact hcomp

private lemma comp_qinv_monomial {K : Type*} [Field K] (q : K) (c : K) (e : ℕ) :
    (Polynomial.C c * Polynomial.X ^ e).comp (Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X) =
      Polynomial.C (c * q ^ (-(e : ℤ))) * Polynomial.X ^ e := by
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← zpow_natCast, ← zpow_mul]
  congr 3; ring

-- Lemma 6.9: F(n, m+1, z) = (1 + q^{-1} z) F(n, m, q^{-1} z) - q^{-(n+m)} t F(n, m, z)
private lemma Fpoly_recurrence {K : Type*} [Field K] (n m : ℕ) (q t : K) (hq : q ≠ 0) :
    Fpoly n (m + 1) q t =
      (1 + Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X) *
        (Fpoly n m q t).comp (Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X) -
      Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) * Fpoly n m q t := by
  unfold Fpoly
  simp_rw [Polynomial.sum_comp, comp_qinv_monomial]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hαn : α < n := Finset.mem_range.mp hα
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hlhs_split :
      (∑ β ∈ Finset.range (m + 2),
        Polynomial.C
          (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m + 1 - β) *
            q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                 ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinomK (n - 1) α q * qBinomK (m + 1) β q) *
        Polynomial.X ^ (α + β)) =
      (∑ β ∈ Finset.range (m + 1),
        Polynomial.C
          (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m + 1 - β) *
            q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                 ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinomK (n - 1) α q * qBinomK m β q) *
        Polynomial.X ^ (α + β)) +
      (∑ β ∈ Finset.range (m + 1),
        Polynomial.C
          (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
            q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                 (((β + 1) * β / 2 : ℕ) : ℤ) - ((β + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinomK (n - 1) α q * (q ^ (m - β) * qBinomK m β q)) *
        Polynomial.X ^ (α + (β + 1))) := by
    conv_lhs => rw [Finset.sum_range_succ' _ (m + 1)]
    have hsplit_inner : ∀ β ∈ Finset.range (m + 1),
        Polynomial.C
          (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m + 1 - (β + 1)) *
            q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                 (((β + 1) * (β + 1 - 1) / 2 : ℕ) : ℤ) - ((β + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinomK (n - 1) α q * qBinomK (m + 1) (β + 1) q) *
        Polynomial.X ^ (α + (β + 1)) =
        Polynomial.C
          (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m + 1 - (β + 1)) *
            q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                 (((β + 1) * (β + 1 - 1) / 2 : ℕ) : ℤ) - ((β + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinomK (n - 1) α q * qBinomK m (β + 1) q) *
        Polynomial.X ^ (α + (β + 1)) +
        Polynomial.C
          (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
            q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                 (((β + 1) * β / 2 : ℕ) : ℤ) - ((β + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinomK (n - 1) α q * (q ^ (m - β) * qBinomK m β q)) *
        Polynomial.X ^ (α + (β + 1)) := by
      intro β _
      rw [qBinomK_pascal, mul_add, map_add, add_mul]
      simp only [Nat.add_sub_add_right, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
    have hfirst :
        (∑ β ∈ Finset.range (m + 1),
          Polynomial.C
            (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m + 1 - (β + 1)) *
              q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                   (((β + 1) * (β + 1 - 1) / 2 : ℕ) : ℤ) - ((β + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              qBinomK (n - 1) α q * qBinomK m (β + 1) q) *
          Polynomial.X ^ (α + (β + 1))) +
        Polynomial.C
          (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m + 1 - 0) *
            q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                 ((0 * (0 - 1) / 2 : ℕ) : ℤ) - (0 : ℤ) * ((m + 1 : ℕ) : ℤ)) *
            qBinomK (n - 1) α q * qBinomK (m + 1) 0 q) *
        Polynomial.X ^ (α + 0) =
        ∑ β ∈ Finset.range (m + 1),
          Polynomial.C
            (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m + 1 - β) *
              q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
                   ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * ((m + 1 : ℕ) : ℤ)) *
              qBinomK (n - 1) α q * qBinomK m β q) *
          Polynomial.X ^ (α + β) := by
      conv_rhs => rw [Finset.sum_range_succ' _ m]
      rw [Finset.sum_range_succ _ m]
      simp only [qBinomK_eq_zero_of_lt (Nat.lt_succ_self m), qBinomK_zero_right, mul_zero,
        map_zero, zero_mul, add_zero, CharP.cast_eq_zero]
    linear_combination hfirst
  rw [hlhs_split, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hβm : β ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
  have hsub_eq : m + 1 - β = (m - β) + 1 := by omega
  rw [hsub_eq, qPochInv_succ]
  have htri : (((β + 1) * β / 2 : ℕ) : ℤ) = ((β * (β - 1) / 2 : ℕ) : ℤ) + (β : ℤ) := by
    exact_mod_cast tri_succ β
  have hpow1 : q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
        ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * ((m + 1 : ℕ) : ℤ)) =
      q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + m : ℕ) : ℤ) +
        ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (m : ℤ)) * q ^ (-((α + β : ℕ) : ℤ)) := by
    rw [← zpow_add₀ hq]; congr 1; push_cast; ring
  have hpow2 : (q ^ (-((n - α : ℕ) : ℤ)) * t * q ^ (-((m - β : ℕ) : ℤ))) *
      q ^ (-((α + β : ℕ) : ℤ)) = q ^ (-((n + m : ℕ) : ℤ)) * t := by
    have h1 : q ^ (-((n - α : ℕ) : ℤ)) * q ^ (-((m - β : ℕ) : ℤ)) * q ^ (-((α + β : ℕ) : ℤ)) =
        q ^ (-((n + m : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1
      have hna : ((n - α : ℕ) : ℤ) = (n : ℤ) - (α : ℤ) := Nat.cast_sub hαn.le
      have hmb : ((m - β : ℕ) : ℤ) = (m : ℤ) - (β : ℤ) := Nat.cast_sub hβm
      push_cast [hna, hmb]; ring
    linear_combination t * h1
  have hpow3 : q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
        (((β + 1) * β / 2 : ℕ) : ℤ) - ((β + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) * q ^ (m - β) =
      q ^ (-1 : ℤ) *
      (q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + m : ℕ) : ℤ) +
        ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (m : ℤ)) * q ^ (-((α + β : ℕ) : ℤ))) := by
    rw [← zpow_natCast q (m - β), ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    have hmb : ((m - β : ℕ) : ℤ) = (m : ℤ) - (β : ℤ) := Nat.cast_sub hβm
    rw [htri, hmb]; push_cast; ring
  have hX : (Polynomial.X : Polynomial K) ^ (α + (β + 1)) = Polynomial.X * Polynomial.X ^ (α + β) := by
    rw [show α + (β + 1) = (α + β) + 1 by omega, pow_succ']
  rw [hX, hpow1]
  have hterm1 :
      qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
        (1 - q ^ (-((n - α : ℕ) : ℤ)) * t * q ^ (-((m - β : ℕ) : ℤ))) *
        (q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + m : ℕ) : ℤ) +
          ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (m : ℤ)) * q ^ (-((α + β : ℕ) : ℤ))) *
        qBinomK (n - 1) α q * qBinomK m β q =
      qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
        q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + m : ℕ) : ℤ) +
          ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (m : ℤ)) *
        qBinomK (n - 1) α q * qBinomK m β q * q ^ (-((α + β : ℕ) : ℤ)) -
      q ^ (-((n + m : ℕ) : ℤ)) * t *
        (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
          q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + m : ℕ) : ℤ) +
            ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (m : ℤ)) *
          qBinomK (n - 1) α q * qBinomK m β q) := by
    linear_combination -qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
      q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + m : ℕ) : ℤ) +
        ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (m : ℤ)) *
      qBinomK (n - 1) α q * qBinomK m β q * hpow2
  have hterm2 :
      qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
        q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + (m + 1) : ℕ) : ℤ) +
          (((β + 1) * β / 2 : ℕ) : ℤ) - ((β + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ)) *
        qBinomK (n - 1) α q * (q ^ (m - β) * qBinomK m β q) =
      q ^ (-1 : ℤ) *
        (qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
          q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((n + m : ℕ) : ℤ) +
            ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (m : ℤ)) *
          qBinomK (n - 1) α q * qBinomK m β q * q ^ (-((α + β : ℕ) : ℤ))) := by
    linear_combination qPochInv (q ^ (-((n - α : ℕ) : ℤ)) * t) q (m - β) *
      qBinomK (n - 1) α q * qBinomK m β q * hpow3
  rw [hterm1, hterm2]
  simp only [map_sub, map_mul]
  ring

-- Lemma 6.10: S(n, m+1, z) = (1 + z q^{-n}) S(n, m, q^{-1} z) - q^{-(n+m)} t S(n, m, z)
private lemma Spoly_recurrence {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (q t : K) (hq : q ≠ 0) :
    Spoly n (m + 1) q t =
      (1 + Polynomial.C (q ^ (-(n : ℤ))) * Polynomial.X) *
        (Spoly n m q t).comp (Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X) -
      Polynomial.C (q ^ (-((n + m : ℕ) : ℤ)) * t) * Spoly n m q t := by
  unfold Spoly
  simp_rw [Polynomial.sum_comp, comp_qinv_monomial]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hlhs_split :
      (∑ r ∈ Finset.range (m + 2),
        Polynomial.C
          (qBinomK (m + 1) r q *
            qPochInv (q ^ (-1 : ℤ) * t) q (n + (m + 1) - r - 1) *
            q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
        Polynomial.X ^ r) =
      (∑ r ∈ Finset.range (m + 1),
        Polynomial.C
          (qBinomK m r q *
            qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r) *
            q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
        Polynomial.X ^ r) +
      (∑ r ∈ Finset.range (m + 1),
        Polynomial.C
          (q ^ (m - r) * qBinomK m r q *
            qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
            q ^ ((((r + 1) * (r + 2) / 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
        Polynomial.X ^ (r + 1)) := by
    conv_lhs => rw [Finset.sum_range_succ' _ (m + 1)]
    have hstep : ∀ r ∈ Finset.range (m + 1),
        Polynomial.C
          (qBinomK (m + 1) (r + 1) q *
            qPochInv (q ^ (-1 : ℤ) * t) q (n + (m + 1) - (r + 1) - 1) *
            q ^ ((((r + 1) * (r + 1 + 1) / 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
        Polynomial.X ^ (r + 1) =
        Polynomial.C
          (qBinomK m (r + 1) q *
            qPochInv (q ^ (-1 : ℤ) * t) q (n + m - (r + 1)) *
            q ^ ((((r + 1) * (r + 1 + 1) / 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
        Polynomial.X ^ (r + 1) +
        Polynomial.C
          (q ^ (m - r) * qBinomK m r q *
            qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
            q ^ ((((r + 1) * (r + 2) / 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
        Polynomial.X ^ (r + 1) := by
      intro r _
      have h1 : n + (m + 1) - (r + 1) - 1 = n + m - r - 1 := by omega
      have h2 : n + m - r - 1 = n + m - (r + 1) := by omega
      rw [h1, qBinomK_pascal, add_mul, add_mul, map_add, add_mul, h2]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hfirst :
        (∑ r ∈ Finset.range (m + 1),
          Polynomial.C
            (qBinomK m (r + 1) q *
              qPochInv (q ^ (-1 : ℤ) * t) q (n + m - (r + 1)) *
              q ^ ((((r + 1) * (r + 1 + 1) / 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
          Polynomial.X ^ (r + 1)) +
        Polynomial.C
          (qBinomK (m + 1) 0 q *
            qPochInv (q ^ (-1 : ℤ) * t) q (n + (m + 1) - 0 - 1) *
            q ^ (((0 * (0 + 1) / 2 : ℕ) : ℤ) - (0 : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
        Polynomial.X ^ 0 =
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C
            (qBinomK m r q *
              qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r) *
              q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + (m + 1) : ℕ) : ℤ))) *
          Polynomial.X ^ r := by
      conv_rhs => rw [Finset.sum_range_succ' _ m]
      rw [Finset.sum_range_succ _ m]
      simp only [qBinomK_eq_zero_of_lt (Nat.lt_succ_self m), qBinomK_zero_right, zero_mul,
        map_zero, add_zero, Nat.sub_zero, CharP.cast_eq_zero]
      have hnm : n + (m + 1) - 1 = n + m := by omega
      rw [hnm]
    linear_combination hfirst
  rw [hlhs_split, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hpos : n + m - r = (n + m - r - 1) + 1 := by omega
  have hpoch : qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r) =
      qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
        (1 - q ^ (-1 : ℤ) * t * q ^ (-((n + m - r - 1 : ℕ) : ℤ))) := by
    conv_lhs => rw [hpos]
    exact qPochInv_succ _ _ _
  rw [hpoch]
  have htri : (((r + 1) * (r + 2) / 2 : ℕ) : ℤ) = ((r * (r + 1) / 2 : ℕ) : ℤ) + ((r + 1 : ℕ) : ℤ) := by
    exact_mod_cast tri_succ_up r
  have hpow1 : q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + (m + 1) : ℕ) : ℤ)) =
      q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + m : ℕ) : ℤ)) * q ^ (-(r : ℤ)) := by
    rw [← zpow_add₀ hq]; congr 1; push_cast; ring
  have hpow2 : (q ^ (-1 : ℤ) * t * q ^ (-((n + m - r - 1 : ℕ) : ℤ))) * q ^ (-(r : ℤ)) =
      q ^ (-((n + m : ℕ) : ℤ)) * t := by
    have h1 : q ^ (-1 : ℤ) * q ^ (-((n + m - r - 1 : ℕ) : ℤ)) * q ^ (-(r : ℤ)) =
        q ^ (-((n + m : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1
      have hsub : ((n + m - r - 1 : ℕ) : ℤ) = (n : ℤ) + (m : ℤ) - (r : ℤ) - 1 := by omega
      push_cast; linarith
    linear_combination t * h1
  have hpow3 : q ^ (m - r) *
      q ^ ((((r + 1) * (r + 2) / 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) * ((n + (m + 1) : ℕ) : ℤ)) =
      q ^ (-(n : ℤ)) *
      (q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + m : ℕ) : ℤ)) * q ^ (-(r : ℤ))) := by
    rw [← zpow_natCast q (m - r), ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    have hmr : ((m - r : ℕ) : ℤ) = (m : ℤ) - (r : ℤ) := Nat.cast_sub hrm
    rw [htri, hmr]; push_cast; ring
  rw [hpow1, pow_succ']
  have hterm1 :
      qBinomK m r q *
        (qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
          (1 - q ^ (-1 : ℤ) * t * q ^ (-((n + m - r - 1 : ℕ) : ℤ)))) *
        (q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + m : ℕ) : ℤ)) * q ^ (-(r : ℤ))) =
      qBinomK m r q * qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
        q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + m : ℕ) : ℤ)) * q ^ (-(r : ℤ)) -
      q ^ (-((n + m : ℕ) : ℤ)) * t *
        (qBinomK m r q * qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
          q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + m : ℕ) : ℤ))) := by
    linear_combination -qBinomK m r q * qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
      q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + m : ℕ) : ℤ)) * hpow2
  have hterm2 :
      q ^ (m - r) * qBinomK m r q * qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
        q ^ ((((r + 1) * (r + 2) / 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) * ((n + (m + 1) : ℕ) : ℤ)) =
      q ^ (-(n : ℤ)) *
        (qBinomK m r q * qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) *
          q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * ((n + m : ℕ) : ℤ)) * q ^ (-(r : ℤ))) := by
    linear_combination qBinomK m r q * qPochInv (q ^ (-1 : ℤ) * t) q (n + m - r - 1) * hpow3
  rw [hterm1, hterm2]
  simp only [map_sub, map_mul]
  ring

-- Proposition 6.11 (eq 6.23): (q^{-1} t; q^{-1})_{L-1} * F(L, m, z) = S(L, m, z) * prod_{j=1}^{L-1} (1 + q^{-j} z)
private lemma F_S_identity {K : Type*} [Field K] {L : ℕ} (hL : 1 ≤ L) (m : ℕ)
    (q t : K) (hq : q ≠ 0) :
    Polynomial.C (qPochInv (q ^ (-1 : ℤ) * t) q (L - 1)) * Fpoly L m q t =
      Spoly L m q t * ∏ j ∈ Finset.Ico 1 L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
  induction m with
  | zero =>
    have hS0 : Spoly L 0 q t = Polynomial.C (qPochInv (q ^ (-1 : ℤ) * t) q (L - 1)) := by
      simp [Spoly, qBinomK_zero_right]
    have hF0 : Fpoly L 0 q t =
        ∏ j ∈ Finset.Ico 1 L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
      rw [qBinom_prod_inv hL q hq, show L - 1 + 1 = L by omega]
      unfold Fpoly
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [qPochInv_zero, qBinomK_zero_right, mul_comm (L : ℤ) (α : ℤ)]
    rw [hS0, hF0]
  | succ m ih =>
    rw [Fpoly_recurrence L m q t hq, Spoly_recurrence hL m q t hq, mul_sub]
    have hcomp_ih := congrArg (fun P => P.comp (Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X)) ih
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp] at hcomp_ih
    have hprod_shift :
        (1 + Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X) *
          (∏ j ∈ Finset.Ico 1 L,
            (1 + Polynomial.C (q ^ (-(j : ℤ))) * (Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X))) =
        (1 + Polynomial.C (q ^ (-(L : ℤ))) * Polynomial.X) *
          ∏ j ∈ Finset.Ico 1 L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
      have hrew : ∏ j ∈ Finset.Ico 1 L,
            (1 + Polynomial.C (q ^ (-(j : ℤ))) * (Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X)) =
          ∏ j ∈ Finset.Ico 2 (L + 1), (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
        refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro j1 _ j2 _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro j _
          rw [← mul_assoc, ← map_mul, ← zpow_add₀ hq]
          congr 3; push_cast; ring
      rw [hrew]
      have h1 : (1 + Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X) *
            ∏ j ∈ Finset.Ico 2 (L + 1), (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) =
          ∏ j ∈ Finset.Ico 1 (L + 1), (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
        rw [← Finset.mul_prod_erase (Finset.Ico 1 (L + 1)) _ (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hL⟩)]
        simp only [Nat.cast_one]
        congr 1
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext x; simp only [Finset.mem_Ico, Finset.mem_erase]; omega
      have h2 : (1 + Polynomial.C (q ^ (-(L : ℤ))) * Polynomial.X) *
            ∏ j ∈ Finset.Ico 1 L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) =
          ∏ j ∈ Finset.Ico 1 (L + 1), (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
        rw [Finset.prod_Ico_succ_top hL, mul_comm]
      rw [h1, h2]
    linear_combination (1 + Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X) * hcomp_ih
      - Polynomial.C (q ^ (-((L + m : ℕ) : ℤ)) * t) * ih
      + (Spoly L m q t).comp (Polynomial.C (q ^ (-1 : ℤ)) * Polynomial.X) * hprod_shift

-- Proposition 6.12: Single-column recursion C_{n, k} + C_{n, k-1} = gamma_{n-k} * [n choose k]_q
private lemma CnkK_recurrence {K : Type*} [CommRing K] {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (q t : K) :
    CnkK n k q t + CnkK n (k - 1) q t = gammaK (n - k) q t * qBinomK n k q := by
  unfold CnkK
  have hgam : gammaK (n - (k - 1)) q t = gammaK (n - k) q t * (q ^ (n - k) - t) := by
    unfold gammaK
    have : n - (k - 1) - 1 = (n - k - 1) + 1 := by omega
    rw [this, Finset.prod_range_succ, show (n - k - 1) + 1 = n - k by omega]
  rw [hgam, mul_assoc, ← mul_add]
  congr 1
  have hsplit : ∑ i ∈ Finset.range (k + 1), qBinomK (n - 1 - i) (n - k - 1) q * t ^ i =
      (∑ i ∈ Finset.range k, qBinomK (n - 1 - i) (n - k - 1) q * t ^ i) + t ^ k := by
    rw [Finset.sum_range_succ, show n - 1 - k = n - k - 1 by omega, qBinomK_self, one_mul]
  have hprev : k - 1 + 1 = k := by omega
  rw [hsplit, hprev, sub_mul, Finset.mul_sum, Finset.mul_sum]
  have hcomb :
      (∑ i ∈ Finset.range k, qBinomK (n - 1 - i) (n - k - 1) q * t ^ i) +
      (∑ i ∈ Finset.range k, q ^ (n - k) * (qBinomK (n - 1 - i) (n - k) q * t ^ i)) =
      ∑ i ∈ Finset.range k, qBinomK (n - i) (n - k) q * t ^ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have h1 : n - i = (n - 1 - i) + 1 := by omega
    have h2 : n - k = (n - k - 1) + 1 := by omega
    conv_rhs => rw [h1, h2]
    rw [qBinomK_pascal_alt, ← h2]
    ring
  have hshift :
      (∑ i ∈ Finset.range k, qBinomK (n - i) (n - k) q * t ^ i) + t ^ k -
      (∑ i ∈ Finset.range k, t * (qBinomK (n - 1 - i) (n - k) q * t ^ i)) =
      qBinomK n (n - k) q := by
    have h1 : (∑ i ∈ Finset.range k, qBinomK (n - i) (n - k) q * t ^ i) + t ^ k =
        ∑ i ∈ Finset.range (k + 1), qBinomK (n - i) (n - k) q * t ^ i := by
      rw [Finset.sum_range_succ, qBinomK_self, one_mul]
    have h2 : ∑ i ∈ Finset.range k, t * (qBinomK (n - 1 - i) (n - k) q * t ^ i) =
        ∑ i ∈ Finset.range k, qBinomK (n - (i + 1)) (n - k) q * t ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show n - (i + 1) = n - 1 - i by omega, pow_succ']; ring
    rw [h1, h2, Finset.sum_range_succ' _ k, Nat.sub_zero, pow_zero, mul_one]
    ring
  have hnk : n - (k - 1) - 1 = n - k := by omega
  rw [hnk]
  have hsymm : qBinomK n (n - k) q = qBinomK n k q := qBinomK_symm hkn.le q
  linear_combination hcomb + hshift + hsymm

-- Alternating sum corollary of CnkK_recurrence (gives the single-column case of Theorem 5.1!):
private lemma CnkK_alt_sum {K : Type*} [CommRing K] {n : ℕ} (hn : 1 ≤ n) (q t : K) :
    ∑ k ∈ Finset.range n, (-1 : K) ^ k * (gammaK (n - k) q t * qBinomK n k q) =
      (-1 : K) ^ (n - 1) * ∑ i ∈ Finset.range n, t ^ i := by
  have hC0 : CnkK n 0 q t = gammaK n q t * qBinomK n 0 q := by
    simp [CnkK, qBinomK_self, qBinomK_zero_right]
  have hClast : CnkK n (n - 1) q t = ∑ i ∈ Finset.range n, t ^ i := by
    unfold CnkK gammaK
    rw [show n - (n - 1) = 1 by omega, show n - 1 + 1 = n by omega]
    simp [qBinomK_zero_right]
  have htele : ∀ m : ℕ, m < n →
      ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * (gammaK (n - k) q t * qBinomK n k q) =
        (-1 : K) ^ m * CnkK n m q t := by
    intro m hm
    induction m with
    | zero => simp [hC0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega), ← CnkK_recurrence (by omega) hm q t]
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have h := htele (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, hClast] at h
  exact h


/-! ### Section 3: Adjacent swap identity & Vertical Strip Pieri Rule -/

private lemma pair_swap_algebra {K : Type*} [Field K] {a b u : K} (hab : a ≠ b) (c : ℕ) :
    a ^ c * b ^ (c + 1) * ((a - u * b) / (a - b)) +
    b ^ c * a ^ (c + 1) * ((b - u * a) / (b - a)) =
    u * (a ^ (c + 1) * b ^ c * ((a - u * b) / (a - b)) +
         b ^ (c + 1) * a ^ c * ((b - u * a) / (b - a))) := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  field_simp [h1, h2]
  ring

private lemma perm_sum_pair_swap {n : ℕ} {G : Type*} [AddCommMonoid G]
    (k k' : Fin n) (hkk' : k ≠ k') (f : Equiv.Perm (Fin n) → G) :
    ∑ sigma : Equiv.Perm (Fin n), f sigma =
      ∑ sigma ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin n) => Equiv.Perm.sign s = 1),
        (f sigma + f (sigma * Equiv.swap k k')) := by
  let τ := Equiv.swap k k'
  let S := Finset.univ.filter (fun s : Equiv.Perm (Fin n) => Equiv.Perm.sign s = 1)
  have hsignτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hkk'
  let T := S.image (fun s => s * τ)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs ht
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs htS
    rw [map_mul, htS, hsignτ] at hs
    exact absurd hs (by decide)
  have hunion : (Finset.univ : Finset (Equiv.Perm (Fin n))) = S ∪ T := by
    ext s
    simp only [S, T, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      Finset.mem_image, true_iff]
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h
    · exact Or.inl h
    · right
      refine ⟨s * τ, ?_, ?_⟩
      · rw [map_mul, h, hsignτ]; rfl
      · simp [mul_assoc, τ, Equiv.swap_mul_self]
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_add_distrib]
  intro s1 _ s2 _ heq
  exact mul_right_cancel heq

private lemma adjacent_swap_preserves_lt {n : ℕ} {k k' : Fin n} (hadj : k'.val = k.val + 1)
    {i j : Fin n} (hij : i < j) (hne : (i, j) ≠ (k, k')) :
    Equiv.swap k k' i < Equiv.swap k k' j := by
  change (Equiv.swap k k' i).val < (Equiv.swap k k' j).val
  have hijv : i.val < j.val := hij
  by_cases hi1 : i = k
  · rw [hi1] at hij hne ⊢
    have hj2 : j ≠ k' := fun h => hne (Prod.ext rfl h)
    have hjk : j ≠ k := ne_of_gt hij
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hjk hj2]
    have : j.val ≠ k'.val := fun h => hj2 (Fin.ext h)
    omega
  · by_cases hi2 : i = k'
    · rw [hi2] at hij ⊢
      have hj1 : j ≠ k := by intro h; rw [h] at hij; change k'.val < k.val at hij; omega
      have hj2 : j ≠ k' := ne_of_gt hij
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have : k'.val < j.val := hij
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
      by_cases hj1 : j = k
      · rw [hj1] at hij ⊢; rw [Equiv.swap_apply_left]; have : i.val < k.val := hij; omega
      · by_cases hj2 : j = k'
        · rw [hj2] at hij ⊢
          rw [Equiv.swap_apply_right]
          have : i.val ≠ k.val := fun h => hi1 (Fin.ext h)
          have : i.val < k'.val := hij
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]; exact hijv

-- Adjacent swap identity: if α k + 1 = α k' with k' = k + 1, then hlSum y α u = u * hlSum y (α ∘ swap k k') u
private lemma hlSum_swap_add_one {K : Type*} [Field K] {n : ℕ}
    (y : Fin n → K) (hy : Function.Injective y) (u : K)
    (α : Fin n → ℕ) (k k' : Fin n) (hadj : k'.val = k.val + 1) (hα : α k + 1 = α k') :
    hlSum y α u = u * hlSum y (α ∘ Equiv.swap k k') u := by
  have hkk' : k ≠ k' := fun h => by rw [h] at hadj; omega
  have hlt : k < k' := by change k.val < k'.val; omega
  let τ := Equiv.swap k k'
  unfold hlSum
  rw [perm_sum_pair_swap k k' hkk', perm_sum_pair_swap k k' hkk', Finset.mul_sum]
  refine Finset.sum_congr rfl fun sigma _ => ?_
  -- Factor out (k, k') from both monomial product and rational pair product
  let P_all : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hpair_prod : ∀ (s : Equiv.Perm (Fin n)),
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (y (s i) - u * y (s j)) / (y (s i) - y (s j))) =
      ((y (s k) - u * y (s k')) / (y (s k) - y (s k'))) *
      ∏ p ∈ P_all.erase (k, k'), (y (s p.1) - u * y (s p.2)) / (y (s p.1) - y (s p.2)) := by
    intro s
    have hfl : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (y (s i) - u * y (s j)) / (y (s i) - y (s j))) =
        ∏ p ∈ P_all, (y (s p.1) - u * y (s p.2)) / (y (s p.1) - y (s p.2)) := by
      have hsig : P_all = (Finset.univ : Finset (Fin n)).biUnion
          (fun i => (Finset.univ.filter (fun j : Fin n => i < j)).map
            ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨i, j⟩
        simp only [P_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · intro hij; exact ⟨i, j, hij, rfl⟩
        · rintro ⟨a, b, hab, heq⟩
          cases Prod.mk.inj heq with | intro ha hb => subst ha; subst hb; exact hab
      rw [hsig, Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun i _ => by rw [Finset.prod_map]; rfl
      · intro i1 _ i2 _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm
    rw [hfl, ← Finset.mul_prod_erase P_all _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (k, k'), hlt⟩)]
  have hrest_inv :
      (∏ p ∈ P_all.erase (k, k'),
        (y ((sigma * τ) p.1) - u * y ((sigma * τ) p.2)) /
        (y ((sigma * τ) p.1) - y ((sigma * τ) p.2))) =
      ∏ p ∈ P_all.erase (k, k'),
        (y (sigma p.1) - u * y (sigma p.2)) / (y (sigma p.1) - y (sigma p.2)) := by
    refine Finset.prod_bij (fun p _ => (τ p.1, τ p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_erase] at hp ⊢
      have hltp : p.1 < p.2 := (Finset.mem_filter.mp hp.2).2
      refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, adjacent_swap_preserves_lt hadj hltp hp.1⟩⟩
      intro heq
      have h1 : τ p.1 = k := (Prod.mk.inj heq).1
      have h2 : τ p.2 = k' := (Prod.mk.inj heq).2
      have hp1 : p.1 = k' := by simpa [τ] using congrArg τ h1
      have hp2 : p.2 = k := by simpa [τ] using congrArg τ h2
      rw [hp1, hp2] at hltp
      exact absurd hltp (not_lt.mpr hlt.le)
    · intro p1 _ p2 _ heq
      have h1 := congrArg τ (Prod.mk.inj heq).1
      have h2 := congrArg τ (Prod.mk.inj heq).2
      simp only [τ, Equiv.swap_apply_self] at h1 h2
      exact Prod.ext h1 h2
    · intro q hq
      rw [Finset.mem_erase] at hq
      have hltq : q.1 < q.2 := (Finset.mem_filter.mp hq.2).2
      refine ⟨(τ q.1, τ q.2), ?_, by simp [τ]⟩
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, adjacent_swap_preserves_lt hadj hltq hq.1⟩⟩
      intro heq
      have h1 : τ q.1 = k := (Prod.mk.inj heq).1
      have h2 : τ q.2 = k' := (Prod.mk.inj heq).2
      have hq1 : q.1 = k' := by simpa [τ] using congrArg τ h1
      have hq2 : q.2 = k := by simpa [τ] using congrArg τ h2
      rw [hq1, hq2] at hltq
      exact absurd hltq (not_lt.mpr hlt.le)
    · intro p _
      simp [Equiv.Perm.mul_apply]
  -- Factor monomial products at k and k'
  have hmon_split : ∀ (β : Fin n → ℕ) (s : Equiv.Perm (Fin n)),
      (∏ i : Fin n, y (s i) ^ β i) =
      y (s k) ^ β k * y (s k') ^ β k' * ∏ i ∈ (Finset.univ.erase k).erase k', y (s i) ^ β i := by
    intro β s
    have hk'mem : k' ∈ (Finset.univ : Finset (Fin n)).erase k :=
      Finset.mem_erase.mpr ⟨hkk'.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ hk'mem, mul_assoc]
  have hmon_rest : ∀ (s1 s2 : Equiv.Perm (Fin n)) (β1 β2 : Fin n → ℕ),
      (∀ i, i ≠ k → i ≠ k' → s1 i = s2 i ∧ β1 i = β2 i) →
      (∏ i ∈ (Finset.univ.erase k).erase k', y (s1 i) ^ β1 i) =
      ∏ i ∈ (Finset.univ.erase k).erase k', y (s2 i) ^ β2 i := by
    intro s1 s2 β1 β2 h
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hi
    obtain ⟨hs, hβ⟩ := h i hi.2.1 hi.1
    rw [hs, hβ]
  have hrest_m1 : (∏ i ∈ (Finset.univ.erase k).erase k', y ((sigma * τ) i) ^ α i) =
      ∏ i ∈ (Finset.univ.erase k).erase k', y (sigma i) ^ α i :=
    hmon_rest _ _ _ _ fun i hik hik' => ⟨by simp [Equiv.Perm.mul_apply, τ, Equiv.swap_apply_of_ne_of_ne hik hik'], rfl⟩
  have hrest_m2 : (∏ i ∈ (Finset.univ.erase k).erase k', y (sigma i) ^ (α (τ i))) =
      ∏ i ∈ (Finset.univ.erase k).erase k', y (sigma i) ^ α i :=
    hmon_rest _ _ _ _ fun i hik hik' => ⟨rfl, by simp [τ, Equiv.swap_apply_of_ne_of_ne hik hik']⟩
  have hrest_m3 : (∏ i ∈ (Finset.univ.erase k).erase k', y ((sigma * τ) i) ^ (α (τ i))) =
      ∏ i ∈ (Finset.univ.erase k).erase k', y (sigma i) ^ α i :=
    hmon_rest _ _ _ _ fun i hik hik' => ⟨by simp [Equiv.Perm.mul_apply, τ, Equiv.swap_apply_of_ne_of_ne hik hik'],
      by simp [τ, Equiv.swap_apply_of_ne_of_ne hik hik']⟩
  simp only [Function.comp_apply]
  rw [hpair_prod sigma, hpair_prod (sigma * τ), hrest_inv]
  rw [hmon_split α sigma, hmon_split α (sigma * τ),
      hmon_split (fun i => α (τ i)) sigma, hmon_split (fun i => α (τ i)) (sigma * τ)]
  rw [hrest_m1, hrest_m2, hrest_m3]
  have hsk : (sigma * τ) k = sigma k' := by simp [Equiv.Perm.mul_apply, τ]
  have hsk' : (sigma * τ) k' = sigma k := by simp [Equiv.Perm.mul_apply, τ]
  have hτk : τ k = k' := Equiv.swap_apply_left k k'
  have hτk' : τ k' = k := Equiv.swap_apply_right k k'
  rw [hsk, hsk', hτk, hτk', ← hα]
  have hab : y (sigma k) ≠ y (sigma k') := fun h => hkk' (sigma.injective (hy h))
  have halg := pair_swap_algebra (u := u) hab (α k)
  linear_combination (∏ i ∈ (Finset.univ.erase k).erase k', y (sigma i) ^ α i) *
    (∏ p ∈ P_all.erase (k, k'), (y (sigma p.1) - u * y (sigma p.2)) / (y (sigma p.1) - y (sigma p.2))) *
    halg

-- Sorting lemma: any α : Fin n → ℕ with (i < j → α j ≤ α i + 1) satisfies
-- hlSum y α u = u ^ invCount α * hlSum y λ u for the unique antitone λ with the same fiber counts!
private lemma exists_adj_inv_of_not_antitone {n : ℕ} {α : Fin n → ℕ} (hnot : ¬ Antitone α) :
    ∃ k k' : Fin n, k'.val = k.val + 1 ∧ α k < α k' := by
  by_contra hno
  push Not at hno
  apply hnot
  intro i j hij
  change i.val ≤ j.val at hij
  have hstep : ∀ d : ℕ, ∀ (a b : Fin n), b.val = a.val + d → α b ≤ α a := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : b = a := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro a b hab
      let m : Fin n := ⟨a.val + d, by have := b.isLt; omega⟩
      have hm : α m ≤ α a := ih a m rfl
      have hbm : α b ≤ α m := hno m b (by simp [m]; omega)
      exact hbm.trans hm
  exact hstep (j.val - i.val) i j (by omega)

private lemma invCount_swap_adj {n : ℕ} {α : Fin n → ℕ} {k k' : Fin n}
    (hadj : k'.val = k.val + 1) (hinv : α k < α k') :
    invCount (α ∘ Equiv.swap k k') + 1 = invCount α := by
  let τ := Equiv.swap k k'
  have hlt : k < k' := by change k.val < k'.val; omega
  let A := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ α p.1 < α p.2
  let B := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ α (τ p.1) < α (τ p.2)
  change B.card + 1 = A.card
  have hmem : (k, k') ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hinv⟩
  rw [← Finset.card_erase_add_one hmem]
  congr 1
  refine Finset.card_bij (fun p _ => (τ p.1, τ p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p ≠ (k, k') := by
      intro heq; rw [heq] at hp
      simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hp
      omega
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      adjacent_swap_preserves_lt hadj hp.1 hne, hp.2⟩⟩
    intro heq
    have h1 := congrArg τ (Prod.mk.inj heq).1
    have h2 := congrArg τ (Prod.mk.inj heq).2
    simp only [τ, Equiv.swap_apply_self, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
    have : p.1 < p.2 := hp.1
    rw [h1, h2] at this
    exact absurd this (not_lt.mpr hlt.le)
  · intro p1 _ p2 _ heq
    have h1 := congrArg τ (Prod.mk.inj heq).1
    have h2 := congrArg τ (Prod.mk.inj heq).2
    simp only [τ, Equiv.swap_apply_self] at h1 h2
    exact Prod.ext h1 h2
  · intro q hq
    rw [Finset.mem_erase] at hq
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(τ q.1, τ q.2), ?_, by simp [τ]⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, τ, Equiv.swap_apply_self]
    exact ⟨adjacent_swap_preserves_lt hadj hq.2.1 hq.1, hq.2.2⟩

private lemma hlSum_sort_step1 {K : Type*} [Field K] {n : ℕ}
    (y : Fin n → K) (hy : Function.Injective y) (u : K) :
    ∀ c : ℕ, ∀ α : Fin n → ℕ, invCount α = c →
      (∀ i j : Fin n, i < j → α j ≤ α i + 1) →
      ∀ lam : Fin n → ℕ, Antitone lam →
        (∀ r : ℕ, (Finset.univ.filter fun i => α i = r).card =
                  (Finset.univ.filter fun i => lam i = r).card) →
        hlSum y α u = u ^ c * hlSum y lam u := by
  intro c
  induction c with
  | zero =>
    intro α hc _ lam hlam hcard
    have hant : Antitone α := by
      by_contra hnot
      obtain ⟨k, k', hadj, hlt⟩ := exists_adj_inv_of_not_antitone hnot
      have hpos : 0 < invCount α := Finset.card_pos.mpr
        ⟨(k, k'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k.val < k'.val; omega, hlt⟩⟩
      omega
    -- Two antitone functions on Fin n with identical fiber counts are equal!
    have heq : α = lam := by
      -- Compare cumulative counts #{i | r ≤ f i}: for antitone f, r ≤ f j ↔ j.val < #{i | r ≤ f i}!
      have hge : ∀ r : ℕ, (Finset.univ.filter fun i => r ≤ α i).card =
          (Finset.univ.filter fun i => r ≤ lam i).card := by
        intro r
        let M := max (Finset.univ.sup α) (Finset.univ.sup lam) + r
        have hbi2 : ∀ f : Fin n → ℕ, (∀ i, f i ≤ M) → (Finset.univ.filter fun i => r ≤ f i).card =
            ∑ v ∈ Finset.Icc r M, (Finset.univ.filter fun i => f i = v).card := by
          intro f hf
          rw [← Finset.card_biUnion]
          · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_Icc]
            exact ⟨fun hri => ⟨f i, ⟨hri, hf i⟩, rfl⟩, fun ⟨v, ⟨hrv, _⟩, hv⟩ => hv ▸ hrv⟩
          · intro v1 _ v2 _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        rw [hbi2 α (fun i => le_trans (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)) (Nat.le_add_right _ _)),
            hbi2 lam (fun i => le_trans (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)) (Nat.le_add_right _ _))]
        exact Finset.sum_congr rfl fun v _ => hcard v
      have hiff : ∀ (f : Fin n → ℕ), Antitone f → ∀ (r : ℕ) (j : Fin n),
          r ≤ f j ↔ j.val < (Finset.univ.filter fun i => r ≤ f i).card := by
        intro f hf r j
        constructor
        · intro hrj
          have hsub : (Finset.univ.filter fun i : Fin n => i ≤ j) ⊆ Finset.univ.filter fun i => r ≤ f i := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hrj.trans (hf hi)
          have hcard_le : (Finset.univ.filter fun i : Fin n => i ≤ j).card = j.val + 1 := by
            have : (Finset.univ.filter fun i : Fin n => i ≤ j) = Finset.Iic j := by ext i; simp
            rw [this, Fin.card_Iic]
          have := Finset.card_le_card hsub
          omega
        · intro hlt
          by_contra hnot
          have hsub : (Finset.univ.filter fun i => r ≤ f i) ⊆ Finset.univ.filter fun i : Fin n => i < j := by
            intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            by_contra hij
            have : j ≤ i := not_lt.mp hij
            exact hnot (hi.trans (hf this))
          have hcard_lt : (Finset.univ.filter fun i : Fin n => i < j).card = j.val := by
            have : (Finset.univ.filter fun i : Fin n => i < j) = Finset.Iio j := by ext i; simp
            rw [this, Fin.card_Iio]
          have := Finset.card_le_card hsub
          omega
      funext j
      apply le_antisymm
      · exact (hiff lam hlam (α j) j).mpr (by rw [← hge]; exact (hiff α hant (α j) j).mp le_rfl)
      · exact (hiff α hant (lam j) j).mpr (by rw [hge]; exact (hiff lam hlam (lam j) j).mp le_rfl)
    rw [heq, pow_zero, one_mul]
  | succ c ih =>
    intro α hc hstep lam hlam hcard
    have hnot : ¬ Antitone α := by
      intro hant
      have hz : invCount α = 0 := by
        rw [invCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ h; have := hant h.1.le; omega
      omega
    obtain ⟨k, k', hadj, hlt⟩ := exists_adj_inv_of_not_antitone hnot
    have hα_eq : α k + 1 = α k' := by
      have := hstep k k' (by change k.val < k'.val; omega)
      omega
    let τ := Equiv.swap k k'
    have hinv' : invCount (α ∘ τ) = c := by
      have := invCount_swap_adj hadj hlt
      dsimp only [τ] at *; omega
    have hstep' : ∀ i j : Fin n, i < j → (α ∘ τ) j ≤ (α ∘ τ) i + 1 := by
      intro i j hij
      by_cases heq : (i, j) = (k, k')
      · have hi : i = k := (Prod.mk.inj heq).1
        have hj : j = k' := (Prod.mk.inj heq).2
        subst hi; subst hj
        simp only [Function.comp_apply, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
        omega
      · exact hstep (τ i) (τ j) (adjacent_swap_preserves_lt hadj hij heq)
    have hcard' : ∀ r : ℕ, (Finset.univ.filter fun i => (α ∘ τ) i = r).card =
        (Finset.univ.filter fun i => lam i = r).card := by
      intro r
      rw [← hcard r]
      refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
        exact hi
      · intro i1 _ i2 _ h; exact τ.injective h
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [τ, hj]⟩, by simp [τ]⟩
    rw [hlSum_swap_add_one y hy u α k k' hadj hα_eq, ih (α ∘ τ) hinv' hstep' lam hlam hcard',
      pow_succ', mul_assoc]

/-! ### Section 4: Polynomial Lagrange interpolation & Single-row recursion -/

private lemma coeff_prod_X_sub_C {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → K) :
    ∀ r ≤ S.card,
      (∏ s ∈ S, (Polynomial.X - Polynomial.C (f s))).coeff (S.card - r) =
        (-1 : K) ^ r * ∑ T ∈ S.powersetCard r, ∏ s ∈ T, f s := by
  induction S using Finset.induction with
  | empty =>
    intro r hr
    have : r = 0 := by simp at hr; omega
    subst this; simp
  | insert a S ha ih =>
    intro r hr
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    cases r with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, one_mul, Finset.powersetCard_zero, Finset.sum_singleton,
        Finset.prod_empty]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hdeg : (∏ s ∈ S, (Polynomial.X - Polynomial.C (f s))).natDegree ≤ S.card := by
        calc (∏ s ∈ S, (Polynomial.X - Polynomial.C (f s))).natDegree
            ≤ ∑ s ∈ S, (Polynomial.X - Polynomial.C (f s)).natDegree := Polynomial.natDegree_prod_le S _
          _ ≤ ∑ _s ∈ S, 1 := Finset.sum_le_sum (f := fun s => (Polynomial.X - Polynomial.C (f s)).natDegree)
              (fun s _ => Polynomial.natDegree_X_sub_C_le (f s))
          _ = S.card := by simp
      have hgt : (∏ s ∈ S, (Polynomial.X - Polynomial.C (f s))).coeff (S.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h0 := ih 0 (Nat.zero_le _)
      simp at h0
      rw [hgt, mul_zero, sub_zero, h0]
    | succ r =>
      have hrS : r ≤ S.card := by rw [Finset.card_insert_of_notMem ha] at hr; omega
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [Finset.sum_image]
        · have hsub1 : S.card + 1 - (r + 1) = S.card - r := by omega
          rw [hsub1, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have hterm2 : (∏ s ∈ S, (Polynomial.X - Polynomial.C (f s))).coeff (S.card - r) =
              (-1 : K) ^ r * ∑ T ∈ S.powersetCard r, ∏ s ∈ T, f s := ih r hrS
          have hterm1 : (Polynomial.X * ∏ s ∈ S, (Polynomial.X - Polynomial.C (f s))).coeff (S.card - r) =
              (-1 : K) ^ (r + 1) * ∑ T ∈ S.powersetCard (r + 1), ∏ s ∈ T, f s := by
            by_cases hlt : r + 1 ≤ S.card
            · have hpos : S.card - r = (S.card - (r + 1)) + 1 := by omega
              rw [hpos, Polynomial.coeff_X_mul, ih (r + 1) hlt]
            · have hreq : r = S.card := by omega
              subst hreq
              simp only [Nat.sub_self, Polynomial.coeff_X_mul_zero]
              rw [Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self _), Finset.sum_empty, mul_zero]
          rw [hterm1, hterm2]
          have himg : ∑ T ∈ S.powersetCard r, ∏ s ∈ insert a T, f s =
              f a * ∑ T ∈ S.powersetCard r, ∏ s ∈ T, f s := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T hT => ?_
            have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
            rw [Finset.prod_insert haT]
          rw [himg, pow_succ]
          ring
        · intro T1 hT1 T2 hT2 heq
          have ha1 : a ∉ T1 := fun h => ha ((Finset.mem_powersetCard.mp hT1).1 h)
          have ha2 : a ∉ T2 := fun h => ha ((Finset.mem_powersetCard.mp hT2).1 h)
          have := congrArg (fun U => U.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]
        intro U hU1 hU2
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hU2
        exact ha ((Finset.mem_powersetCard.mp hU1).1 (Finset.mem_insert_self a T))

-- Lagrange interpolation identity for prod_s (X - t y_s) - prod_s (X - y_s)
private lemma lagrange_prod_sub_identity {K : Type*} [Field K] {n : ℕ}
    (y : Fin n → K) (hy : Function.Injective y) (t : K) :
    (∏ s : Fin n, (Polynomial.X - Polynomial.C (t * y s))) -
      (∏ s : Fin n, (Polynomial.X - Polynomial.C (y s))) =
    Polynomial.C (1 - t) * ∑ j : Fin n,
      Polynomial.C (y j * ∏ s ∈ Finset.univ.erase j, (y j - t * y s) / (y j - y s)) *
        ∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y s)) := by
  classical
  let Q : Polynomial K :=
    ((∏ s : Fin n, (Polynomial.X - Polynomial.C (t * y s))) -
      (∏ s : Fin n, (Polynomial.X - Polynomial.C (y s)))) -
    Polynomial.C (1 - t) * ∑ j : Fin n,
      Polynomial.C (y j * ∏ s ∈ Finset.univ.erase j, (y j - t * y s) / (y j - y s)) *
        ∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y s))
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  -- Step 1: Q vanishes at every y r
  have heval : ∀ r : Fin n, Q.eval (y r) = 0 := by
    intro r
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_X]
    have hP1 : (∏ s : Fin n, (y r - y s)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (sub_self (y r))
    have hPt : (∏ s : Fin n, (y r - t * y s)) =
        (1 - t) * y r * ∏ s ∈ Finset.univ.erase r, (y r - t * y s) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      ring
    have hsum : ∑ j : Fin n,
        (y j * ∏ s ∈ Finset.univ.erase j, (y j - t * y s) / (y j - y s)) *
          ∏ s ∈ Finset.univ.erase j, (y r - y s) =
        y r * ∏ s ∈ Finset.univ.erase r, (y r - t * y s) := by
      rw [Finset.sum_eq_single r]
      · rw [mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun s hs => ?_
        have hne : y r - y s ≠ 0 := sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hs).1 (hy h).symm
        exact div_mul_cancel₀ _ hne
      · intro j _ hjr
        have : (∏ s ∈ Finset.univ.erase j, (y r - y s)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjr.symm, Finset.mem_univ r⟩) (sub_self _)
        rw [this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hP1, hPt, hsum]
    ring
  -- Step 2: Q.coeff k = 0 for all k ≥ n (so if Q ≠ 0, Q.natDegree < n)
  have hdeg_lt : ∀ k : ℕ, n ≤ k → Q.coeff k = 0 := by
    intro k hk
    have hP_monic : ∀ f : Fin n → K, (∏ s : Fin n, (Polynomial.X - Polynomial.C (f s))).Monic ∧
        (∏ s : Fin n, (Polynomial.X - Polynomial.C (f s))).natDegree = n := by
      intro f
      refine ⟨Polynomial.monic_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _, ?_⟩
      rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _]
      simp
    have hsub_zero : ((∏ s : Fin n, (Polynomial.X - Polynomial.C (t * y s))) -
        (∏ s : Fin n, (Polynomial.X - Polynomial.C (y s)))).coeff k = 0 := by
      rw [Polynomial.coeff_sub]
      by_cases hkn : k = n
      · rw [hkn]
        have h1 := hP_monic (fun s => t * y s)
        have h2 := hP_monic y
        have hc1 : (∏ s : Fin n, (Polynomial.X - Polynomial.C (t * y s))).coeff n = 1 :=
          (congrArg (fun m => (∏ s : Fin n, (Polynomial.X - Polynomial.C (t * y s))).coeff m) h1.2.symm).trans
            h1.1.coeff_natDegree
        have hc2 : (∏ s : Fin n, (Polynomial.X - Polynomial.C (y s))).coeff n = 1 :=
          (congrArg (fun m => (∏ s : Fin n, (Polynomial.X - Polynomial.C (y s))).coeff m) h2.2.symm).trans
            h2.1.coeff_natDegree
        rw [hc1, hc2, sub_self]
      · have hgt : n < k := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hP_monic _).2]; exact hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hP_monic _).2]; exact hgt), sub_self]
    have hsum_zero : (Polynomial.C (1 - t) * ∑ j : Fin n,
        Polynomial.C (y j * ∏ s ∈ Finset.univ.erase j, (y j - t * y s) / (y j - y s)) *
          ∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y s))).coeff k = 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_zero, mul_zero]
      intro j _
      rw [Polynomial.coeff_C_mul]
      have hdegj : (∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y s))).natDegree < n := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        have := j.isLt; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdegj hk), mul_zero]
    simp only [Q, Polynomial.coeff_sub, hsub_zero, hsum_zero, sub_self]
  -- Step 3: conclude Q = 0 since Q has n distinct roots!
  by_contra hQne
  have hQdeg : Q.natDegree < n := by
    by_contra hge
    exact Polynomial.leadingCoeff_ne_zero.mpr hQne (hdeg_lt Q.natDegree (not_lt.mp hge))
  have hroots : (Finset.univ.image y).val ⊆ Q.roots := by
    intro a ha
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr ha)
    exact (Polynomial.mem_roots hQne).mpr (heval r)
  have hcard1 : (Finset.univ.image y).card ≤ Q.roots.card := by
    have hnd : (Finset.univ.image y).val.Nodup := (Finset.univ.image y).nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hroots)
  have hcard2 : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
  rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin] at hcard1
  omega

-- Telescoping elementary symmetric identity:
-- sum_{r=0}^{m-1} (-1)^r y_j^(m-r) e_r(y) = (-1)^(m-1) y_j e_{m-1}(y \ {j})
private lemma sum_alt_pow_elemSymm {K : Type*} [CommRing K] {n : ℕ}
    (y : Fin n → K) (j : Fin n) : ∀ m : ℕ, 1 ≤ m →
      ∑ r ∈ Finset.range m, (-1 : K) ^ r * y j ^ (m - r) * elemSymm r y =
        (-1 : K) ^ (m - 1) * y j *
          ∑ T ∈ (Finset.univ.erase j).powersetCard (m - 1), ∏ s ∈ T, y s := by
  have hsplit : ∀ r : ℕ, elemSymm (r + 1) y =
      (∑ T ∈ (Finset.univ.erase j).powersetCard (r + 1), ∏ s ∈ T, y s) +
      y j * (∑ T ∈ (Finset.univ.erase j).powersetCard r, ∏ s ∈ T, y s) := by
    intro r
    unfold elemSymm
    have huniv : (Finset.univ : Finset (Fin n)) = insert j (Finset.univ.erase j) :=
      (Finset.insert_erase (Finset.mem_univ j)).symm
    have hnot : j ∉ (Finset.univ : Finset (Fin n)).erase j := Finset.notMem_erase j _
    conv_lhs => rw [huniv]
    rw [Finset.powersetCard_succ_insert hnot, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun T hT => ?_
        have hjT : j ∉ T := fun h => hnot ((Finset.mem_powersetCard.mp hT).1 h)
        rw [Finset.prod_insert hjT]
      · intro T1 hT1 T2 hT2 heq
        have hj1 : j ∉ T1 := fun h => hnot ((Finset.mem_powersetCard.mp hT1).1 h)
        have hj2 : j ∉ T2 := fun h => hnot ((Finset.mem_powersetCard.mp hT2).1 h)
        have := congrArg (fun U => U.erase j) heq
        simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using this
    · rw [Finset.disjoint_left]
      intro U hU1 hU2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hU2
      exact hnot ((Finset.mem_powersetCard.mp hU1).1 (Finset.mem_insert_self j T))
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [elemSymm]
    | succ m =>
      rw [Finset.sum_range_succ, show m + 1 + 1 - (m + 1) = 1 by omega, pow_one,
        show m + 1 + 1 - 1 = m + 1 by omega]
      have hfactor : ∑ r ∈ Finset.range (m + 1),
          (-1 : K) ^ r * y j ^ (m + 1 + 1 - r) * elemSymm r y =
          y j * ∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r * y j ^ (m + 1 - r) * elemSymm r y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r < m + 1 := Finset.mem_range.mp hr
        have hsub : m + 1 + 1 - r = (m + 1 - r) + 1 := by omega
        rw [hsub, pow_succ']; ring
      rw [hfactor, ih (by omega), hsplit m]
      simp only [Nat.add_sub_cancel, pow_succ]
      ring


/-! ### Section 3B: Vertical Strip Pieri Theorem & Corollaries -/

private lemma partGe_iff_lt {n : ℕ} {p : Fin n → Fin n} (hp : Antitone p) (r : ℕ) (j : Fin n) :
    r ≤ (p j).val ↔ j.val < partGe p r := by
  constructor
  · intro hrj
    have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun i : Fin n => r ≤ (p i).val) := by
      intro i hi
      simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hrj.trans (hp hi)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    unfold partGe; omega
  · intro hlt
    by_contra hnot
    have hsub : Finset.univ.filter (fun i : Fin n => r ≤ (p i).val) ⊆ Finset.Iio j := by
      intro i hi
      simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hij
      exact hnot (hi.trans (hp (not_lt.mp hij)))
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    unfold partGe at hlt; omega

private lemma partGe_eq_partGe_add_partMult {n : ℕ} (p : Fin n → Fin n) (v : ℕ) :
    partGe p v = partGe p (v + 1) + partMult p v := by
  unfold partGe partMult
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega

private lemma partGe_zero {n : ℕ} (p : Fin n → Fin n) : partGe p 0 = n := by
  simp [partGe]

private lemma partGe_self_eq_zero {n : ℕ} (p : Fin n → Fin n) : partGe p n = 0 := by
  unfold partGe
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; exact not_le.mpr (p i).isLt

private lemma partGe_antitone {n : ℕ} (p : Fin n → Fin n) : Antitone (partGe p) := by
  intro a b hab
  unfold partGe
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

private lemma partGe_le_partGe_of_vertStrip {n : ℕ} {nu mu : Fin n → Fin n}
    (hvs : isVertStrip nu mu) (v : ℕ) :
    partGe nu v ≤ partGe mu v ∧ partGe mu (v + 1) ≤ partGe nu v := by
  constructor
  · unfold partGe
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hvs i with h | h <;> omega
  · unfold partGe
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hvs i with h | h <;> omega

private lemma vertStrip_prom_eq {n : ℕ} {nu mu : Fin n → Fin n}
    (hvs : isVertStrip nu mu) (v : ℕ) :
    (Finset.univ.filter fun i : Fin n => (nu i).val = v ∧ (mu i).val = v + 1).card =
      partGe mu (v + 1) - partGe nu (v + 1) := by
  have hunion : (Finset.univ.filter fun i : Fin n => v + 1 ≤ (mu i).val) =
      (Finset.univ.filter fun i : Fin n => v + 1 ≤ (nu i).val) ∪
      (Finset.univ.filter fun i : Fin n => (nu i).val = v ∧ (mu i).val = v + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases hvs i with h | h <;> omega
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => v + 1 ≤ (nu i).val)
      (Finset.univ.filter fun i : Fin n => (nu i).val = v ∧ (mu i).val = v + 1) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  change partGe mu (v + 1) = partGe nu (v + 1) + _ at hcard
  omega

private lemma vertStrip_stay_prom {n : ℕ} {nu mu : Fin n → Fin n}
    (hvs : isVertStrip nu mu) (v : ℕ) :
    let stay := (Finset.univ.filter fun i : Fin n => (nu i).val = v ∧ (mu i).val = v).card
    let prom := partGe mu (v + 1) - partGe nu (v + 1)
    partMult nu v = stay + prom ∧
      (v = 0 → partMult mu 0 = stay) ∧
      (1 ≤ v → partMult mu v = stay + (partGe mu v - partGe nu v)) := by
  intro stay prom
  have hprom : prom = (Finset.univ.filter fun i : Fin n => (nu i).val = v ∧ (mu i).val = v + 1).card :=
    (vertStrip_prom_eq hvs v).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hprom]
    unfold partMult
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hvs i with h | h <;> omega
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  · intro hv0; subst hv0
    unfold partMult
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hvs i with h | h <;> omega
  · intro hv1
    have hprev : partGe mu v - partGe nu v =
        (Finset.univ.filter fun i : Fin n => (nu i).val = v - 1 ∧ (mu i).val = v).card := by
      have h := vertStrip_prom_eq hvs (v - 1)
      rw [show v - 1 + 1 = v by omega] at h
      exact h.symm
    rw [hprev]
    unfold partMult
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hvs i with h | h <;> omega
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega

private lemma hlNorm_eq_prod_range {K : Type*} [CommRing K] {n : ℕ}
    (p : Fin n → Fin n) (u : K) :
    hlNorm p u = ∏ v ∈ Finset.range n, qFactK (partMult p v) u := by
  unfold hlNorm partMult
  refine Finset.prod_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_range.mpr a.isLt
  · intro a1 _ a2 _ h; exact Fin.ext h
  · intro v hv; exact ⟨⟨v, Finset.mem_range.mp hv⟩, Finset.mem_univ _, rfl⟩
  · intro a _
    congr 2; ext i; simp [Fin.ext_iff]

private lemma psiPrime_eq_ratio {K : Type*} [Field K] {n : ℕ}
    {nu mu : Fin n → Fin n} (hvs : isVertStrip nu mu) (u : K)
    (hfact : ∀ r ≤ n, qFactK r u ≠ 0) :
    (∏ v ∈ Finset.range n, qBinomK (partMult nu v) (partGe mu (v + 1) - partGe nu (v + 1)) u) *
      hlNorm mu u / hlNorm nu u = psiPrime mu nu u := by
  have hnorm_nu : hlNorm nu u ≠ 0 := by
    rw [hlNorm_eq_prod_range, Finset.prod_ne_zero_iff]
    intro v _; exact hfact _ (by unfold partMult; exact (Finset.card_filter_le _ _).trans (by simp))
  rw [div_eq_iff hnorm_nu, hlNorm_eq_prod_range nu, hlNorm_eq_prod_range mu]
  let stay : ℕ → ℕ := fun v => (Finset.univ.filter fun i : Fin n => (nu i).val = v ∧ (mu i).val = v).card
  let prom : ℕ → ℕ := fun v => partGe mu (v + 1) - partGe nu (v + 1)
  have hle_stay : ∀ v, stay v ≤ n := fun v => (Finset.card_filter_le _ _).trans (by simp)
  have hle_prom : ∀ v, prom v ≤ n := fun v => by
    have : partGe mu (v + 1) ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    dsimp only [prom]; omega
  have hF_ne : (∏ v ∈ Finset.range n, qFactK (stay v) u) *
      (∏ v ∈ Finset.range n, qFactK (prom v) u) ≠ 0 := by
    apply mul_ne_zero
    · rw [Finset.prod_ne_zero_iff]; intro v _; exact hfact _ (hle_stay v)
    · rw [Finset.prod_ne_zero_iff]; intro v _; exact hfact _ (hle_prom v)
  apply mul_right_cancel₀ hF_ne
  -- LHS * F = (prod qFactK (partMult nu v)) * (prod qFactK (partMult mu v))
  have hLHS :
      (∏ v ∈ Finset.range n, qBinomK (partMult nu v) (prom v) u) *
        (∏ v ∈ Finset.range n, qFactK (partMult mu v) u) *
        ((∏ v ∈ Finset.range n, qFactK (stay v) u) * (∏ v ∈ Finset.range n, qFactK (prom v) u)) =
      (∏ v ∈ Finset.range n, qFactK (partMult nu v) u) *
        (∏ v ∈ Finset.range n, qFactK (partMult mu v) u) := by
    have hcomb : (∏ v ∈ Finset.range n, qBinomK (partMult nu v) (prom v) u) *
        (∏ v ∈ Finset.range n, qFactK (prom v) u) *
        (∏ v ∈ Finset.range n, qFactK (stay v) u) =
        ∏ v ∈ Finset.range n, qFactK (partMult nu v) u := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hsp := (vertStrip_stay_prom hvs v).1
      have hle : prom v ≤ partMult nu v := by dsimp only [prom] at *; omega
      have hsub : partMult nu v - prom v = stay v := by dsimp only [prom, stay] at *; omega
      rw [← hsub]
      exact qBinomK_mul_qFactK hle u
    linear_combination (∏ v ∈ Finset.range n, qFactK (partMult mu v) u) * hcomb
  -- RHS * F = (prod qFactK (partMult nu v)) * (prod qFactK (partMult mu v))
  have hRHS :
      psiPrime mu nu u * (∏ v ∈ Finset.range n, qFactK (partMult nu v) u) *
        ((∏ v ∈ Finset.range n, qFactK (stay v) u) * (∏ v ∈ Finset.range n, qFactK (prom v) u)) =
      (∏ v ∈ Finset.range n, qFactK (partMult nu v) u) *
        (∏ v ∈ Finset.range n, qFactK (partMult mu v) u) := by
    cases n with
    | zero => simp [psiPrime, qFactK]
    | succ m =>
      have hprom_m : prom m = 0 := by
        show partGe mu (m + 1) - partGe nu (m + 1) = 0
        have : partGe mu (m + 1) = 0 := by
          unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; exact not_le.mpr (mu i).isLt
        omega
      have hpsi_eq : psiPrime mu nu u =
          ∏ r ∈ Finset.Icc 1 m, qBinomK (partMult mu r) (prom (r - 1)) u := by
        unfold psiPrime
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hIcc, Finset.prod_insert hnot]
        have htop : qBinomK (partMult mu (m + 1)) (partGe mu (m + 1) - partGe nu (m + 1)) u = 1 := by
          have : partGe mu (m + 1) - partGe nu (m + 1) = 0 := hprom_m
          rw [this, qBinomK_zero_right]
        rw [htop, one_mul]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        simp only [prom, show r - 1 + 1 = r by omega]
      have hprod_prom : ∏ v ∈ Finset.range (m + 1), qFactK (prom v) u =
          ∏ r ∈ Finset.Icc 1 m, qFactK (prom (r - 1)) u := by
        rw [Finset.prod_range_succ, hprom_m, show qFactK 0 u = 1 by simp [qFactK], mul_one]
        refine Finset.prod_bij (fun v _ => v + 1) ?_ ?_ ?_ ?_
        · intro v hv; rw [Finset.mem_range] at hv; rw [Finset.mem_Icc]; omega
        · intro v1 _ v2 _ h; omega
        · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro v _; simp
      have hprod_stay : ∏ v ∈ Finset.range (m + 1), qFactK (stay v) u =
          qFactK (partMult mu 0) u * ∏ r ∈ Finset.Icc 1 m, qFactK (stay r) u := by
        rw [Finset.prod_range_succ', (vertStrip_stay_prom hvs 0).2.1 rfl, mul_comm]
        congr 1
        refine Finset.prod_bij (fun v _ => v + 1) ?_ ?_ ?_ ?_
        · intro v hv; rw [Finset.mem_range] at hv; rw [Finset.mem_Icc]; omega
        · intro v1 _ v2 _ h; omega
        · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro v _; rfl
      have hprod_mu : ∏ v ∈ Finset.range (m + 1), qFactK (partMult mu v) u =
          qFactK (partMult mu 0) u * ∏ r ∈ Finset.Icc 1 m, qFactK (partMult mu r) u := by
        rw [Finset.prod_range_succ', mul_comm]
        congr 1
        refine Finset.prod_bij (fun v _ => v + 1) ?_ ?_ ?_ ?_
        · intro v hv; rw [Finset.mem_range] at hv; rw [Finset.mem_Icc]; omega
        · intro v1 _ v2 _ h; omega
        · intro r hr; rw [Finset.mem_Icc] at hr; exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro v _; rfl
      have hcomb : (∏ r ∈ Finset.Icc 1 m, qBinomK (partMult mu r) (prom (r - 1)) u) *
          (∏ r ∈ Finset.Icc 1 m, qFactK (prom (r - 1)) u) *
          (∏ r ∈ Finset.Icc 1 m, qFactK (stay r) u) =
          ∏ r ∈ Finset.Icc 1 m, qFactK (partMult mu r) u := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hsp := (vertStrip_stay_prom hvs r).2.2 hr1
        have hpr : prom (r - 1) = partGe mu r - partGe nu r := by
          simp only [prom, show r - 1 + 1 = r by omega]
        rw [hpr]
        have hle : partGe mu r - partGe nu r ≤ partMult mu r := by omega
        have hsub : partMult mu r - (partGe mu r - partGe nu r) = stay r := by dsimp only [stay] at *; omega
        rw [← hsub]
        exact qBinomK_mul_qFactK hle u
      rw [hpsi_eq, hprod_prom, hprod_stay, hprod_mu]
      linear_combination (∏ v ∈ Finset.range (m + 1), qFactK (partMult nu v) u) *
        qFactK (partMult mu 0) u * hcomb
  rw [hLHS, hRHS]

-- Block inversion decomposition and sum over subsets I yielding a given mu
private lemma sum_u_pow_invCount_fiber {K : Type*} [CommRing K] {d a m : ℕ}
    (_ham : a + m ≤ d) {nu : Fin (d + 1) → Fin (d + 1)} (hnu : nu ∈ partsM d a)
    {mu : Fin (d + 1) → Fin (d + 1)} (hmu : mu ∈ (partsM d (a + m)).filter (isVertStrip nu))
    (u : K) :
    let prom : ℕ → ℕ := fun v => partGe mu (v + 1) - partGe nu (v + 1)
    let fibers : Finset (Finset (Fin (d + 1))) :=
      ((Finset.univ : Finset (Fin (d + 1))).powersetCard m).filter fun I =>
        ∀ v : Fin (d + 1), (I.filter fun i => (nu i).val = v.val).card = prom v.val
    ∑ I ∈ fibers, u ^ invCount (fun i => (nu i).val + if i ∈ I then 1 else 0) =
      ∏ v ∈ Finset.range (d + 1), qBinomK (partMult nu v) (prom v) u := by
  intro prom fibers
  have hnu_ant : Antitone nu := (Finset.mem_filter.mp hnu).2.1
  have hnu_sum : (∑ i, (nu i).val) = a := (Finset.mem_filter.mp hnu).2.2
  have hmu_mem := (Finset.mem_filter.mp hmu)
  have hmu_sum : (∑ i, (mu i).val) = a + m := (Finset.mem_filter.mp hmu_mem.1).2.2
  have hvs : isVertStrip nu mu := hmu_mem.2
  -- Sum of prom v over v ∈ range (d+1) equals m!
  have hsum_prom : ∑ v ∈ Finset.range (d + 1), prom v = m := by
    have hdiff : ∑ i : Fin (d + 1), ((mu i).val - (nu i).val) = m := by
      have hle : ∀ i : Fin (d + 1), (nu i).val ≤ (mu i).val := fun i => by
        rcases hvs i with h | h <;> omega
      have := Finset.sum_tsub_distrib (s := Finset.univ) (f := fun i => (mu i).val)
        (g := fun i => (nu i).val) (fun i _ => hle i)
      omega
    have hcard_eq : (Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = (nu i).val + 1).card = m := by
      rw [← hdiff]
      have : ∑ i : Fin (d + 1), ((mu i).val - (nu i).val) =
          ∑ i : Fin (d + 1), if (mu i).val = (nu i).val + 1 then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hvs i with h | h <;> simp [h]
      rw [this, Finset.sum_boole, Nat.cast_id]
    rw [← hcard_eq]
    have hbi : (Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = (nu i).val + 1) =
        (Finset.range (d + 1)).biUnion fun v =>
          Finset.univ.filter fun i : Fin (d + 1) => (nu i).val = v ∧ (mu i).val = v + 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      exact ⟨fun h => ⟨(nu i).val, (nu i).isLt, rfl, h⟩, fun ⟨v, _, hv, hm⟩ => hv ▸ hm⟩
    rw [hbi, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun v _ => (vertStrip_prom_eq hvs v).symm
    · intro v1 _ v2 _ hne
      simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.1.symm.trans h2.2.1)
  -- Block decomposition: B v = {i | (nu i).val = v}
  let B : Fin (d + 1) → Finset (Fin (d + 1)) := fun v => Finset.univ.filter fun i => (nu i).val = v.val
  let invSet : Finset (Fin (d + 1)) → Finset (Fin (d + 1)) → ℕ := fun A S =>
    ((A ×ˢ A).filter fun p => p.1 < p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S).card
  have hblock : ∀ v : Fin (d + 1),
      qBinomK (partMult nu v.val) (prom v.val) u =
        ∑ S ∈ (B v).powersetCard (prom v.val), u ^ invSet (B v) S := by
    intro v
    rw [← sum_pow_invFin (partMult nu v.val) (prom v.val) u]
    let eB : Fin (partMult nu v.val) ≃o B v := Finset.orderIsoOfFin (B v) rfl
    have hinj : Function.Injective (fun j : Fin (partMult nu v.val) => (eB j).val) :=
      fun _ _ h => eB.injective (Subtype.ext h)
    refine Finset.sum_bij (fun S _ => S.image (fun j => (eB j).val)) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun i hi => ?_, by rw [Finset.card_image_of_injective S hinj, hS.2]⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact (eB j).property
    · intro S1 _ S2 _ heq
      ext j
      have h := Finset.ext_iff.mp heq (eB j).val
      simp only [Finset.mem_image] at h
      constructor
      · intro hj; obtain ⟨j', hj', he⟩ := h.mp ⟨j, hj, rfl⟩; exact (hinj he) ▸ hj'
      · intro hj; obtain ⟨j', hj', he⟩ := h.mpr ⟨j, hj, rfl⟩; exact (hinj he) ▸ hj'
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      let S := Finset.univ.filter fun j : Fin (partMult nu v.val) => (eB j).val ∈ T
      have himg : S.image (fun j => (eB j).val) = T := by
        ext i; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hi; exact ⟨eB.symm ⟨i, hT.1 hi⟩, by simpa using hi, by simp⟩
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, himg⟩
      rw [← Finset.card_image_of_injective S hinj, himg, hT.2]
    · intro S _
      congr 1; unfold invFin; dsimp only [invSet]
      refine Finset.card_bij (fun p _ => ((eB p.1).val, (eB p.2).val)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_image] at hp ⊢
        refine ⟨⟨(eB p.1).property, (eB p.2).property⟩, eB.lt_iff_lt.mpr hp.1, ?_, ⟨p.2, hp.2.2, rfl⟩⟩
        rintro ⟨j, hj, he⟩; exact hp.2.1 (hinj he ▸ hj)
      · intro p1 _ p2 _ heq
        exact Prod.ext (hinj (Prod.mk.inj heq).1) (hinj (Prod.mk.inj heq).2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq
        refine ⟨(eB.symm ⟨q.1, hq.1.1⟩, eB.symm ⟨q.2, hq.1.2⟩), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨eB.lt_iff_lt.mp (by simpa using hq.2.1), fun h1 => hq.2.2.1 ⟨_, h1, by simp⟩, ?_⟩
        obtain ⟨j, hj, he⟩ := hq.2.2.2
        have hj_eq : eB.symm ⟨q.2, hq.1.2⟩ = j := eB.injective (Subtype.ext (by simp [he]))
        exact hj_eq ▸ hj
  rw [← Fin.prod_univ_eq_prod_range]
  rw [Finset.prod_congr rfl fun v _ => hblock v]
  rw [Finset.prod_sum]
  refine Finset.sum_bij (fun I _ => fun v _ => I.filter fun i => (nu i).val = v.val) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [fibers, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI
    rw [Finset.mem_pi]
    intro v _
    rw [Finset.mem_powersetCard]
    refine ⟨fun i hi => ?_, hI.2 v⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro I1 _ I2 _ heq
    ext i
    have h := Finset.ext_iff.mp (congrFun (congrFun heq (nu i)) (Finset.mem_univ _)) i
    simpa [Finset.mem_filter] using h
  · intro g hg
    rw [Finset.mem_pi] at hg
    let I : Finset (Fin (d + 1)) := Finset.univ.biUnion fun v => g v (Finset.mem_univ v)
    have hfilt : ∀ v : Fin (d + 1), (I.filter fun i => (nu i).val = v.val) = g v (Finset.mem_univ v) := by
      intro v; ext i
      simp only [I, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨w, hiw⟩, hnv⟩
        have hmemB := (Finset.mem_powersetCard.mp (hg w (Finset.mem_univ w))).1 hiw
        have hnw : (nu i).val = w.val := (Finset.mem_filter.mp hmemB).2
        have hwv : w = v := Fin.ext (hnw.symm.trans hnv)
        exact hwv ▸ hiw
      · intro hiv
        have hmemB := (Finset.mem_powersetCard.mp (hg v (Finset.mem_univ v))).1 hiv
        exact ⟨⟨v, hiv⟩, (Finset.mem_filter.mp hmemB).2⟩
    have hcardI : I.card = m := by
      rw [Finset.card_biUnion]
      · calc ∑ v : Fin (d + 1), (g v (Finset.mem_univ v)).card
            = ∑ v : Fin (d + 1), prom v.val :=
              Finset.sum_congr rfl fun v _ => (Finset.mem_powersetCard.mp (hg v (Finset.mem_univ v))).2
          _ = ∑ v ∈ Finset.range (d + 1), prom v := Fin.sum_univ_eq_sum_range prom (d + 1)
          _ = m := hsum_prom
      · intro v1 _ v2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
        intro i h1 h2
        have hm1 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hg v1 (Finset.mem_univ v1))).1 h1)).2
        have hm2 := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (hg v2 (Finset.mem_univ v2))).1 h2)).2
        exact hne (Fin.ext (hm1.symm.trans hm2))
    refine ⟨I, ?_, ?_⟩
    · simp only [fibers, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨hcardI, fun v => ?_⟩
      rw [hfilt v]
      exact (Finset.mem_powersetCard.mp (hg v (Finset.mem_univ v))).2
    · funext v hv; exact hfilt v
  · intro I _
    rw [Finset.prod_attach (s := Finset.univ) (f := fun v : Fin (d + 1) =>
      u ^ invSet (B v) (I.filter fun i => (nu i).val = v.val))]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    unfold invCount; dsimp only [invSet]
    have hpart_inv : ((Finset.univ : Finset (Fin (d + 1) × Fin (d + 1))).filter
        fun p => p.1 < p.2 ∧ (nu p.1).val + (if p.1 ∈ I then 1 else 0) <
                             (nu p.2).val + (if p.2 ∈ I then 1 else 0)) =
        (Finset.univ : Finset (Fin (d + 1))).biUnion fun v =>
          ((B v ×ˢ B v).filter fun p => p.1 < p.2 ∧
            p.1 ∉ I.filter (fun i => (nu i).val = v.val) ∧
            p.2 ∈ I.filter (fun i => (nu i).val = v.val)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product, B]
      constructor
      · rintro ⟨hij, hlt⟩
        have hle_nu : (nu j).val ≤ (nu i).val := hnu_ant hij.le
        have hnu_eq : (nu i).val = (nu j).val := by split_ifs at hlt <;> omega
        have hi_not : i ∉ I := by intro hi; rw [if_pos hi] at hlt; split_ifs at hlt <;> omega
        have hj_in : j ∈ I := by by_contra hj; rw [if_neg hj, if_neg hi_not] at hlt; omega
        exact ⟨nu i, ⟨rfl, hnu_eq.symm⟩, hij, fun h => hi_not h.1, ⟨hj_in, hnu_eq.symm⟩⟩
      · rintro ⟨v, ⟨hv1, hv2⟩, hij, hnot1, ⟨hj_in, _⟩⟩
        have hi_not : i ∉ I := fun hi => hnot1 ⟨hi, hv1⟩
        rw [if_neg hi_not, if_pos hj_in, hv1, hv2]
        exact ⟨hij, by omega⟩
    rw [hpart_inv, Finset.card_biUnion]
    intro v1 _ v2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_product, B, Finset.mem_univ, true_and] at hp1 hp2
    exact hne (Fin.ext (hp1.1.1.symm.trans hp2.1.1))

-- Main Vertical Strip Pieri Rule!
private theorem hlP_mul_elemSymm {K : Type*} [Field K] {d a m : ℕ} (ham : a + m ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (u : K)
    (hfact : ∀ r ≤ d + 1, qFactK r u ≠ 0)
    {nu : Fin (d + 1) → Fin (d + 1)} (hnu : nu ∈ partsM d a) :
    hlP y nu u * elemSymm m y =
      ∑ mu ∈ (partsM d (a + m)).filter (isVertStrip nu), psiPrime mu nu u * hlP y mu u := by
  have hnu_ant : Antitone nu := (Finset.mem_filter.mp hnu).2.1
  have hnu_sum : (∑ i, (nu i).val) = a := (Finset.mem_filter.mp hnu).2.2
  have hnorm_nu_ne : hlNorm nu u ≠ 0 := by
    rw [hlNorm_eq_prod_range, Finset.prod_ne_zero_iff]
    intro v _; exact hfact _ (by unfold partMult; exact (Finset.card_filter_le _ _).trans (by simp))
  -- Step 1: hlSum y nu u * elemSymm m y = sum_{|I| = m} hlSum y (nu + 1_I) u
  have hmul_sum : hlSum y (fun i => (nu i).val) u * elemSymm m y =
      ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
        hlSum y (fun i => (nu i).val + if i ∈ I then 1 else 0) u := by
    unfold hlSum
    rw [Finset.sum_mul]
    have hperm_elem : ∀ sigma : Equiv.Perm (Fin (d + 1)),
        elemSymm m y = ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m, ∏ i ∈ I, y (sigma i) := by
      intro sigma
      unfold elemSymm
      symm
      refine Finset.sum_bij (fun I _ => I.image sigma) ?_ ?_ ?_ ?_
      · intro I hI
        rw [Finset.mem_powersetCard] at hI ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ sigma.injective, hI.2]⟩
      · intro I1 _ I2 _ heq
        ext i
        have := Finset.ext_iff.mp heq (sigma i)
        simpa [Finset.mem_image] using this
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        refine ⟨S.image sigma.symm, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_image_of_injective _ sigma.symm.injective, hS.2]⟩, ?_⟩
        ext x; simp [Finset.mem_image]
      · intro I _; rw [Finset.prod_image (fun _ _ _ _ h => sigma.injective h)]
    have hstep1 : ∑ sigma : Equiv.Perm (Fin (d + 1)),
          ((∏ i, y (sigma i) ^ (nu i).val) *
            ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
              (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) * elemSymm m y =
        ∑ sigma : Equiv.Perm (Fin (d + 1)),
          ∑ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
            ((∏ i, y (sigma i) ^ ((nu i).val + if i ∈ I then 1 else 0)) *
              ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
                (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) := by
      refine Finset.sum_congr rfl fun sigma _ => ?_
      rw [hperm_elem sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hmon : (∏ i : Fin (d + 1), y (sigma i) ^ (nu i).val) * (∏ i ∈ I, y (sigma i)) =
          ∏ i : Fin (d + 1), y (sigma i) ^ ((nu i).val + if i ∈ I then 1 else 0) := by
        have hI : (∏ i ∈ I, y (sigma i)) =
            ∏ i : Fin (d + 1), y (sigma i) ^ (if i ∈ I then 1 else 0) := by
          rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => by simp [hi])]
          refine Finset.prod_congr rfl fun i hi => by simp [hi]
        rw [hI, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [pow_add]
      linear_combination (∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
          (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) * hmon
    rw [hstep1, Finset.sum_comm]
  -- Step 2: define explicit sorted partition sortVert I for each I ∈ powersetCard m
  let sortVert : Finset (Fin (d + 1)) → (Fin (d + 1) → Fin (d + 1)) := fun I j =>
    let v := (nu j).val
    let kv := (I.filter fun i => (nu i).val = v).card
    if hlt : j.val < partGe nu (v + 1) + kv then
      ⟨min (v + 1) d, by omega⟩
    else nu j
  have hsort_props : ∀ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
      sortVert I ∈ (partsM d (a + m)).filter (isVertStrip nu) ∧
      (∀ v ∈ Finset.range (d + 1),
        (I.filter fun i => (nu i).val = v).card = partGe (sortVert I) (v + 1) - partGe nu (v + 1)) ∧
      (∀ r : ℕ, (Finset.univ.filter fun i => (nu i).val + (if i ∈ I then 1 else 0) = r).card =
                (Finset.univ.filter fun i => (sortVert I i).val = r).card) := by
    intro I hI
    have hIcard : I.card = m := (Finset.mem_powersetCard.mp hI).2
    have hnod : ∀ j : Fin (d + 1), j.val < partGe nu ((nu j).val + 1) +
        (I.filter fun i => (nu i).val = (nu j).val).card → (nu j).val + 1 ≤ d := by
      intro j hj
      by_contra hgt
      have hvd : (nu j).val = d := by have := (nu j).isLt; omega
      have ha_ge : d ≤ a := by
        rw [← hnu_sum]
        exact (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq' hvd
      have hm0 : m = 0 := by omega
      have hI0 : I = ∅ := Finset.card_eq_zero.mp (hIcard.trans hm0)
      have hge0 : partGe nu (d + 1) = 0 := by
        unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact not_le.mpr (nu i).isLt
      rw [hvd, hI0, hge0] at hj; simp at hj
    have hval_eq : ∀ j : Fin (d + 1), (sortVert I j).val =
        (nu j).val + if j.val < partGe nu ((nu j).val + 1) +
          (I.filter fun i => (nu i).val = (nu j).val).card then 1 else 0 := by
      intro j
      dsimp only [sortVert]
      split_ifs with hj
      · have hle := hnod j hj; simp [Nat.min_eq_left hle]
      · simp
    have hvsI : isVertStrip nu (sortVert I) := by
      intro j; rw [hval_eq j]; split_ifs <;> [right; left] <;> omega
    have hantI : Antitone (sortVert I) := by
      intro i j hij
      change (sortVert I j).val ≤ (sortVert I i).val
      rw [hval_eq i, hval_eq j]
      have hnuij : (nu j).val ≤ (nu i).val := hnu_ant hij
      by_cases heq : (nu i).val = (nu j).val
      · rw [heq]
        split_ifs with h1 h2
        · omega
        · have : i.val ≤ j.val := hij; omega
        · omega
        · omega
      · split_ifs <;> omega
    -- On each block B_v = {j | (nu j).val = v}, the promoted set has cardinality k_v
    have hblock_card : ∀ v : ℕ,
        (Finset.univ.filter fun j : Fin (d + 1) =>
          (nu j).val = v ∧ (sortVert I j).val = v + 1).card =
        (I.filter fun i => (nu i).val = v).card := by
      intro v
      let kv := (I.filter fun i => (nu i).val = v).card
      have hkv_le : kv ≤ partMult nu v := Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.2
      have hset : (Finset.univ.filter fun j : Fin (d + 1) =>
          (nu j).val = v ∧ (sortVert I j).val = v + 1) =
          Finset.univ.filter fun j : Fin (d + 1) =>
            partGe nu (v + 1) ≤ j.val ∧ j.val < partGe nu (v + 1) + kv := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlo : partGe nu (v + 1) ≤ j.val ↔ (nu j).val ≤ v := by
          have := partGe_iff_lt hnu_ant (v + 1) j; omega
        have hhi : j.val < partGe nu v ↔ v ≤ (nu j).val := (partGe_iff_lt hnu_ant v j).symm
        have hsum_ge := partGe_eq_partGe_add_partMult nu v
        constructor
        · rintro ⟨hv, hsv⟩
          rw [hval_eq j, hv] at hsv
          have hlt : j.val < partGe nu (v + 1) + kv := by
            by_contra hnot; rw [if_neg hnot] at hsv; omega
          exact ⟨hlo.mpr (by omega), hlt⟩
        · rintro ⟨h1, h2⟩
          have hv : (nu j).val = v := by
            have ha := hlo.mp h1
            have hb := hhi.mp (by omega)
            omega
          refine ⟨hv, ?_⟩
          rw [hval_eq j, hv, if_pos h2]
      rw [hset]
      have hsum_ge := partGe_eq_partGe_add_partMult nu v
      have hge_le : partGe nu v ≤ d + 1 := (Finset.card_filter_le _ _).trans (by simp)
      refine Finset.card_bij (t := Finset.Ico (partGe nu (v + 1)) (partGe nu (v + 1) + kv))
        (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr hj
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
      · rw [Nat.card_Ico]; omega
    have hsumI : (∑ j : Fin (d + 1), (sortVert I j).val) = a + m := by
      have hdiff : ∑ j : Fin (d + 1), ((sortVert I j).val - (nu j).val) = m := by
        have h1 : ∑ j : Fin (d + 1), ((sortVert I j).val - (nu j).val) =
            (Finset.univ.filter fun j : Fin (d + 1) => (sortVert I j).val = (nu j).val + 1).card := by
          have : ∑ j : Fin (d + 1), ((sortVert I j).val - (nu j).val) =
              ∑ j : Fin (d + 1), if (sortVert I j).val = (nu j).val + 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases hvsI j with h | h <;> simp [h]
          rw [this, Finset.sum_boole, Nat.cast_id]
        rw [h1]
        have hbi : (Finset.univ.filter fun j : Fin (d + 1) => (sortVert I j).val = (nu j).val + 1) =
            (Finset.range (d + 1)).biUnion fun v =>
              Finset.univ.filter fun j : Fin (d + 1) => (nu j).val = v ∧ (sortVert I j).val = v + 1 := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
          exact ⟨fun h => ⟨(nu j).val, (nu j).isLt, rfl, h⟩, fun ⟨v, _, hv, hs⟩ => hv ▸ hs⟩
        rw [hbi, Finset.card_biUnion]
        · calc ∑ v ∈ Finset.range (d + 1),
                  (Finset.univ.filter fun j : Fin (d + 1) => (nu j).val = v ∧ (sortVert I j).val = v + 1).card
              = ∑ v ∈ Finset.range (d + 1), (I.filter fun i => (nu i).val = v).card :=
                Finset.sum_congr rfl fun v _ => hblock_card v
            _ = I.card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
                  exact ⟨fun ⟨_, _, hi, _⟩ => hi, fun hi => ⟨(nu i).val, (nu i).isLt, hi, rfl⟩⟩
                · intro v1 _ v2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
                  intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
            _ = m := hIcard
        · intro v1 _ v2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
          intro j h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.1.symm.trans h2.2.1)
      have hle : ∀ j, (nu j).val ≤ (sortVert I j).val := fun j => by rcases hvsI j with h | h <;> omega
      have hle_sum : ∑ j : Fin (d + 1), (nu j).val ≤ ∑ j : Fin (d + 1), (sortVert I j).val :=
        Finset.sum_le_sum fun j _ => hle j
      have := Finset.sum_tsub_distrib (s := Finset.univ) (f := fun j => (sortVert I j).val)
        (g := fun j => (nu j).val) (fun j _ => hle j)
      omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hantI, hsumI⟩, hvsI⟩,
      fun v _ => by rw [← vertStrip_prom_eq hvsI v, hblock_card v], fun r => ?_⟩
    -- Fiber count equality for every r
    have hsplit_alpha : (Finset.univ.filter fun i : Fin (d + 1) => (nu i).val + (if i ∈ I then 1 else 0) = r).card =
        (Finset.univ.filter fun i : Fin (d + 1) => (nu i).val = r ∧ i ∉ I).card +
        (if 1 ≤ r then (I.filter fun i => (nu i).val = r - 1).card else 0) := by
      split_ifs with hr1
      · rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hi : i ∈ I
          · simp only [hi, ↓reduceIte, not_true_eq_false, and_false, false_or, true_and]; omega
          · simp [hi]
        · rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.1
      · rw [add_zero]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ I
        · simp only [hi, ↓reduceIte, not_true_eq_false, and_false, iff_false]; omega
        · simp [hi]
    have hsplit_sort : (Finset.univ.filter fun i : Fin (d + 1) => (sortVert I i).val = r).card =
        (Finset.univ.filter fun i : Fin (d + 1) => (nu i).val = r ∧ (sortVert I i).val = r).card +
        (if 1 ≤ r then (Finset.univ.filter fun i : Fin (d + 1) => (nu i).val = r - 1 ∧ (sortVert I i).val = r).card else 0) := by
      split_ifs with hr1
      · rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          rcases hvsI i with h | h <;> omega
        · rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
      · rw [add_zero]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hvsI i with h | h <;> omega
    have hstay_eq : (Finset.univ.filter fun i : Fin (d + 1) => (nu i).val = r ∧ i ∉ I).card =
        (Finset.univ.filter fun i : Fin (d + 1) => (nu i).val = r ∧ (sortVert I i).val = r).card := by
      have ha1 : partMult nu r = (Finset.univ.filter fun i : Fin (d + 1) => (nu i).val = r ∧ i ∉ I).card +
          (I.filter fun i => (nu i).val = r).card := by
        unfold partMult; rw [← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hi : i ∈ I <;> simp [hi]
        · rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.1
      have ha2 := (vertStrip_stay_prom hvsI r).1
      rw [← vertStrip_prom_eq hvsI r, hblock_card r] at ha2
      omega
    rw [hsplit_alpha, hsplit_sort, hstay_eq]
    split_ifs with hr1
    · have := hblock_card (r - 1)
      rw [show r - 1 + 1 = r by omega] at this
      omega
    · rfl
  -- Step 3: group sum over powersetCard m by mu = sortVert I, apply hlSum_sort_step1 & sum_u_pow_invCount_fiber!
  have hfiber_iff : ∀ mu ∈ (partsM d (a + m)).filter (isVertStrip nu),
      ∀ I ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m,
        sortVert I = mu ↔
          ∀ v : Fin (d + 1),
            (I.filter fun i => (nu i).val = v.val).card = partGe mu (v.val + 1) - partGe nu (v.val + 1) := by
    intro mu hmu I hI
    have hp := hsort_props I hI
    constructor
    · rintro rfl; exact fun v => hp.2.1 v.val (Finset.mem_range.mpr v.isLt)
    · intro hcards
      have hmu_ant : Antitone mu := (Finset.mem_filter.mp (Finset.mem_filter.mp hmu).1).2.1
      have hsort_ant : Antitone (sortVert I) := (Finset.mem_filter.mp (Finset.mem_filter.mp hp.1).1).2.1
      funext j
      apply Fin.ext
      -- Two antitone functions with identical partGe for all r are equal!
      have hge_eq : ∀ r : ℕ, partGe (sortVert I) r = partGe mu r := by
        intro r
        cases r with
        | zero => simp [partGe_zero]
        | succ v =>
          by_cases hvd : v < d + 1
          · have h1 := hp.2.1 v (Finset.mem_range.mpr hvd)
            have h2 := hcards ⟨v, hvd⟩
            dsimp only at h2
            have hle1 := (partGe_le_partGe_of_vertStrip (Finset.mem_filter.mp hp.1).2 (v + 1)).1
            have hle2 := (partGe_le_partGe_of_vertStrip (Finset.mem_filter.mp hmu).2 (v + 1)).1
            omega
          · have hz1 : partGe (sortVert I) (v + 1) = 0 := by
              unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _; have := (sortVert I i).isLt; omega
            have hz2 : partGe mu (v + 1) = 0 := by
              unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro i _; have := (mu i).isLt; omega
            rw [hz1, hz2]
      apply le_antisymm
      · exact (partGe_iff_lt hmu_ant (sortVert I j).val j).mpr
          (by rw [← hge_eq]; exact (partGe_iff_lt hsort_ant (sortVert I j).val j).mp le_rfl)
      · exact (partGe_iff_lt hsort_ant (mu j).val j).mpr
          (by rw [hge_eq]; exact (partGe_iff_lt hmu_ant (mu j).val j).mp le_rfl)
  -- Assemble!
  unfold hlP
  rw [div_mul_eq_mul_div, hmul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := sortVert) (fun I hI => (hsort_props I hI).1)]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun mu hmu => ?_
  have hvs_mu : isVertStrip nu mu := (Finset.mem_filter.mp hmu).2
  have hmu_ant : Antitone mu := (Finset.mem_filter.mp (Finset.mem_filter.mp hmu).1).2.1
  have hnorm_mu_ne : hlNorm mu u ≠ 0 := by
    rw [hlNorm_eq_prod_range, Finset.prod_ne_zero_iff]
    intro v _; exact hfact _ (by unfold partMult; exact (Finset.card_filter_le _ _).trans (by simp))
  have hinner : ∑ I ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard m).filter (fun I => sortVert I = mu),
        hlSum y (fun i => (nu i).val + if i ∈ I then 1 else 0) u =
      (∏ v ∈ Finset.range (d + 1), qBinomK (partMult nu v) (partGe mu (v + 1) - partGe nu (v + 1)) u) *
        hlSum y (fun i => (mu i).val) u := by
    have hterm : ∀ I ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard m).filter (fun I => sortVert I = mu),
        hlSum y (fun i => (nu i).val + if i ∈ I then 1 else 0) u =
        u ^ invCount (fun i => (nu i).val + if i ∈ I then 1 else 0) * hlSum y (fun i => (mu i).val) u := by
      intro I hI
      have hI1 := (Finset.mem_filter.mp hI).1
      have hIeq := (Finset.mem_filter.mp hI).2
      have hp := hsort_props I hI1
      apply hlSum_sort_step1 y hy u (invCount _) _ rfl
      · intro i j hij
        have := hnu_ant hij.le
        split_ifs <;> omega
      · intro i j hij; exact hmu_ant hij
      · intro r; rw [hp.2.2 r, hIeq]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    congr 1
    rw [← sum_u_pow_invCount_fiber ham hnu hmu u]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext I
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hfiber_iff mu hmu I h1).mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨h1, (hfiber_iff mu hmu I h1).mpr h2⟩⟩
  rw [hinner]
  have hratio := psiPrime_eq_ratio hvs_mu u hfact
  rw [← hratio]
  field_simp [hnorm_nu_ne, hnorm_mu_ne]

-- Corollary 3a: hlP y (singleColPart d m) u = elemSymm m y
private lemma hlP_singleCol {K : Type*} [Field K] {d m : ℕ} (hmd : m ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0) (u : K)
    (hfact : ∀ r ≤ d + 1, qFactK r u ≠ 0) :
    hlP y (singleColPart d m) u = elemSymm m y := by
  have hzero_mem : (0 : Fin (d + 1) → Fin (d + 1)) ∈ partsM d 0 := by
    simp [partsM, Antitone]
  have hzero_hlP : hlP y (0 : Fin (d + 1) → Fin (d + 1)) u = 1 := by
    unfold hlP hlSum hlNorm
    have hsum_eq : (∑ sigma : Equiv.Perm (Fin (d + 1)),
        (∏ i, y (sigma i) ^ ((0 : Fin (d + 1) → Fin (d + 1)) i).val) *
          ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
            (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) =
        qFactK (d + 1) u := by
      simpa [qFactK] using OMA.R_arxiv_2610_41155_R1.macdonald_poincare_sum (d + 1) y hy hy0 u
    have hnorm_eq : (∏ a : Fin (d + 1), qFactK (Finset.univ.filter fun i : Fin (d + 1) => (0 : Fin (d + 1)) = a).card u) =
        qFactK (d + 1) u := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
      have h0 : (Finset.univ.filter fun i : Fin (d + 1) => (0 : Fin (d + 1)) = 0).card = d + 1 := by simp
      have hrest : (∏ a ∈ Finset.univ.erase (0 : Fin (d + 1)),
          qFactK (Finset.univ.filter fun i : Fin (d + 1) => (0 : Fin (d + 1)) = a).card u) = 1 := by
        refine Finset.prod_eq_one fun a ha => ?_
        have ha0 : (0 : Fin (d + 1)) ≠ a := (Finset.mem_erase.mp ha).1.symm
        simp [ha0, qFactK]
      rw [h0, hrest, mul_one]
    change (∑ sigma : Equiv.Perm (Fin (d + 1)),
        (∏ i, y (sigma i) ^ ((0 : Fin (d + 1) → Fin (d + 1)) i).val) *
          ∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
            (y (sigma i) - u * y (sigma j)) / (y (sigma i) - y (sigma j))) /
        (∏ a : Fin (d + 1), qFactK (Finset.univ.filter fun i : Fin (d + 1) => (0 : Fin (d + 1)) = a).card u) = 1
    rw [hsum_eq, hnorm_eq, div_self (hfact (d + 1) le_rfl)]
  have hpieri := hlP_mul_elemSymm (a := 0) (m := m) (by omega) y hy u hfact hzero_mem
  rw [hzero_hlP, one_mul] at hpieri
  have hfilt : (partsM d (0 + m)).filter (isVertStrip (0 : Fin (d + 1) → Fin (d + 1))) =
      {singleColPart d m} := by
    ext mu
    simp only [Finset.mem_filter, partsM, Finset.mem_univ, true_and, Finset.mem_singleton, zero_add]
    constructor
    · rintro ⟨⟨hant, hsum⟩, hvs⟩
      have hle1 : ∀ i : Fin (d + 1), (mu i).val ≤ 1 := fun i => by
        rcases hvs i with h | h <;> simp only [Pi.zero_apply, Fin.val_zero] at h <;> omega
      have hge1 : partGe mu 1 = m := by
        rw [← hsum]
        have : ∑ i : Fin (d + 1), (mu i).val = ∑ i : Fin (d + 1), if 1 ≤ (mu i).val then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => by have := hle1 i; split_ifs <;> omega
        rw [this, Finset.sum_boole, Nat.cast_id]; rfl
      funext i
      apply Fin.ext
      dsimp only [singleColPart]
      have hiff := partGe_iff_lt hant 1 i
      rw [hge1] at hiff
      split_ifs with hi
      · have h1 := hiff.mpr hi; have h2 := hle1 i
        have hd1 : 1 ≤ d := by omega
        simp [Nat.min_eq_left hd1]; omega
      · have h1 : ¬ 1 ≤ (mu i).val := fun h => hi (hiff.mp h)
        simp only [Fin.val_zero]; omega
    · rintro rfl
      have hval : ∀ i : Fin (d + 1), (singleColPart d m i).val = if i.val < m then 1 else 0 := by
        intro i; dsimp only [singleColPart]
        split_ifs with hi
        · have hd1 : 1 ≤ d := by omega
          simp [Nat.min_eq_left hd1]
        · rfl
      refine ⟨⟨?_, ?_⟩, fun i => by rw [hval i]; split_ifs <;> simp⟩
      · intro i j hij; change (singleColPart d m j).val ≤ (singleColPart d m i).val
        rw [hval i, hval j]; split_ifs <;> omega
      · simp_rw [hval]
        rw [Finset.sum_boole, Nat.cast_id]
        refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (Finset.card_range m)
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro k hk; exact ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
  rw [hpieri, hfilt, Finset.sum_singleton]
  have hpsi : psiPrime (singleColPart d m) 0 u = 1 := by
    unfold psiPrime
    refine Finset.prod_eq_one fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hval : ∀ i : Fin (d + 1), (singleColPart d m i).val = if i.val < m then 1 else 0 := by
      intro i; dsimp only [singleColPart]
      split_ifs with hi
      · have hd1 : 1 ≤ d := by omega
        simp [Nat.min_eq_left hd1]
      · rfl
    have hnu0 : partGe (0 : Fin (d + 1) → Fin (d + 1)) r = 0 := by
      unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp; omega
    rw [hnu0, Nat.sub_zero]
    by_cases hr_eq : r = 1
    · subst hr_eq
      have hge1 : partGe (singleColPart d m) 1 = partMult (singleColPart d m) 1 := by
        unfold partGe partMult; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval i]; split_ifs <;> simp
      rw [hge1, qBinomK_self]
    · have hge_r : partGe (singleColPart d m) r = 0 := by
        unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; rw [hval i]; split_ifs <;> omega
      rw [hge_r, qBinomK_zero_right]
  rw [hpsi, one_mul]

-- Corollary 3b: Hook Pieri recursion P_{(d-k)}(u) * e_k = P_{(d-k, 1^k)}(u) + P_{(d-k+1, 1^{k-1})}(u)
private lemma hlP_hook_pieri {K : Type*} [Field K] {d k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (u : K)
    (hfact : ∀ r ≤ d + 1, qFactK r u ≠ 0) :
    hlP y (singleRowPart d (d - k)) u * elemSymm k y =
      hlP y (hookPart d k) u + hlP y (hookPart d (k - 1)) u := by
  have hrow_val : ∀ i : Fin (d + 1), (singleRowPart d (d - k) i).val = if i = 0 then d - k else 0 := by
    intro i; dsimp only [singleRowPart]; split_ifs <;> simp
  have hhook_val : ∀ (j : ℕ), j + 1 ≤ d → ∀ i : Fin (d + 1),
      (hookPart d j i).val = if i = 0 then d - j else if i.val ≤ j then 1 else 0 := by
    intro j hj i; dsimp only [hookPart]
    split_ifs with h0 hi
    · simp
    · simp [Nat.min_eq_left (by omega : 1 ≤ d)]
    · rfl
  have hrow_mem : singleRowPart d (d - k) ∈ partsM d (d - k) := by
    simp only [partsM, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i j hij => ?_, ?_⟩
    · change (singleRowPart d (d - k) j).val ≤ (singleRowPart d (d - k) i).val
      rw [hrow_val i, hrow_val j]
      by_cases hi : i = 0
      · subst hi; split_ifs <;> omega
      · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij) (Fin.zero_le i))
        simp [hi, hj]
    · simp_rw [hrow_val]; simp
  have hpieri := hlP_mul_elemSymm (a := d - k) (m := k) (by omega) y hy u hfact hrow_mem
  have hne : hookPart d k ≠ hookPart d (k - 1) := by
    intro heq
    have := congrArg (fun f => (f 0).val) heq
    rw [hhook_val k (by omega) 0, hhook_val (k - 1) (by omega) 0] at this
    simp at this; omega
  have hfilt : (partsM d (d - k + k)).filter (isVertStrip (singleRowPart d (d - k))) =
      {hookPart d k, hookPart d (k - 1)} := by
    ext mu
    simp only [Finset.mem_filter, partsM, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, show d - k + k = d by omega]
    constructor
    · rintro ⟨⟨hant, hsum⟩, hvs⟩
      have h0 := hvs 0; rw [hrow_val 0, if_pos rfl] at h0
      have hrest : ∀ i : Fin (d + 1), i ≠ 0 → (mu i).val ≤ 1 := fun i hi => by
        have := hvs i; rw [hrow_val i, if_neg hi] at this; omega
      have hge1 : ∀ j : ℕ, (mu 0).val = d - j → j + 1 ≤ d → mu = hookPart d j := by
        intro j hmu0 hj
        have htail_sum : (∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (mu i).val) = j := by
          have := Finset.add_sum_erase Finset.univ (fun i => (mu i).val) (Finset.mem_univ 0)
          omega
        have hpart1 : partGe mu 1 = j + 1 := by
          have h1 : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (mu i).val) =
              insert 0 ((Finset.univ.erase 0).filter fun i => 1 ≤ (mu i).val) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase]
            by_cases hi : i = 0
            · subst hi; simp [hmu0]; omega
            · simp [hi]
          have htail_card : ((Finset.univ.erase 0).filter fun i : Fin (d + 1) => 1 ≤ (mu i).val).card = j := by
            rw [← htail_sum]
            have : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (mu i).val =
                ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), if 1 ≤ (mu i).val then 1 else 0 := by
              refine Finset.sum_congr rfl fun i hi => by
                have := hrest i (Finset.mem_erase.mp hi).1; split_ifs <;> omega
            rw [this, Finset.sum_boole, Nat.cast_id]
          unfold partGe; rw [h1, Finset.card_insert_of_notMem (by simp), htail_card]
        funext i; apply Fin.ext
        rw [hhook_val j hj i]
        by_cases hi0 : i = 0
        · subst hi0; simp [hmu0]
        · rw [if_neg hi0]
          have hiff := partGe_iff_lt hant 1 i
          rw [hpart1] at hiff
          split_ifs with hij
          · have h1 := hiff.mpr (by omega); have h2 := hrest i hi0; omega
          · have h1 : ¬ 1 ≤ (mu i).val := fun h => hij (Nat.lt_succ_iff.mp (hiff.mp h))
            omega
      rcases h0 with h0 | h0
      · left; exact hge1 k h0 (by omega)
      · right; exact hge1 (k - 1) (by omega) (by omega)
    · rintro (rfl | rfl)
      · refine ⟨⟨fun i j hij => ?_, ?_⟩, fun i => ?_⟩
        · change (hookPart d k j).val ≤ (hookPart d k i).val
          rw [hhook_val k (by omega) i, hhook_val k (by omega) j]
          by_cases hi0 : i = 0
          · subst hi0; split_ifs <;> omega
          · have hj0 : j ≠ 0 := fun h => hi0 (le_antisymm (h ▸ hij) (Fin.zero_le i))
            rw [if_neg hi0, if_neg hj0]; split_ifs <;> omega
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
          rw [hhook_val k (by omega) 0, if_pos rfl]
          have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (hookPart d k i).val = k := by
            have : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (hookPart d k i).val =
                ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), if i.val ≤ k then 1 else 0 :=
              Finset.sum_congr rfl fun i hi => by
                rw [hhook_val k (by omega) i, if_neg (Finset.mem_erase.mp hi).1]
            rw [this, Finset.sum_boole, Nat.cast_id]
            refine Finset.card_bij (t := Finset.Icc 1 k) (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (by rw [Nat.card_Icc]; omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h => hi.1 (Fin.ext h)), hi.2⟩
            · intro v hv; rw [Finset.mem_Icc] at hv
              exact ⟨⟨v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by
                have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, hv.2⟩, rfl⟩
          omega
        · rw [hhook_val k (by omega) i, hrow_val i]; split_ifs <;> omega
      · refine ⟨⟨fun i j hij => ?_, ?_⟩, fun i => ?_⟩
        · change (hookPart d (k - 1) j).val ≤ (hookPart d (k - 1) i).val
          rw [hhook_val (k - 1) (by omega) i, hhook_val (k - 1) (by omega) j]
          by_cases hi0 : i = 0
          · subst hi0; split_ifs <;> omega
          · have hj0 : j ≠ 0 := fun h => hi0 (le_antisymm (h ▸ hij) (Fin.zero_le i))
            rw [if_neg hi0, if_neg hj0]; split_ifs <;> omega
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
          rw [hhook_val (k - 1) (by omega) 0, if_pos rfl]
          have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (hookPart d (k - 1) i).val = k - 1 := by
            have : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (hookPart d (k - 1) i).val =
                ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), if i.val ≤ k - 1 then 1 else 0 :=
              Finset.sum_congr rfl fun i hi => by
                rw [hhook_val (k - 1) (by omega) i, if_neg (Finset.mem_erase.mp hi).1]
            rw [this, Finset.sum_boole, Nat.cast_id]
            refine Finset.card_bij (t := Finset.Icc 1 (k - 1)) (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (by rw [Nat.card_Icc]; omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (fun h => hi.1 (Fin.ext h)), hi.2⟩
            · intro v hv; rw [Finset.mem_Icc] at hv
              exact ⟨⟨v, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by
                have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, hv.2⟩, rfl⟩
          omega
        · rw [hhook_val (k - 1) (by omega) i, hrow_val i]; split_ifs <;> omega
  have hpsi1 : psiPrime (hookPart d k) (singleRowPart d (d - k)) u = 1 := by
    unfold psiPrime
    refine Finset.prod_eq_one fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    by_cases h1 : r = 1
    · subst h1
      have hge_nu : partGe (singleRowPart d (d - k)) 1 = 1 := by
        unfold partGe
        have : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (singleRowPart d (d - k) i).val) = {0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hrow_val i]
          split_ifs with hi <;> [exact ⟨fun _ => hi, fun _ => by omega⟩; exact ⟨fun h => by omega, fun h => absurd h hi⟩]
        rw [this, Finset.card_singleton]
      have hge_mu : partGe (hookPart d k) 1 = partMult (hookPart d k) 1 + 1 := by
        rw [partGe_eq_partGe_add_partMult]
        have hge2 : partGe (hookPart d k) 2 = 1 := by
          unfold partGe
          have : (Finset.univ.filter fun i : Fin (d + 1) => 2 ≤ (hookPart d k i).val) = {0} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              hhook_val k (by omega) i]
            split_ifs with hi1 hi2
            · exact ⟨fun _ => hi1, fun _ => by omega⟩
            · exact ⟨fun h => by omega, fun h => absurd h hi1⟩
            · exact ⟨fun h => by omega, fun h => absurd h hi1⟩
          rw [this, Finset.card_singleton]
        change partGe (hookPart d k) 2 + partMult (hookPart d k) 1 = _
        rw [hge2, add_comm]
      rw [hge_nu, hge_mu, Nat.add_sub_cancel, qBinomK_self]
    · have hdiff : partGe (hookPart d k) r - partGe (singleRowPart d (d - k)) r = 0 := by
        have heq : partGe (hookPart d k) r = partGe (singleRowPart d (d - k)) r := by
          unfold partGe; congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hhook_val k (by omega) i, hrow_val i]
          split_ifs <;> omega
        omega
      rw [hdiff, qBinomK_zero_right]
  have hpsi2 : psiPrime (hookPart d (k - 1)) (singleRowPart d (d - k)) u = 1 := by
    unfold psiPrime
    refine Finset.prod_eq_one fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    by_cases h1 : r = 1
    · subst h1
      have hge_nu : partGe (singleRowPart d (d - k)) 1 = 1 := by
        unfold partGe
        have : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (singleRowPart d (d - k) i).val) = {0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hrow_val i]
          split_ifs with hi <;> [exact ⟨fun _ => hi, fun _ => by omega⟩; exact ⟨fun h => by omega, fun h => absurd h hi⟩]
        rw [this, Finset.card_singleton]
      have hge_mu : partGe (hookPart d (k - 1)) 1 = partMult (hookPart d (k - 1)) 1 + 1 := by
        rw [partGe_eq_partGe_add_partMult]
        have hge2 : partGe (hookPart d (k - 1)) 2 = 1 := by
          unfold partGe
          have : (Finset.univ.filter fun i : Fin (d + 1) => 2 ≤ (hookPart d (k - 1) i).val) = {0} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              hhook_val (k - 1) (by omega) i]
            split_ifs with hi1 hi2
            · exact ⟨fun _ => hi1, fun _ => by omega⟩
            · exact ⟨fun h => by omega, fun h => absurd h hi1⟩
            · exact ⟨fun h => by omega, fun h => absurd h hi1⟩
          rw [this, Finset.card_singleton]
        change partGe (hookPart d (k - 1)) 2 + partMult (hookPart d (k - 1)) 1 = _
        rw [hge2, add_comm]
      rw [hge_nu, hge_mu, Nat.add_sub_cancel, qBinomK_self]
    · by_cases htop : r = d - k + 1
      · subst htop
        have hmult : partMult (hookPart d (k - 1)) (d - k + 1) = 1 := by
          unfold partMult
          have : (Finset.univ.filter fun i : Fin (d + 1) => (hookPart d (k - 1) i).val = d - k + 1) = {0} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              hhook_val (k - 1) (by omega) i]
            by_cases hi0 : i = 0
            · subst hi0; simp; omega
            · rw [if_neg hi0]
              by_cases hi1 : i.val ≤ k - 1
              · rw [if_pos hi1]; simp [hi0]; omega
              · rw [if_neg hi1]; simp [hi0]
          rw [this, Finset.card_singleton]
        have hge_mu : partGe (hookPart d (k - 1)) (d - k + 1) = 1 := by
          unfold partGe
          have : (Finset.univ.filter fun i : Fin (d + 1) => d - k + 1 ≤ (hookPart d (k - 1) i).val) = {0} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              hhook_val (k - 1) (by omega) i]
            by_cases hi0 : i = 0
            · subst hi0; simp; omega
            · rw [if_neg hi0]
              by_cases hi1 : i.val ≤ k - 1
              · rw [if_pos hi1]; simp [hi0]; omega
              · rw [if_neg hi1]; simp [hi0]
          rw [this, Finset.card_singleton]
        have hge_nu : partGe (singleRowPart d (d - k)) (d - k + 1) = 0 := by
          unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; rw [hrow_val i]; split_ifs <;> omega
        rw [hmult, hge_mu, hge_nu, Nat.sub_zero, qBinomK_self]
      · have hdiff : partGe (hookPart d (k - 1)) r - partGe (singleRowPart d (d - k)) r = 0 := by
          have heq : partGe (hookPart d (k - 1)) r = partGe (singleRowPart d (d - k)) r := by
            unfold partGe; congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              hhook_val (k - 1) (by omega) i, hrow_val i]
            split_ifs <;> omega
          omega
        rw [hdiff, qBinomK_zero_right]
  rw [hpieri, hfilt, Finset.sum_pair hne, hpsi1, hpsi2, one_mul, one_mul]

/-! ### Section 4B: Generalized Single-Row Closed Form and Lagrange Recursion -/

private lemma single_row_closed_form_gen {K : Type*} [Field K] {d m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0) (u : K)
    (hnorm_ne : qFactK d u ≠ 0) :
    hlP y (singleRowPart d m) u =
      ∑ r : Fin (d + 1), y r ^ m * ∏ s ∈ Finset.univ.erase r, (y r - u * y s) / (y r - y s) := by
  have hp0 : (singleRowPart d m 0).val = m := by
    simp [singleRowPart, Nat.min_eq_left hmd]
  have hprest : ∀ i : Fin (d + 1), i ≠ 0 → singleRowPart d m i = 0 := by
    intro i hi; simp [singleRowPart, hi]
  have hp0_ne : singleRowPart d m 0 ≠ 0 := by
    intro h0; have := congrArg Fin.val h0; rw [hp0] at this; simp at this; omega
  unfold hlP hlSum hlNorm
  have hnorm_eq : (∏ a : Fin (d + 1),
      qFactK (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d m i = a).card u) = qFactK d u := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
    have hcard0 : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d m i = 0).card = d := by
      have hf : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d m i = 0) = Finset.univ.erase 0 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
        exact ⟨fun hi h0 => hp0_ne (h0 ▸ hi), fun hi => hprest i hi⟩
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]; omega
    have herase_one : (∏ a ∈ Finset.univ.erase (0 : Fin (d + 1)),
        qFactK (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d m i = a).card u) = 1 := by
      refine Finset.prod_eq_one fun a ha => ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      by_cases hap : singleRowPart d m 0 = a
      · have hsub : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d m i = a) = {0} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hia => by by_contra hi0; exact ha0 (hia.symm.trans (hprest i hi0)), fun hi0 => hi0 ▸ hap⟩
        rw [hsub, Finset.card_singleton]; simp [qFactK]
      · have hsub : (Finset.univ.filter fun i : Fin (d + 1) => singleRowPart d m i = a) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          by_cases hi0 : i = 0
          · subst hi0; exact hap
          · rw [hprest i hi0]; exact ha0.symm
        rw [hsub, Finset.card_empty]; simp [qFactK]
    rw [hcard0, herase_one, mul_one]
  rw [hnorm_eq, ← Equiv.Perm.decomposeFin.symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hterm : ∀ (p : Fin (d + 1)) (e : Equiv.Perm (Fin d)),
      (∏ i : Fin (d + 1), y (Equiv.Perm.decomposeFin.symm (p, e) i) ^ (singleRowPart d m i).val) *
        (∏ i : Fin (d + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (d + 1) => i < j),
          (y (Equiv.Perm.decomposeFin.symm (p, e) i) -
            u * y (Equiv.Perm.decomposeFin.symm (p, e) j)) /
          (y (Equiv.Perm.decomposeFin.symm (p, e) i) -
            y (Equiv.Perm.decomposeFin.symm (p, e) j))) =
      (y p ^ m * ∏ s ∈ Finset.univ.erase p, (y p - u * y s) / (y p - y s)) *
        ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
          (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
          (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ)) := by
    intro p e
    have hmon : (∏ i : Fin (d + 1), y (Equiv.Perm.decomposeFin.symm (p, e) i) ^ (singleRowPart d m i).val) =
        y p ^ m := by
      rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero, hp0]
      have hrest_one : (∏ i : Fin d,
          y (Equiv.Perm.decomposeFin.symm (p, e) i.succ) ^ (singleRowPart d m i.succ).val) = 1 :=
        Finset.prod_eq_one fun i _ => by rw [hprest i.succ (Fin.succ_ne_zero i)]; simp
      rw [hrest_one, mul_one]
    rw [hmon, Fin.prod_univ_succ, mul_assoc]
    congr 1; congr 1
    · have hf0 : Finset.univ.filter (fun j : Fin (d + 1) => (0 : Fin (d + 1)) < j) =
          Finset.univ.map ⟨Fin.succ, Fin.succ_injective d⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hj => ⟨j.pred (ne_of_gt hj), Fin.succ_pred j (ne_of_gt hj)⟩,
          fun ⟨k, hk⟩ => hk ▸ Fin.succ_pos k⟩
      rw [hf0, Finset.prod_map]
      simp only [Function.Embedding.coeFn_mk, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ]
      rw [Equiv.prod_comp e (fun k : Fin d =>
        (y p - u * y ((Equiv.swap 0 p) k.succ)) / (y p - y ((Equiv.swap 0 p) k.succ))),
        ← OMA.R_arxiv_2610_41155_R1.swap_zero_succ_map_eq_erase p, Finset.prod_map]
      rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hfi : Finset.univ.filter (fun j : Fin (d + 1) => i.succ < j) =
          (Finset.univ.filter (fun j : Fin d => i < j)).map ⟨Fin.succ, Fin.succ_injective d⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          have hj0 : j ≠ 0 := ne_of_gt (lt_trans (Fin.succ_pos i) hj)
          exact ⟨j.pred hj0, by rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hj0]; exact hj, Fin.succ_pred j hj0⟩
        · rintro ⟨k, hik, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hik
      rw [hfi, Finset.prod_map]
      simp [Equiv.Perm.decomposeFin_symm_apply_succ]
  simp_rw [hterm, ← Finset.mul_sum]
  have hind : ∀ p : Fin (d + 1),
      (∑ e : Equiv.Perm (Fin d),
        ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
          (y ((Equiv.swap 0 p) (e i).succ) - u * y ((Equiv.swap 0 p) (e j).succ)) /
          (y ((Equiv.swap 0 p) (e i).succ) - y ((Equiv.swap 0 p) (e j).succ))) = qFactK d u := by
    intro p
    exact OMA.R_arxiv_2610_41155_R1.macdonald_poincare_sum d (fun k : Fin d => y ((Equiv.swap 0 p) k.succ))
      (hy.comp ((Equiv.swap 0 p).injective.comp (Fin.succ_injective d)))
      (fun k => hy0 ((Equiv.swap 0 p) k.succ)) u
  simp_rw [hind, ← Finset.sum_mul, mul_div_cancel_right₀ _ hnorm_ne]

-- Single-row recursion: sum_{r=0}^{m-1} (-1)^r P_{(m-r)}(t) * e_r = (-1)^(m-1) * [m]_t * e_m
private lemma hlP_singleRow_recursion {K : Type*} [Field K] {d m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (t : K) (ht1 : t ≠ 1) (hnorm_ne : qFactK d t ≠ 0) :
    ∑ r ∈ Finset.range m, (-1 : K) ^ r * hlP y (singleRowPart d (m - r)) t * elemSymm r y =
      (-1 : K) ^ (m - 1) * (∑ k ∈ Finset.range m, t ^ k) * elemSymm m y := by
  have hlag := congrArg (fun P => P.coeff (d + 1 - m)) (lagrange_prod_sub_identity y hy t)
  -- LHS coeff (d + 1 - m)
  have hlhs : ((∏ s : Fin (d + 1), (Polynomial.X - Polynomial.C (t * y s))) -
      (∏ s : Fin (d + 1), (Polynomial.X - Polynomial.C (y s)))).coeff (d + 1 - m) =
      (1 - t) * ((-1 : K) ^ (m - 1) * (∑ k ∈ Finset.range m, t ^ k) * elemSymm m y) := by
    rw [Polynomial.coeff_sub]
    have hcard : (Finset.univ : Finset (Fin (d + 1))).card = d + 1 := by simp
    have h1 := coeff_prod_X_sub_C (Finset.univ : Finset (Fin (d + 1))) (fun s => t * y s) m (by omega)
    have h2 := coeff_prod_X_sub_C (Finset.univ : Finset (Fin (d + 1))) y m (by omega)
    rw [hcard] at h1 h2
    have htm : ∑ T ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard m, ∏ s ∈ T, (t * y s) =
        t ^ m * elemSymm m y := by
      unfold elemSymm; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hT).2]
    have h2' : (∏ s : Fin (d + 1), (Polynomial.X - Polynomial.C (y s))).coeff (d + 1 - m) =
        (-1 : K) ^ m * elemSymm m y := h2
    rw [h1, h2', htm]
    have hgeom : (1 - t) * ∑ k ∈ Finset.range m, t ^ k = 1 - t ^ m := by
      have := geom_sum_mul t m
      linear_combination -this
    have hsign : (-1 : K) ^ m = -((-1 : K) ^ (m - 1)) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    rw [hsign]
    linear_combination -((-1 : K) ^ (m - 1) * elemSymm m y * hgeom)
  -- RHS coeff (d + 1 - m)
  have hrhs : (Polynomial.C (1 - t) * ∑ j : Fin (d + 1),
      Polynomial.C (y j * ∏ s ∈ Finset.univ.erase j, (y j - t * y s) / (y j - y s)) *
        ∏ s ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (y s))).coeff (d + 1 - m) =
      (1 - t) * ∑ j : Fin (d + 1),
        (y j * ∏ s ∈ Finset.univ.erase j, (y j - t * y s) / (y j - y s)) *
        ((-1 : K) ^ (m - 1) * ∑ T ∈ (Finset.univ.erase j).powersetCard (m - 1), ∏ s ∈ T, y s) := by
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul]
    congr 1
    have hcard : (Finset.univ.erase j : Finset (Fin (d + 1))).card = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
    have hc := coeff_prod_X_sub_C (Finset.univ.erase j) y (m - 1) (by omega)
    rw [hcard, show d - (m - 1) = d + 1 - m by omega] at hc
    exact hc
  rw [hlhs, hrhs] at hlag
  have h1t : (1 - t : K) ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hcore := mul_left_cancel₀ h1t hlag
  -- Match LHS sum via single_row_closed_form_gen and sum_alt_pow_elemSymm!
  have hexpand : ∑ r ∈ Finset.range m, (-1 : K) ^ r * hlP y (singleRowPart d (m - r)) t * elemSymm r y =
      ∑ j : Fin (d + 1),
        (∏ s ∈ Finset.univ.erase j, (y j - t * y s) / (y j - y s)) *
        ∑ r ∈ Finset.range m, (-1 : K) ^ r * y j ^ (m - r) * elemSymm r y := by
    have h1 : ∀ r ∈ Finset.range m,
        (-1 : K) ^ r * hlP y (singleRowPart d (m - r)) t * elemSymm r y =
        ∑ j : Fin (d + 1),
          (∏ s ∈ Finset.univ.erase j, (y j - t * y s) / (y j - y s)) *
          ((-1 : K) ^ r * y j ^ (m - r) * elemSymm r y) := by
      intro r hr
      have hrm : r < m := Finset.mem_range.mp hr
      rw [single_row_closed_form_gen (by omega) (by omega) y hy hy0 t hnorm_ne,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hexpand, hcore]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_alt_pow_elemSymm y j m hm1]
  ring

/-! ### Section 5: Rpoly = (1 + X) * Lpoly, Single-Row Expansion, and Hook Expansion -/

private lemma qPochInv_eq_prod_sub {K : Type*} [Field K] {a : ℕ} (_ha : 1 ≤ a) (c : ℕ)
    (q t : K) (hq : q ≠ 0) :
    qPochInv (q ^ (-(a : ℤ)) * t) q c =
      q ^ (-((c * a + c * (c - 1) / 2 : ℕ) : ℤ)) *
        ∏ j ∈ Finset.range c, (q ^ (a + j) - t) := by
  induction c with
  | zero => simp [qPochInv]
  | succ c ih =>
    rw [qPochInv_succ, ih, Finset.prod_range_succ]
    have hfac : 1 - q ^ (-(a : ℤ)) * t * q ^ (-(c : ℤ)) =
        q ^ (-((a + c : ℕ) : ℤ)) * (q ^ (a + c) - t) := by
      rw [mul_sub, ← zpow_natCast q (a + c), ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
      have hpow : q ^ (-(a : ℤ)) * q ^ (-(c : ℤ)) = q ^ (-((a + c : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hq]; congr 1; push_cast; ring
      linear_combination -t * hpow
    have hexp : q ^ (-((c * a + c * (c - 1) / 2 : ℕ) : ℤ)) * q ^ (-((a + c : ℕ) : ℤ)) =
        q ^ (-(((c + 1) * a + (c + 1) * c / 2 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq]; congr 1
      have hnat : c * a + c * (c - 1) / 2 + (a + c) = (c + 1) * a + (c + 1) * c / 2 := by
        rw [tri_succ c]; ring
      push_cast [← hnat]; ring
    rw [hfac]
    simp only [Nat.add_sub_cancel]
    linear_combination (∏ j ∈ Finset.range c, (q ^ (a + j) - t)) * (q ^ (a + c) - t) * hexp

private lemma bRowK_eq_qPochInv {K : Type*} [Field K] {n : ℕ}
    {mu : Fin n → Fin n} (hmu : Antitone mu) (q t : K) (hq : q ≠ 0) :
    bRowK mu q t = q ^ (partN mu) * qPochInv (q ^ (-1 : ℤ) * t) q (partLen mu - 1) := by
  unfold bRowK gammaK
  have hlen_le : partLen mu * (partLen mu - 1) / 2 ≤ partN mu := by
    have hsum_tri : ∑ i ∈ Finset.range (partLen mu), i = partLen mu * (partLen mu - 1) / 2 :=
      Finset.sum_range_id (partLen mu)
    rw [← hsum_tri]
    unfold partN
    have hge_le : partLen mu ≤ n :=
      (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hsub : ∑ i ∈ Finset.range (partLen mu), i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ (mu i).val), i.val := by
      refine Finset.sum_bij (fun k hk => ⟨k, by rw [Finset.mem_range] at hk; omega⟩) ?_ ?_ ?_ ?_
      · intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (partGe_iff_lt hmu 1 ⟨k, by rw [Finset.mem_range] at hk; omega⟩).mpr ?_⟩
        exact Finset.mem_range.mp hk
      · intro k1 _ k2 _ h; exact congrArg Fin.val h
      · intro i hi
        have hlt := (partGe_iff_lt hmu 1 i).mp (Finset.mem_filter.mp hi).2
        exact ⟨i.val, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hsub]
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ (mu i).val), i.val
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => 1 ≤ (mu i).val), i.val * (mu i).val :=
          Finset.sum_le_sum fun i hi => Nat.le_mul_of_pos_right _ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin n, i.val * (mu i).val :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hpoch := qPochInv_eq_prod_sub (a := 1) le_rfl (partLen mu - 1) q t hq
  have htri_eq : (partLen mu - 1) * 1 + (partLen mu - 1) * (partLen mu - 1 - 1) / 2 =
      partLen mu * (partLen mu - 1) / 2 := by
    cases h : partLen mu with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, mul_one]
      have := tri_succ k
      omega
  rw [htri_eq] at hpoch
  have hprod_eq : ∏ j ∈ Finset.range (partLen mu - 1), (q ^ (1 + j) - t) =
      ∏ i ∈ Finset.range (partLen mu - 1), (q ^ (i + 1) - t) :=
    Finset.prod_congr rfl fun j _ => by rw [add_comm]
  rw [hprod_eq] at hpoch
  simp only [Nat.cast_one] at hpoch
  rw [hpoch, ← mul_assoc]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq]
  congr 1
  have hcast : ((partN mu - partLen mu * (partLen mu - 1) / 2 : ℕ) : ℤ) =
      (partN mu : ℤ) - ((partLen mu * (partLen mu - 1) / 2 : ℕ) : ℤ) := Nat.cast_sub hlen_le
  linarith

private lemma partN_eq_extraN {n : ℕ} {mu : Fin n → Fin n} (hmu : Antitone mu) :
    let L := partGe mu 2
    let m1 := partMult mu 1
    partN mu = extraN mu + L * (L - 1) / 2 + (L + m1) * (L + m1 - 1) / 2 := by
  intro L m1
  have hell : L + m1 = partLen mu := by
    have := partGe_eq_partGe_add_partMult mu 1
    change partGe mu 1 = partGe mu 2 + partMult mu 1 at this
    dsimp only [L, m1, partLen]; omega
  have hsum_range : ∀ k : ℕ, k ≤ n →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), i.val = k * (k - 1) / 2 := by
    intro k hk
    rw [← Finset.sum_range_id k]
    refine Finset.sum_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro v hv; exact ⟨⟨v, by rw [Finset.mem_range] at hv; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hv⟩, rfl⟩
  have hL_le : L ≤ n :=
    (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  have hell_le : L + m1 ≤ n := by
    rw [hell]
    exact (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans (by rw [Finset.card_univ, Fintype.card_fin])
  rw [← hsum_range L hL_le, ← hsum_range (L + m1) hell_le]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L), i.val =
      ∑ i : Fin n, if 2 ≤ (mu i).val then i.val else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (partGe_iff_lt hmu 2 i).symm
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < L + m1), i.val =
      ∑ i : Fin n, if 1 ≤ (mu i).val then i.val else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hell]
    exact (partGe_iff_lt hmu 1 i).symm
  rw [h1, h2]
  unfold partN extraN
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h2i : 2 ≤ (mu i).val
  · have h1i : 1 ≤ (mu i).val := by omega
    rw [if_pos h2i, if_pos h2i, if_pos h1i]
    have : (mu i).val = ((mu i).val - 2) + 1 + 1 := by omega
    conv_lhs => rw [this]
    ring
  · by_cases h1i : 1 ≤ (mu i).val
    · have : (mu i).val = 1 := by omega
      rw [if_neg h2i, if_neg h2i, if_pos h1i, this]; ring
    · have : (mu i).val = 0 := by omega
      rw [if_neg h2i, if_neg h2i, if_neg h1i, this]; ring

private lemma sum_Ico_nat (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, i = (b - a) * b - (b - a) * (b - a + 1) / 2 := by
  have h1 : ∑ i ∈ Finset.range a, i + ∑ i ∈ Finset.Ico a b, i = ∑ i ∈ Finset.range b, i := by
    have hunion : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hunion, Finset.sum_union hdisj]
  rw [Finset.sum_range_id, Finset.sum_range_id] at h1
  -- 2 * (b*(b-1)/2 - a*(a-1)/2) = b*(b-1) - a*(a-1) = (b-a)*(b+a-1) = 2*(b-a)*b - (b-a)*(b-a+1)
  have hev : ∀ k : ℕ, 2 * (k * (k - 1) / 2) = k * (k - 1) := fun k => by
    have : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring⟩
    exact Nat.mul_div_cancel' this
  have hev2 : 2 * ((b - a) * (b - a + 1) / 2) = (b - a) * (b - a + 1) := by
    have := hev (b - a + 1)
    rw [show b - a + 1 - 1 = b - a by omega, mul_comm (b - a + 1) (b - a)] at this
    exact this
  have h2 : 2 * ∑ i ∈ Finset.Ico a b, i = b * (b - 1) - a * (a - 1) := by
    have ha := hev a; have hb := hev b; omega
  have h3 : 2 * ((b - a) * b - (b - a) * (b - a + 1) / 2) = b * (b - 1) - a * (a - 1) := by
    have hle1 : (b - a) * (b - a + 1) / 2 ≤ (b - a) * b := by
      have : (b - a) * (b - a + 1) ≤ 2 * ((b - a) * b) := by
        cases h : b - a with
        | zero => simp
        | succ r =>
          have : r + 1 ≤ b := by omega
          nlinarith
      omega
    have hmul_eq : 2 * ((b - a) * b) - (b - a) * (b - a + 1) = b * (b - 1) - a * (a - 1) := by
      zify [hab, show (b - a) * (b - a + 1) ≤ 2 * ((b - a) * b) by omega]
      cases a with
      | zero =>
        cases b with
        | zero => simp
        | succ b => simp; ring
      | succ a =>
        have hb1 : 1 ≤ b := by omega
        have hba : a + 1 ≤ b := hab
        have hle_ab : (a + 1) * a ≤ b * (b - 1) := by
          have : a ≤ b - 1 := by omega
          exact Nat.mul_le_mul hba this
        simp only [Nat.add_sub_cancel]
        zify [hb1, hle_ab]
        ring
    omega
  omega

-- Lemma 6.6 + 6.8 + Prop 6.11 combined: Rpoly = (1 + X) * Lpoly for mu ≠ singleCol!
private lemma Rpoly_eq_Lpoly {K : Type*} [Field K] {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d)
    {mu : Fin (d + 1) → Fin (d + 1)} (hmu : mu ∈ partsM d m) (hL : 1 ≤ partGe mu 2)
    (q t : K) (hq : q ≠ 0) :
    ∑ r ∈ Finset.range m,
        Polynomial.C (∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
          psiPrime mu nu q * bRowK nu q t) * Polynomial.X ^ r =
      (1 + Polynomial.X) *
        ∑ k ∈ Finset.range m, Polynomial.C (bHookK m k mu q t) * Polynomial.X ^ k := by
  have hmu_ant : Antitone mu := (Finset.mem_filter.mp hmu).2.1
  have hmu_sum : (∑ i, (mu i).val) = m := (Finset.mem_filter.mp hmu).2.2
  let L := partGe mu 2
  let m1 := partMult mu 1
  let ell := partLen mu
  have hell_eq : L + m1 = ell := by
    have := partGe_eq_partGe_add_partMult mu 1
    change partGe mu 1 = partGe mu 2 + partMult mu 1 at this
    dsimp only [L, m1, ell, partLen]; omega
  have hell_lt_m : ell < m := by
    have hmu0 : 2 ≤ (mu 0).val := (partGe_iff_lt hmu_ant 2 0).mpr (by simp only [Fin.val_zero]; omega)
    have hge1 : ∀ i : Fin (d + 1), i.val < ell → 1 ≤ (mu i).val :=
      fun i hi => (partGe_iff_lt hmu_ant 1 i).mpr hi
    have hge_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ (mu i).val), (mu i).val ≤ m := by
      rw [← hmu_sum]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h0mem : (0 : Fin (d + 1)) ∈ Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ (mu i).val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0mem] at hge_sum
    have herase : ell - 1 ≤ ∑ i ∈ (Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ (mu i).val)).erase 0, (mu i).val := by
      have hcard : ((Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ (mu i).val)).erase 0).card = ell - 1 := by
        rw [Finset.card_erase_of_mem h0mem]; rfl
      rw [← hcard]
      calc ((Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ (mu i).val)).erase 0).card
          = ∑ _i ∈ (Finset.univ.filter (fun i : Fin (d + 1) => 1 ≤ (mu i).val)).erase 0, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
    omega
  -- Part A: Lpoly = C (q ^ partN mu * qPochInv (q^{-1} t) q (L - 1)) * Fpoly L m1 q t
  have hLpoly_eq :
      ∑ k ∈ Finset.range m, Polynomial.C (bHookK m k mu q t) * Polynomial.X ^ k =
        Polynomial.C (q ^ partN mu * qPochInv (q ^ (-1 : ℤ) * t) q (L - 1)) * Fpoly L m1 q t := by
    have hLne : partGe mu 2 ≠ 0 := by omega
    unfold Fpoly
    rw [Finset.mul_sum]
    have hsum_k : ∑ k ∈ Finset.range m, Polynomial.C (bHookK m k mu q t) * Polynomial.X ^ k =
        ∑ α ∈ Finset.range L, ∑ β ∈ Finset.range (m1 + 1),
          Polynomial.C (q ^ (extraN mu + (L - α) * (L - α - 1) / 2 + β * (L - 1 - α)) *
            (∏ j ∈ Finset.range (L - 1), (q ^ (j + 1) - t)) *
            (∏ j ∈ Finset.range (m1 - β), (q ^ (L - α + j) - t)) *
            qBinomK (L - 1) α q * qBinomK m1 β q) * Polynomial.X ^ (α + β) := by
      have hstep1 : ∀ k ∈ Finset.range m,
          Polynomial.C (bHookK m k mu q t) * Polynomial.X ^ k =
          ∑ α ∈ Finset.range L, ∑ β ∈ Finset.range (m1 + 1),
            if α + β = k then
              Polynomial.C (q ^ (extraN mu + (L - α) * (L - α - 1) / 2 + β * (L - 1 - α)) *
                (∏ j ∈ Finset.range (L - 1), (q ^ (j + 1) - t)) *
                (∏ j ∈ Finset.range (m1 - β), (q ^ (L - α + j) - t)) *
                qBinomK (L - 1) α q * qBinomK m1 β q) * Polynomial.X ^ k
            else 0 := by
        intro k _
        unfold bHookK
        rw [if_neg hLne, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => by dsimp only [L, m1]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hαL : α < L := Finset.mem_range.mp hα
      have hβm : β ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
      have hlt : α + β ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      simp [hlt]
    rw [hsum_k]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hαL : α < L := Finset.mem_range.mp hα
    have hβm : β ≤ m1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
    rw [← mul_assoc, ← map_mul]
    congr 2
    -- Prove exact scalar equality using qPochInv_eq_prod_sub and partN_eq_extraN!
    have hp1 := qPochInv_eq_prod_sub (a := 1) le_rfl (L - 1) q t hq
    have hp2 := qPochInv_eq_prod_sub (a := L - α) (by omega) (m1 - β) q t hq
    have htri1 : (L - 1) * 1 + (L - 1) * (L - 1 - 1) / 2 = L * (L - 1) / 2 := by
      cases h : L with
      | zero => omega
      | succ r => simp only [Nat.add_sub_cancel, mul_one]; have := tri_succ r; omega
    rw [htri1] at hp1
    have hprod1 : ∏ j ∈ Finset.range (L - 1), (q ^ (1 + j) - t) =
        ∏ j ∈ Finset.range (L - 1), (q ^ (j + 1) - t) :=
      Finset.prod_congr rfl fun j _ => by rw [add_comm]
    rw [hprod1] at hp1
    simp only [Nat.cast_one] at hp1
    rw [hp1, hp2]
    have hqpow : q ^ partN mu * q ^ (-((L * (L - 1) / 2 : ℕ) : ℤ)) *
        q ^ (-(((m1 - β) * (L - α) + (m1 - β) * (m1 - β - 1) / 2 : ℕ) : ℤ)) *
        q ^ (((α * (α + 1) / 2 : ℕ) : ℤ) - (α : ℤ) * ((L + m1 : ℕ) : ℤ) +
             ((β * (β - 1) / 2 : ℕ) : ℤ) - (β : ℤ) * (m1 : ℤ)) =
        q ^ (extraN mu + (L - α) * (L - α - 1) / 2 + β * (L - 1 - α)) := by
      rw [← zpow_natCast q (partN mu),
        ← zpow_natCast q (extraN mu + (L - α) * (L - α - 1) / 2 + β * (L - 1 - α)),
        ← zpow_add₀ hq, ← zpow_add₀ hq, ← zpow_add₀ hq]
      congr 1
      have hN := partN_eq_extraN hmu_ant
      have h2tri : ∀ k : ℕ, 2 * ((k * (k - 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
        intro k
        have hev : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
          have : 2 ∣ k * (k - 1) := by
            rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · exact ⟨r * (r + r - 1), by ring⟩
            · exact ⟨(2 * r + 1) * r, by rw [show 2 * r + 1 - 1 = 2 * r by omega]; ring⟩
          exact Nat.mul_div_cancel' this
        cases k with
        | zero => simp
        | succ k =>
          have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k := by simpa using hev
          have h2 : (2 : ℤ) * (((k + 1) * k / 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
            exact_mod_cast h1
          simp only [Nat.add_sub_cancel]; rw [h2]; push_cast; ring
      have h2tri_up : ∀ k : ℕ, 2 * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
        intro k
        have h1 := h2tri (k + 1)
        simp only [Nat.add_sub_cancel] at h1
        rw [mul_comm k (k + 1), h1]
        push_cast; ring
      -- Multiply exponent equality by 2 in ℤ!
      have hcastN : (partN mu : ℤ) = (extraN mu : ℤ) + ((L * (L - 1) / 2 : ℕ) : ℤ) +
          (((L + m1) * (L + m1 - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hN
      have hsub1 : ((m1 - β : ℕ) : ℤ) = (m1 : ℤ) - (β : ℤ) := Nat.cast_sub hβm
      have hsub2 : ((L - α : ℕ) : ℤ) = (L : ℤ) - (α : ℤ) := Nat.cast_sub hαL.le
      have hsub3 : ((L - 1 - α : ℕ) : ℤ) = (L : ℤ) - 1 - (α : ℤ) := by omega
      have ht1 := h2tri (L + m1)
      have ht2 := h2tri (m1 - β)
      have ht3 := h2tri_up α
      have ht4 := h2tri β
      have ht5 := h2tri (L - α)
      rw [hcastN]
      push_cast [hsub1, hsub2, hsub3] at ht1 ht2 ht3 ht4 ht5 ⊢
      linarith [show 2 * ((L : ℤ) + m1) * ((L : ℤ) + m1 - 1) -
          4 * ((m1 : ℤ) - β) * ((L : ℤ) - α) - 2 * ((m1 : ℤ) - β) * ((m1 : ℤ) - β - 1) +
          2 * (α : ℤ) * ((α : ℤ) + 1) - 4 * (α : ℤ) * ((L : ℤ) + m1) +
          2 * (β : ℤ) * ((β : ℤ) - 1) - 4 * (β : ℤ) * (m1 : ℤ) =
          2 * ((L : ℤ) - α) * ((L : ℤ) - α - 1) + 4 * (β : ℤ) * ((L : ℤ) - 1 - α) by ring]
    linear_combination (∏ j ∈ Finset.range (L - 1), (q ^ (j + 1) - t)) *
      (∏ j ∈ Finset.range (m1 - β), (q ^ (L - α + j) - t)) *
      qBinomK (L - 1) α q * qBinomK m1 β q * hqpow.symm
  -- Part B: Rpoly = C (q ^ partN mu) * (1 + X) * Spoly L m1 q t * prod_{j ∈ Ico 1 L} (1 + C (q^{-j}) * X)
  have hRpoly_eq :
      ∑ r ∈ Finset.range m,
        Polynomial.C (∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
          psiPrime mu nu q * bRowK nu q t) * Polynomial.X ^ r =
      Polynomial.C (q ^ partN mu) * (1 + Polynomial.X) * Spoly L m1 q t *
        ∏ j ∈ Finset.Ico 1 L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
    -- Bijection between {nu | Antitone nu ∧ isVertStrip nu mu} and piFinset over Fin d (v = j.val + 1)
    let Dom := Fintype.piFinset fun j : Fin d => Finset.range (partMult mu (j.val + 1) + 1)
    let subVert : (Fin d → ℕ) → (Fin (d + 1) → Fin (d + 1)) := fun rv i =>
      if h0 : (mu i).val = 0 then 0
      else if partGe mu (mu i).val - rv ⟨(mu i).val - 1, by have := (mu i).isLt; omega⟩ ≤ i.val then
        ⟨(mu i).val - 1, by have := (mu i).isLt; omega⟩
      else mu i
    have hsubVert_props : ∀ rv ∈ Dom,
        let nu := subVert rv
        Antitone nu ∧ isVertStrip nu mu ∧
        (∀ j : Fin d, partGe mu (j.val + 1) - partGe nu (j.val + 1) = rv j) ∧
        (∑ i : Fin (d + 1), (nu i).val) + (∑ j : Fin d, rv j) = m ∧
        (∑ j : Fin d, rv j) < m ∧
        partLen nu = ell - rv ⟨0, by omega⟩ ∧
        partN mu - partN nu =
          ∑ j : Fin d, (rv j * partGe mu (j.val + 1) - rv j * (rv j + 1) / 2) ∧
        partN nu ≤ partN mu := by
      intro rv hrv nu
      have hrv_le : ∀ j : Fin d, rv j ≤ partMult mu (j.val + 1) := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hrv j))
      have hval_nu : ∀ i : Fin (d + 1), (nu i).val =
          if h0 : (mu i).val = 0 then 0
          else if partGe mu (mu i).val - rv ⟨(mu i).val - 1, by have := (mu i).isLt; omega⟩ ≤ i.val then
            (mu i).val - 1
          else (mu i).val := by
        intro i; dsimp only [nu, subVert]; split_ifs <;> rfl
      have hvs_nu : isVertStrip nu mu := by
        intro i; rw [hval_nu i]; split_ifs with h0 h1 <;> [left; right; left] <;> omega
      have hant_nu : Antitone nu := by
        intro i1 i2 h12
        change (nu i2).val ≤ (nu i1).val
        rw [hval_nu i1, hval_nu i2]
        have hmu12 : (mu i2).val ≤ (mu i1).val := hmu_ant h12
        by_cases heq : (mu i1).val = (mu i2).val
        · split_ifs with h0a h1a h0b h1b <;> try omega
          · have h12v : i1.val ≤ i2.val := h12
            have hrv_eq : rv ⟨(mu i1).val - 1, by have := (mu i1).isLt; omega⟩ =
                   rv ⟨(mu i2).val - 1, by have := (mu i2).isLt; omega⟩ := by
              congr 1; apply Fin.ext; dsimp only; omega
            have hge_eq : partGe mu (mu i1).val = partGe mu (mu i2).val := by rw [heq]
            omega
        · split_ifs <;> omega
      -- Compute the dropped set in block B_v = {i | (mu i).val = v} for v = j.val + 1
      have hdrop_set : ∀ j : Fin d,
          (Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = j.val + 1 ∧ (nu i).val = j.val) =
          Finset.univ.filter fun i : Fin (d + 1) =>
            partGe mu (j.val + 1) - rv j ≤ i.val ∧ i.val < partGe mu (j.val + 1) := by
        intro j
        have hge_split := partGe_eq_partGe_add_partMult mu (j.val + 1)
        have hjle := hrv_le j
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hiff1 := partGe_iff_lt hmu_ant (j.val + 1) i
        have hiff2 := partGe_iff_lt hmu_ant (j.val + 2) i
        constructor
        · rintro ⟨hv, hnv⟩
          rw [hval_nu i, dif_neg (by omega)] at hnv
          have hcond : partGe mu (j.val + 1) - rv j ≤ i.val := by
            by_contra hnot
            have heq_sub : partGe mu (mu i).val - rv ⟨(mu i).val - 1, by have := (mu i).isLt; omega⟩ =
                partGe mu (j.val + 1) - rv j := by
              have hfin : (⟨(mu i).val - 1, by have := (mu i).isLt; omega⟩ : Fin d) = j :=
                Fin.ext (by dsimp only; omega)
              rw [hfin, hv]
            rw [if_neg (by omega)] at hnv; omega
          exact ⟨hcond, hiff1.mp (by omega)⟩
        · rintro ⟨hlo, hhi⟩
          have hv1 : j.val + 1 ≤ (mu i).val := hiff1.mpr hhi
          have hv2 : ¬ j.val + 2 ≤ (mu i).val := fun h => by
            have hlt2 := hiff2.mp h
            change partGe mu (j.val + 1) = partGe mu (j.val + 2) + partMult mu (j.val + 1) at hge_split
            omega
          have hv : (mu i).val = j.val + 1 := by omega
          refine ⟨hv, ?_⟩
          rw [hval_nu i, dif_neg (by omega)]
          have hcond : partGe mu (mu i).val - rv ⟨(mu i).val - 1, by have := (mu i).isLt; omega⟩ ≤ i.val := by
            have heq_sub : partGe mu (mu i).val - rv ⟨(mu i).val - 1, by have := (mu i).isLt; omega⟩ =
                partGe mu (j.val + 1) - rv j := by
              have hfin : (⟨(mu i).val - 1, by have := (mu i).isLt; omega⟩ : Fin d) = j :=
                Fin.ext (by dsimp only; omega)
              rw [hfin, hv]
            omega
          rw [if_pos hcond, hv]; omega
      have hdrop_card : ∀ j : Fin d,
          (Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = j.val + 1 ∧ (nu i).val = j.val).card = rv j := by
        intro j
        rw [hdrop_set j]
        have hge_le : partGe mu (j.val + 1) ≤ d + 1 := (Finset.card_filter_le _ _).trans (by simp)
        have hge_split := partGe_eq_partGe_add_partMult mu (j.val + 1)
        have hjle := hrv_le j
        refine Finset.card_bij (t := Finset.Ico (partGe mu (j.val + 1) - rv j) (partGe mu (j.val + 1)))
          (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans ?_
        · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
        · intro k hk; rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
        · rw [Nat.card_Ico]; omega
      have hprom_j : ∀ j : Fin d, partGe mu (j.val + 1) - partGe nu (j.val + 1) = rv j := by
        intro j
        have := vertStrip_prom_eq hvs_nu j.val
        rw [← this]
        have hswap : (Finset.univ.filter fun i : Fin (d + 1) => (nu i).val = j.val ∧ (mu i).val = j.val + 1) =
            Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = j.val + 1 ∧ (nu i).val = j.val := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [hswap, hdrop_card j]
      have hsum_rv_lt : ∑ j : Fin d, rv j < m := by
        have hle_ell : ∑ j : Fin d, rv j ≤ ell := by
          calc ∑ j : Fin d, rv j
              ≤ ∑ j : Fin d, partMult mu (j.val + 1) := Finset.sum_le_sum fun j _ => hrv_le j
            _ = ∑ v ∈ Finset.Icc 1 d, partMult mu v := by
                refine Finset.sum_bij (fun j _ => j.val + 1) ?_ (fun _ _ _ _ h => Fin.ext (by omega)) ?_ (fun _ _ => rfl)
                · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
                · intro v hv; rw [Finset.mem_Icc] at hv
                  exact ⟨⟨v - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
            _ = ell := by
                dsimp only [ell]
                unfold partLen partGe partMult
                rw [← Finset.card_biUnion]
                · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_biUnion, Finset.mem_Icc]
                  exact ⟨fun ⟨v, ⟨hv1, _⟩, hvi⟩ => hvi ▸ hv1,
                    fun h => ⟨(mu i).val, ⟨h, Nat.lt_succ_iff.mp (mu i).isLt⟩, rfl⟩⟩
                · intro v1 _ v2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
                  intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        omega
      have hsum_nu : (∑ i : Fin (d + 1), (nu i).val) + (∑ j : Fin d, rv j) = m := by
        have hle_i : ∀ i : Fin (d + 1), (nu i).val ≤ (mu i).val := fun i => by rcases hvs_nu i with h | h <;> omega
        have hsub_sum := Finset.sum_tsub_distrib (s := Finset.univ) (f := fun i => (mu i).val)
          (g := fun i => (nu i).val) (fun i _ => hle_i i)
        have hdiff_eq : ∑ i : Fin (d + 1), ((mu i).val - (nu i).val) = ∑ j : Fin d, rv j := by
          have h1 : ∑ i : Fin (d + 1), ((mu i).val - (nu i).val) =
              (Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = (nu i).val + 1).card := by
            have : ∑ i : Fin (d + 1), ((mu i).val - (nu i).val) =
                ∑ i : Fin (d + 1), if (mu i).val = (nu i).val + 1 then 1 else 0 :=
              Finset.sum_congr rfl fun i _ => by rcases hvs_nu i with h | h <;> simp [h]
            rw [this, Finset.sum_boole, Nat.cast_id]
          rw [h1]
          have hbi : (Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = (nu i).val + 1) =
              (Finset.univ : Finset (Fin d)).biUnion fun j =>
                Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = j.val + 1 ∧ (nu i).val = j.val := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
            exact ⟨fun h => ⟨⟨(nu i).val, by have := (mu i).isLt; omega⟩, h, rfl⟩,
              fun ⟨j, hm, hn⟩ => by omega⟩
          rw [hbi, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun j _ => hdrop_card j
          · intro j1 _ j2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
            intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (Fin.ext (by omega))
        have hle_tot : ∑ i : Fin (d + 1), (nu i).val ≤ m := by
          rw [← hmu_sum]; exact Finset.sum_le_sum fun i _ => hle_i i
        omega
      have hlen_nu : partLen nu = ell - rv ⟨0, by omega⟩ := by
        have hp0 := hprom_j ⟨0, by omega⟩
        simp only [zero_add] at hp0
        have hle1 := (partGe_le_partGe_of_vertStrip hvs_nu 1).1
        dsimp only [ell, partLen]; omega
      have hpartN_le : partN nu ≤ partN mu := by
        unfold partN
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by rcases hvs_nu i with h | h <;> omega)
      have hpartN_diff : partN mu - partN nu =
          ∑ j : Fin d, (rv j * partGe mu (j.val + 1) - rv j * (rv j + 1) / 2) := by
        have hle_i : ∀ i : Fin (d + 1), i.val * (nu i).val ≤ i.val * (mu i).val := fun i =>
          Nat.mul_le_mul_left _ (by rcases hvs_nu i with h | h <;> omega)
        unfold partN
        rw [← Finset.sum_tsub_distrib (s := Finset.univ) (fun i _ => hle_i i)]
        have h1 : ∑ i : Fin (d + 1), (i.val * (mu i).val - i.val * (nu i).val) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => (mu i).val = (nu i).val + 1), i.val := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hvs_nu i with h | h
          · rw [h, Nat.sub_self, if_neg (by omega)]
          · rw [h, if_pos rfl, Nat.mul_add, mul_one, Nat.add_sub_cancel_left]
        rw [h1]
        have hbi : (Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = (nu i).val + 1) =
            (Finset.univ : Finset (Fin d)).biUnion fun j =>
              Finset.univ.filter fun i : Fin (d + 1) => (mu i).val = j.val + 1 ∧ (nu i).val = j.val := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun h => ⟨⟨(nu i).val, by have := (mu i).isLt; omega⟩, h, rfl⟩,
            fun ⟨j, hm, hn⟩ => by omega⟩
        rw [hbi, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hdrop_set j]
          have hge_le : partGe mu (j.val + 1) ≤ d + 1 := (Finset.card_filter_le _ _).trans (by simp)
          have hge_split := partGe_eq_partGe_add_partMult mu (j.val + 1)
          have hjle := hrv_le j
          have hsum_ico : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) =>
                partGe mu (j.val + 1) - rv j ≤ i.val ∧ i.val < partGe mu (j.val + 1)), i.val =
              ∑ k ∈ Finset.Ico (partGe mu (j.val + 1) - rv j) (partGe mu (j.val + 1)), k := by
            refine Finset.sum_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
            · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
            · intro k hk; rw [Finset.mem_Ico] at hk
              exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
          rw [hsum_ico, sum_Ico_nat _ _ (Nat.sub_le _ _),
            show partGe mu (j.val + 1) - (partGe mu (j.val + 1) - rv j) = rv j by omega]
        · intro j1 _ j2 _ hne; simp only [Function.onFun]; rw [Finset.disjoint_left]
          intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (Fin.ext (by omega))
      exact ⟨hant_nu, hvs_nu, hprom_j, hsum_nu, hsum_rv_lt, hlen_nu, hpartN_diff, hpartN_le⟩
    -- Rewrite LHS as sum over Dom!
    have hlhs_dom :
        ∑ r ∈ Finset.range m,
          Polynomial.C (∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
            psiPrime mu nu q * bRowK nu q t) * Polynomial.X ^ r =
        ∑ rv ∈ Dom,
          Polynomial.C (q ^ partN mu *
            (qBinomK m1 (rv ⟨0, by omega⟩) q *
              qPochInv (q ^ (-1 : ℤ) * t) q (ell - rv ⟨0, by omega⟩ - 1) *
              q ^ (((rv ⟨0, by omega⟩ * (rv ⟨0, by omega⟩ + 1) / 2 : ℕ) : ℤ) -
                   (rv ⟨0, by omega⟩ : ℤ) * (ell : ℤ))) *
            ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
              (qBinomK (partMult mu (j.val + 1)) (rv j) q *
                q ^ (((rv j * (rv j + 1) / 2 : ℕ) : ℤ) -
                     (rv j : ℤ) * (partGe mu (j.val + 1) : ℤ)))) *
          Polynomial.X ^ (∑ j : Fin d, rv j) := by
      -- First rewrite LHS as sum over all nu with Antitone nu ∧ isVertStrip nu mu
      have hbi_all :
          ∑ r ∈ Finset.range m,
            Polynomial.C (∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
              psiPrime mu nu q * bRowK nu q t) * Polynomial.X ^ r =
          ∑ rv ∈ Dom,
            Polynomial.C (psiPrime mu (subVert rv) q * bRowK (subVert rv) q t) *
              Polynomial.X ^ (∑ j : Fin d, rv j) := by
        have hsum_push : ∀ r ∈ Finset.range m,
            Polynomial.C (∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
              psiPrime mu nu q * bRowK nu q t) * Polynomial.X ^ r =
            ∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
              Polynomial.C (psiPrime mu nu q * bRowK nu q t) * Polynomial.X ^ r := by
          intro r _; rw [map_sum, Finset.sum_mul]
        rw [Finset.sum_congr rfl hsum_push]
        rw [← Finset.sum_fiberwise_of_maps_to (s := Dom) (t := Finset.range m)
          (g := fun rv => ∑ j : Fin d, rv j) (fun rv hrv => Finset.mem_range.mpr (hsubVert_props rv hrv).2.2.2.2.1)]
        refine Finset.sum_congr rfl fun r hr => ?_
        symm
        refine Finset.sum_bij (fun rv _ => subVert rv) ?_ ?_ ?_ ?_
        · intro rv hrv
          have h1 := Finset.mem_filter.mp hrv
          have hp := hsubVert_props rv h1.1
          simp only [Finset.mem_filter, partsM, Finset.mem_univ, true_and]
          exact ⟨⟨hp.1, by omega⟩, hp.2.1⟩
        · intro rv1 h1 rv2 h2 heq
          have hp1 := hsubVert_props rv1 (Finset.mem_filter.mp h1).1
          have hp2 := hsubVert_props rv2 (Finset.mem_filter.mp h2).1
          funext j
          rw [← hp1.2.2.1 j, ← hp2.2.2.1 j, heq]
        · intro nu hnu
          simp only [Finset.mem_filter, partsM, Finset.mem_univ, true_and] at hnu
          let rv : Fin d → ℕ := fun j => partGe mu (j.val + 1) - partGe nu (j.val + 1)
          have hrv_dom : rv ∈ Dom := by
            rw [Fintype.mem_piFinset]; intro j
            rw [Finset.mem_range, Nat.lt_succ_iff]
            have h1 := (vertStrip_stay_prom hnu.2 (j.val + 1)).2.2 (by omega)
            dsimp only [rv]; omega
          have hp := hsubVert_props rv hrv_dom
          have hsub_eq : subVert rv = nu := by
            funext i; apply Fin.ext
            have hge_eq : ∀ v : ℕ, partGe (subVert rv) v = partGe nu v := by
              intro v
              cases v with
              | zero => simp [partGe_zero]
              | succ u =>
                by_cases hu : u < d
                · have h1 := hp.2.2.1 ⟨u, hu⟩
                  have hle1 := (partGe_le_partGe_of_vertStrip hp.2.1 (u + 1)).1
                  have hle2 := (partGe_le_partGe_of_vertStrip hnu.2 (u + 1)).1
                  change partGe mu (u + 1) - partGe (subVert rv) (u + 1) =
                      partGe mu (u + 1) - partGe nu (u + 1) at h1
                  omega
                · have hz1 : partGe (subVert rv) (u + 1) = 0 := by
                    unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro k _; have := (subVert rv k).isLt; omega
                  have hz2 : partGe nu (u + 1) = 0 := by
                    unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro k _; have := (nu k).isLt; omega
                  rw [hz1, hz2]
            apply le_antisymm
            · exact (partGe_iff_lt hnu.1.1 (subVert rv i).val i).mpr
                (by rw [← hge_eq]; exact (partGe_iff_lt hp.1 (subVert rv i).val i).mp le_rfl)
            · exact (partGe_iff_lt hp.1 (nu i).val i).mpr
                (by rw [hge_eq]; exact (partGe_iff_lt hnu.1.1 (nu i).val i).mp le_rfl)
          refine ⟨rv, Finset.mem_filter.mpr ⟨hrv_dom, ?_⟩, hsub_eq⟩
          have hsum := hp.2.2.2.1
          rw [hsub_eq, hnu.1.2] at hsum
          have hrm : r < m := Finset.mem_range.mp hr
          omega
        · intro rv hrv
          rw [(Finset.mem_filter.mp hrv).2]
      rw [hbi_all]
      refine Finset.sum_congr rfl fun rv hrv => ?_
      congr 2
      have hp := hsubVert_props rv hrv
      rw [bRowK_eq_qPochInv hp.1 q t hq, hp.2.2.2.2.2.1]
      -- Expand psiPrime mu (subVert rv) q as prod over Fin d
      have hpsi : psiPrime mu (subVert rv) q =
          qBinomK m1 (rv ⟨0, by omega⟩) q *
          ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), qBinomK (partMult mu (j.val + 1)) (rv j) q := by
        unfold psiPrime
        have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp)]
        have htop : qBinomK (partMult mu (d + 1)) (partGe mu (d + 1) - partGe (subVert rv) (d + 1)) q = 1 := by
          have : partGe mu (d + 1) = 0 := by
            unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _; exact not_le.mpr (mu i).isLt
          rw [this, Nat.zero_sub, qBinomK_zero_right]
        rw [htop, one_mul]
        have hbij : ∏ r ∈ Finset.Icc 1 d, qBinomK (partMult mu r) (partGe mu r - partGe (subVert rv) r) q =
            ∏ j : Fin d, qBinomK (partMult mu (j.val + 1)) (rv j) q := by
          symm
          refine Finset.prod_bij (fun j _ => j.val + 1) ?_ (fun _ _ _ _ h => Fin.ext (by omega)) ?_ ?_
          · intro j _; exact Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
          · intro r hr; rw [Finset.mem_Icc] at hr
            exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
          · intro j _; rw [hp.2.2.1 j]
        rw [hbij, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
      -- Combine powers of q!
      have hq_nu : q ^ partN (subVert rv) =
          q ^ partN mu *
          q ^ (((rv ⟨0, by omega⟩ * (rv ⟨0, by omega⟩ + 1) / 2 : ℕ) : ℤ) -
               (rv ⟨0, by omega⟩ : ℤ) * (ell : ℤ)) *
          ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
            q ^ (((rv j * (rv j + 1) / 2 : ℕ) : ℤ) -
                 (rv j : ℤ) * (partGe mu (j.val + 1) : ℤ)) := by
        have hprod_zpow : ∀ S : Finset (Fin d), ∀ f : Fin d → ℤ,
            ∏ j ∈ S, q ^ (f j) = q ^ (∑ j ∈ S, f j) := by
          intro S f
          induction S using Finset.induction with
          | empty => simp
          | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]
        rw [hprod_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq, ← zpow_add₀ hq]
        congr 1
        have hsum_all : (((rv ⟨0, by omega⟩ * (rv ⟨0, by omega⟩ + 1) / 2 : ℕ) : ℤ) -
              (rv ⟨0, by omega⟩ : ℤ) * (ell : ℤ)) +
            ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
              (((rv j * (rv j + 1) / 2 : ℕ) : ℤ) - (rv j : ℤ) * (partGe mu (j.val + 1) : ℤ)) =
            ∑ j : Fin d, (((rv j * (rv j + 1) / 2 : ℕ) : ℤ) - (rv j : ℤ) * (partGe mu (j.val + 1) : ℤ)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
          rfl
        rw [add_assoc, hsum_all]
        have hdiff_z : (partN mu : ℤ) - (partN (subVert rv) : ℤ) =
            ∑ j : Fin d, ((rv j : ℤ) * (partGe mu (j.val + 1) : ℤ) -
              ((rv j * (rv j + 1) / 2 : ℕ) : ℤ)) := by
          have hnat := hp.2.2.2.2.2.2.1
          have hle_n := hp.2.2.2.2.2.2.2
          have hcast : ((partN mu - partN (subVert rv) : ℕ) : ℤ) = (partN mu : ℤ) - (partN (subVert rv) : ℤ) :=
            Nat.cast_sub hle_n
          rw [← hcast, hnat, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj_le : rv j ≤ partGe mu (j.val + 1) := by
            have := partGe_eq_partGe_add_partMult mu (j.val + 1)
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hrv j))
            omega
          have htri_le : rv j * (rv j + 1) / 2 ≤ rv j * partGe mu (j.val + 1) := by
            have : rv j * (rv j + 1) ≤ 2 * (rv j * partGe mu (j.val + 1)) := by
              cases h : rv j with
              | zero => simp
              | succ r => nlinarith
            omega
          rw [Nat.cast_sub htri_le, Nat.cast_mul]
        have hneg_sum : ∑ j : Fin d, (((rv j * (rv j + 1) / 2 : ℕ) : ℤ) - (rv j : ℤ) * (partGe mu (j.val + 1) : ℤ)) =
            - ∑ j : Fin d, ((rv j : ℤ) * (partGe mu (j.val + 1) : ℤ) - ((rv j * (rv j + 1) / 2 : ℕ) : ℤ)) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [hpsi, hq_nu, Finset.prod_mul_distrib]
      ring
    rw [hlhs_dom]
    -- Factor sum over Dom via Finset.prod_sum!
    let Fterm : Fin d → ℕ → Polynomial K := fun j r =>
      if j = ⟨0, by omega⟩ then
        Polynomial.C (qBinomK m1 r q *
          qPochInv (q ^ (-1 : ℤ) * t) q (ell - r - 1) *
          q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * (ell : ℤ))) * Polynomial.X ^ r
      else
        Polynomial.C (qBinomK (partMult mu (j.val + 1)) r q *
          q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * (partGe mu (j.val + 1) : ℤ))) * Polynomial.X ^ r
    have hfactor :
        (∑ rv ∈ Dom,
          Polynomial.C (q ^ partN mu *
            (qBinomK m1 (rv ⟨0, by omega⟩) q *
              qPochInv (q ^ (-1 : ℤ) * t) q (ell - rv ⟨0, by omega⟩ - 1) *
              q ^ (((rv ⟨0, by omega⟩ * (rv ⟨0, by omega⟩ + 1) / 2 : ℕ) : ℤ) -
                   (rv ⟨0, by omega⟩ : ℤ) * (ell : ℤ))) *
            ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
              (qBinomK (partMult mu (j.val + 1)) (rv j) q *
                q ^ (((rv j * (rv j + 1) / 2 : ℕ) : ℤ) -
                     (rv j : ℤ) * (partGe mu (j.val + 1) : ℤ)))) *
          Polynomial.X ^ (∑ j : Fin d, rv j)) =
        Polynomial.C (q ^ partN mu) *
        (∏ j : Fin d,
          ∑ r ∈ Finset.range (partMult mu (j.val + 1) + 1), Fterm j r) := by
      rw [Finset.prod_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun rv _ => fun j _ => rv j) ?_ ?_ ?_ ?_
      · intro rv hrv; rw [Finset.mem_pi]; intro j _; exact Fintype.mem_piFinset.mp hrv j
      · intro rv1 _ rv2 _ heq; funext j; exact congrFun (congrFun heq j) (Finset.mem_univ j)
      · intro g hg
        refine ⟨fun j => g j (Finset.mem_univ j), Fintype.mem_piFinset.mpr fun j => Finset.mem_pi.mp hg j (Finset.mem_univ j), rfl⟩
      · intro rv _
        rw [Finset.prod_attach (s := Finset.univ) (f := fun j : Fin d => Fterm j (rv j))]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
        have hF0 : Fterm ⟨0, by omega⟩ (rv ⟨0, by omega⟩) =
            Polynomial.C (qBinomK m1 (rv ⟨0, by omega⟩) q *
              qPochInv (q ^ (-1 : ℤ) * t) q (ell - rv ⟨0, by omega⟩ - 1) *
              q ^ (((rv ⟨0, by omega⟩ * (rv ⟨0, by omega⟩ + 1) / 2 : ℕ) : ℤ) -
                   (rv ⟨0, by omega⟩ : ℤ) * (ell : ℤ))) * Polynomial.X ^ (rv ⟨0, by omega⟩) := by
          dsimp only [Fterm]; rw [if_pos rfl]
        have herase : ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), Fterm j (rv j) =
            Polynomial.C (∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
              (qBinomK (partMult mu (j.val + 1)) (rv j) q *
                q ^ (((rv j * (rv j + 1) / 2 : ℕ) : ℤ) - (rv j : ℤ) * (partGe mu (j.val + 1) : ℤ)))) *
            Polynomial.X ^ (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), rv j) := by
          have h1 : ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), Fterm j (rv j) =
              ∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
                (Polynomial.C (qBinomK (partMult mu (j.val + 1)) (rv j) q *
                  q ^ (((rv j * (rv j + 1) / 2 : ℕ) : ℤ) - (rv j : ℤ) * (partGe mu (j.val + 1) : ℤ))) *
                Polynomial.X ^ (rv j)) :=
            Finset.prod_congr rfl fun j hj => by dsimp only [Fterm]; rw [if_neg (Finset.mem_erase.mp hj).1]
          rw [h1, Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
        rw [hF0, herase]
        have hsum_X : (Polynomial.X : Polynomial K) ^ (∑ j : Fin d, rv j) =
            Polynomial.X ^ (rv ⟨0, by omega⟩) *
            Polynomial.X ^ (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), rv j) := by
          rw [← pow_add, Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
        rw [hsum_X]; simp only [map_mul]; ring
    rw [hfactor]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
    -- First factor (j = 0) is Spoly L m1 q t!
    have hj0 : (∑ r ∈ Finset.range (partMult mu (0 + 1) + 1), Fterm ⟨0, by omega⟩ r) = Spoly L m1 q t := by
      unfold Spoly
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [Fterm]; rw [if_pos rfl, hell_eq]
    -- Product over j ≠ 0 telescopes via Lemma 6.7 (qBinom_prod_inv)!
    have hjrest :
        (∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
          ∑ r ∈ Finset.range (partMult mu (j.val + 1) + 1), Fterm j r) =
        (1 + Polynomial.X) * ∏ j ∈ Finset.Ico 1 L, (1 + Polynomial.C (q ^ (-(j : ℤ))) * Polynomial.X) := by
      have h1 : (∏ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
            ∑ r ∈ Finset.range (partMult mu (j.val + 1) + 1), Fterm j r) =
          ∏ v ∈ Finset.Icc 2 d,
            ∏ i ∈ Finset.Ico (partGe mu (v + 1)) (partGe mu v), (1 + Polynomial.C (q ^ (-(i : ℤ))) * Polynomial.X) := by
        refine Finset.prod_bij (fun j _ => j.val + 1) ?_ (fun _ _ _ _ h => Fin.ext (by omega)) ?_ ?_
        · intro j hj
          have hj0 : j.val ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          exact Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
        · intro v hv; rw [Finset.mem_Icc] at hv
          exact ⟨⟨v - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
            have := congrArg Fin.val h; simp at this; omega, Finset.mem_univ _⟩, by dsimp only; omega⟩
        · intro j hj
          have hsum_j : ∑ r ∈ Finset.range (partMult mu (j.val + 1) + 1), Fterm j r =
              ∑ r ∈ Finset.range (partMult mu (j.val + 1) + 1),
                Polynomial.C (qBinomK (partMult mu (j.val + 1)) r q *
                  q ^ (((r * (r + 1) / 2 : ℕ) : ℤ) - (r : ℤ) * (partGe mu (j.val + 1) : ℤ))) *
                Polynomial.X ^ r :=
            Finset.sum_congr rfl fun r _ => by dsimp only [Fterm]; rw [if_neg (Finset.mem_erase.mp hj).1]
          rw [hsum_j]
          have hge := partGe_eq_partGe_add_partMult mu (j.val + 1)
          rw [show j.val + 1 + 1 = j.val + 2 by omega] at hge
          have hle : partGe mu (j.val + 2) ≤ partGe mu (j.val + 1) := by omega
          have hsub : partGe mu (j.val + 1) - partGe mu (j.val + 2) = partMult mu (j.val + 1) := by omega
          rw [qBinom_prod_inv hle q hq, hsub]
          refine Finset.sum_congr rfl fun r _ => by congr 2; ring
      -- Telescope prod_{v=2}^d prod_{i ∈ Ico (partGe mu (v+1)) (partGe mu v)} = prod_{i ∈ Ico (partGe mu (d+1)) (partGe mu 2)}!
      have htele : ∀ k : ℕ, 1 ≤ k → k ≤ d →
          ∏ v ∈ Finset.Icc 2 k,
            ∏ i ∈ Finset.Ico (partGe mu (v + 1)) (partGe mu v), (1 + Polynomial.C (q ^ (-(i : ℤ))) * Polynomial.X) =
          ∏ i ∈ Finset.Ico (partGe mu (k + 1)) (partGe mu 2), (1 + Polynomial.C (q ^ (-(i : ℤ))) * Polynomial.X) := by
        intro k hk1 hkd
        induction k with
        | zero => omega
        | succ k ih =>
          cases k with
          | zero => simp
          | succ k =>
            have hIcc : Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.prod_insert (by simp), ih (by omega) (by omega), mul_comm]
            have hle1 : partGe mu (k + 3) ≤ partGe mu (k + 2) := partGe_antitone mu (by omega)
            have hle2 : partGe mu (k + 2) ≤ partGe mu 2 := partGe_antitone mu (by omega)
            have heq2 : k + 1 + 1 = k + 2 := by omega
            have heq3 : k + 2 + 1 = k + 3 := by omega
            rw [heq2, heq3]
            rw [← Finset.prod_union]
            · refine Finset.prod_congr ?_ fun _ _ => rfl
              ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
            · rw [Finset.disjoint_left]; intro x h1 h2
              rw [Finset.mem_Ico] at h1 h2; omega
      rw [h1, htele d (by omega) le_rfl]
      have htop0 : partGe mu (d + 1) = 0 := by
        unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact not_le.mpr (mu i).isLt
      rw [htop0, ← Finset.mul_prod_erase (Finset.Ico 0 L) _ (Finset.mem_Ico.mpr ⟨le_rfl, hL⟩)]
      congr 1
      · simp
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
    rw [hj0, hjrest]; ring
  -- Combine Part A, Part B, and Proposition 6.11 (F_S_identity)!
  rw [hRpoly_eq, hLpoly_eq]
  have hFS := F_S_identity hL m1 q t hq
  have hC : Polynomial.C (q ^ partN mu * qPochInv (q ^ (-1 : ℤ) * t) q (L - 1)) =
      Polynomial.C (q ^ partN mu) * Polynomial.C (qPochInv (q ^ (-1 : ℤ) * t) q (L - 1)) := map_mul _ _ _
  rw [hC]
  linear_combination -Polynomial.C (q ^ partN mu) * (1 + Polynomial.X) * hFS

-- Helper: singleColPart d m is in partsM d m, and its only vertStrip predecessor in partsM d (m-r) is singleColPart d (m-r)
private lemma singleCol_vertStrip_pred {d m r : ℕ} (hmd : m ≤ d) (hrm : r ≤ m) :
    (partsM d (m - r)).filter (fun nu => isVertStrip nu (singleColPart d m)) =
      {singleColPart d (m - r)} := by
  have hval : ∀ (a : ℕ), a ≤ d → ∀ i : Fin (d + 1), (singleColPart d a i).val = if i.val < a then 1 else 0 := by
    intro a ha i; dsimp only [singleColPart]
    split_ifs with hi
    · have hd1 : 1 ≤ d := by omega
      simp [Nat.min_eq_left hd1]
    · rfl
  ext nu
  simp only [Finset.mem_filter, partsM, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hant, hsum⟩, hvs⟩
    have hle1 : ∀ i : Fin (d + 1), (nu i).val ≤ 1 := fun i => by
      have h1 : (singleColPart d m i).val = (nu i).val ∨ (singleColPart d m i).val = (nu i).val + 1 := hvs i
      rw [hval m hmd i] at h1
      by_cases hi : i.val < m
      · rw [if_pos hi] at h1; omega
      · rw [if_neg hi] at h1; omega
    have hge1 : partGe nu 1 = m - r := by
      rw [← hsum]
      have : ∑ i : Fin (d + 1), (nu i).val = ∑ i : Fin (d + 1), if 1 ≤ (nu i).val then 1 else 0 :=
        Finset.sum_congr rfl fun i _ => by have := hle1 i; split_ifs <;> omega
      rw [this, Finset.sum_boole, Nat.cast_id]; rfl
    funext i; apply Fin.ext
    rw [hval (m - r) (by omega) i]
    have hiff := partGe_iff_lt hant 1 i
    rw [hge1] at hiff
    split_ifs with hi
    · have h1 := hiff.mpr hi; have h2 := hle1 i; omega
    · have h1 : ¬ 1 ≤ (nu i).val := fun h => hi (hiff.mp h)
      omega
  · rintro rfl
    refine ⟨⟨fun i j hij => ?_, ?_⟩, fun i => ?_⟩
    · change (singleColPart d (m - r) j).val ≤ (singleColPart d (m - r) i).val
      rw [hval (m - r) (by omega) i, hval (m - r) (by omega) j]; split_ifs <;> omega
    · simp_rw [hval (m - r) (by omega)]
      rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (Finset.card_range (m - r))
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro k hk; exact ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
    · rw [hval m hmd i, hval (m - r) (by omega) i]; split_ifs <;> omega

private lemma singleCol_psiPrime_bRowK {K : Type*} [Field K] {d m r : ℕ}
    (hmd : m ≤ d) (hrm : r ≤ m) (q t : K) :
    psiPrime (singleColPart d m) (singleColPart d (m - r)) q = qBinomK m r q ∧
    bRowK (singleColPart d (m - r)) q t = gammaK (m - r) q t := by
  have hval : ∀ (a : ℕ), a ≤ d → ∀ i : Fin (d + 1), (singleColPart d a i).val = if i.val < a then 1 else 0 := by
    intro a ha i; dsimp only [singleColPart]
    split_ifs with hi
    · have hd1 : 1 ≤ d := by omega
      simp [Nat.min_eq_left hd1]
    · rfl
  have hge1 : ∀ (a : ℕ), a ≤ d → partGe (singleColPart d a) 1 = a := by
    intro a ha; unfold partGe
    refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (Finset.card_range a)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval a ha i] at hi
      exact Finset.mem_range.mpr (by split_ifs at hi with h <;> [exact h; omega])
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval a ha]; simp [hk]⟩, rfl⟩
  have hge2 : ∀ (a : ℕ), a ≤ d → ∀ v : ℕ, 2 ≤ v → partGe (singleColPart d a) v = 0 := by
    intro a ha v hv; unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rw [hval a ha i]; split_ifs <;> omega
  constructor
  · unfold psiPrime
    rw [← Finset.mul_prod_erase (Finset.Icc 1 (d + 1)) _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    have hrest : (∏ v ∈ (Finset.Icc 1 (d + 1)).erase 1,
        qBinomK (partMult (singleColPart d m) v)
          (partGe (singleColPart d m) v - partGe (singleColPart d (m - r)) v) q) = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      have hv2 : 2 ≤ v := by
        have h1 := Finset.mem_erase.mp hv
        have h2 := Finset.mem_Icc.mp h1.2
        omega
      rw [hge2 m hmd v hv2, Nat.zero_sub, qBinomK_zero_right]
    have hm1 : partMult (singleColPart d m) 1 = m := by
      have := partGe_eq_partGe_add_partMult (singleColPart d m) 1
      rw [hge1 m hmd, hge2 m hmd 2 le_rfl] at this; omega
    rw [hrest, mul_one, hm1, hge1 m hmd, hge1 (m - r) (by omega), show m - (m - r) = r by omega]
  · unfold bRowK
    have hlen : partLen (singleColPart d (m - r)) = m - r := hge1 (m - r) (by omega)
    have hN : partN (singleColPart d (m - r)) = (m - r) * (m - r - 1) / 2 := by
      unfold partN
      rw [← Finset.sum_range_id (m - r)]
      have hfilt : ∑ i : Fin (d + 1), i.val * (singleColPart d (m - r) i).val =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val < m - r), i.val := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by rw [hval (m - r) (by omega) i]; split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ (fun _ _ => rfl)
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    rw [hlen, hN, Nat.sub_self, pow_zero, one_mul]

private lemma eq_singleCol_of_partGe2_zero {d m : ℕ} (_hmd : m ≤ d)
    {mu : Fin (d + 1) → Fin (d + 1)} (hmu : mu ∈ partsM d m) (h0 : partGe mu 2 = 0) :
    mu = singleColPart d m := by
  have hant : Antitone mu := (Finset.mem_filter.mp hmu).2.1
  have hsum : (∑ i, (mu i).val) = m := (Finset.mem_filter.mp hmu).2.2
  have hle1 : ∀ i : Fin (d + 1), (mu i).val ≤ 1 := fun i => by
    by_contra hgt
    have : 0 < partGe mu 2 := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    omega
  have hge1 : partGe mu 1 = m := by
    rw [← hsum]
    have : ∑ i : Fin (d + 1), (mu i).val = ∑ i : Fin (d + 1), if 1 ≤ (mu i).val then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by have := hle1 i; split_ifs <;> omega
    rw [this, Finset.sum_boole, Nat.cast_id]; rfl
  funext i; apply Fin.ext
  dsimp only [singleColPart]
  have hiff := partGe_iff_lt hant 1 i
  rw [hge1] at hiff
  split_ifs with hi
  · have h1 := hiff.mpr hi; have h2 := hle1 i; simp [Nat.min_eq_left (by omega : 1 ≤ d)]; omega
  · have h1 : ¬ 1 ≤ (mu i).val := fun h => hi (hiff.mp h)
    simp only [Fin.val_zero]; omega

-- Theorem 5.1: Single-row transition formula P_{(m)}(t) = sum_{mu ⊢ m} bRowK mu q t * P_mu(q)
private theorem hlP_singleRow_expansion {K : Type*} [Field K] {d : ℕ}
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (q t : K) (hq : q ≠ 0) (ht1 : t ≠ 1)
    (hfact_t : ∀ r ≤ d + 1, qFactK r t ≠ 0) (hfact_q : ∀ r ≤ d + 1, qFactK r q ≠ 0) :
    ∀ m : ℕ, 1 ≤ m → m ≤ d →
      hlP y (singleRowPart d m) t = ∑ mu ∈ partsM d m, bRowK mu q t * hlP y mu q := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm1 hmd
    have hrec := hlP_singleRow_recursion hm1 hmd y hy hy0 t ht1 (hfact_t d (by omega))
    -- Separate r = 0 from r ∈ Ico 1 m in hrec!
    have hsplit : ∑ r ∈ Finset.range m, (-1 : K) ^ r * hlP y (singleRowPart d (m - r)) t * elemSymm r y =
        hlP y (singleRowPart d m) t +
        ∑ r ∈ Finset.Ico 1 m, (-1 : K) ^ r * hlP y (singleRowPart d (m - r)) t * elemSymm r y := by
      rw [← Finset.add_sum_erase (Finset.range m) _ (Finset.mem_range.mpr hm1)]
      congr 1
      · simp [elemSymm]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit] at hrec
    -- Substitute IH and Pieri into the r ∈ Ico 1 m sum!
    have htail :
        ∑ r ∈ Finset.Ico 1 m, (-1 : K) ^ r * hlP y (singleRowPart d (m - r)) t * elemSymm r y =
        ∑ mu ∈ partsM d m,
          (∑ r ∈ Finset.Ico 1 m, (-1 : K) ^ r *
            ∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
              psiPrime mu nu q * bRowK nu q t) * hlP y mu q := by
      have hterm : ∀ r ∈ Finset.Ico 1 m,
          (-1 : K) ^ r * hlP y (singleRowPart d (m - r)) t * elemSymm r y =
          ∑ mu ∈ partsM d m,
            ((-1 : K) ^ r *
              ∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
                psiPrime mu nu q * bRowK nu q t) * hlP y mu q := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hrm : r < m := (Finset.mem_Ico.mp hr).2
        rw [ih (m - r) (by omega) (by omega) (by omega), Finset.mul_sum, Finset.sum_mul]
        have hpieri_step : ∀ nu ∈ partsM d (m - r),
            (-1 : K) ^ r * (bRowK nu q t * hlP y nu q) * elemSymm r y =
            ∑ mu ∈ (partsM d m).filter (isVertStrip nu),
              (-1 : K) ^ r * (psiPrime mu nu q * bRowK nu q t) * hlP y mu q := by
          intro nu hnu
          have hp := hlP_mul_elemSymm (a := m - r) (m := r) (by omega) y hy q hfact_q hnu
          rw [show m - r + r = m by omega] at hp
          calc (-1 : K) ^ r * (bRowK nu q t * hlP y nu q) * elemSymm r y
              = (-1 : K) ^ r * bRowK nu q t * (hlP y nu q * elemSymm r y) := by ring
            _ = (-1 : K) ^ r * bRowK nu q t *
                ∑ mu ∈ (partsM d m).filter (isVertStrip nu), psiPrime mu nu q * hlP y mu q := by rw [hp]
            _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun mu _ => by ring
        rw [Finset.sum_congr rfl hpieri_step]
        -- Swap sums over nu ∈ partsM d (m - r) and mu ∈ partsM d m!
        have hswap : ∑ nu ∈ partsM d (m - r),
              ∑ mu ∈ (partsM d m).filter (isVertStrip nu),
                (-1 : K) ^ r * (psiPrime mu nu q * bRowK nu q t) * hlP y mu q =
            ∑ mu ∈ partsM d m,
              ∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
                (-1 : K) ^ r * (psiPrime mu nu q * bRowK nu q t) * hlP y mu q := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
        rw [hswap]
        refine Finset.sum_congr rfl fun mu _ => by rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun mu _ => by rw [Finset.sum_mul]
    -- Also write elemSymm m y = hlP y (singleColPart d m) q
    have hcol_mem : singleColPart d m ∈ partsM d m := by
      have := singleCol_vertStrip_pred (r := 0) hmd (Nat.zero_le m)
      have hmem : singleColPart d m ∈ (partsM d (m - 0)).filter (fun nu => isVertStrip nu (singleColPart d m)) := by
        rw [this]; exact Finset.mem_singleton_self _
      simpa using (Finset.mem_filter.mp hmem).1
    have hcol_eq : (-1 : K) ^ (m - 1) * (∑ k ∈ Finset.range m, t ^ k) * elemSymm m y =
        ∑ mu ∈ partsM d m,
          (if mu = singleColPart d m then (-1 : K) ^ (m - 1) * (∑ k ∈ Finset.range m, t ^ k) else 0) *
          hlP y mu q := by
      rw [← hlP_singleCol hmd y hy hy0 q hfact_q]
      rw [Finset.sum_eq_single (singleColPart d m)]
      · simp
      · intro mu _ hne; simp [hne]
      · intro h; exact absurd hcol_mem h
    -- Combine: hlP y (singleRowPart d m) t = sum_{mu ∈ partsM d m} coeff(mu) * hlP y mu q!
    have hdiff : hlP y (singleRowPart d m) t =
        ∑ mu ∈ partsM d m,
          ((if mu = singleColPart d m then (-1 : K) ^ (m - 1) * (∑ k ∈ Finset.range m, t ^ k) else 0) -
            ∑ r ∈ Finset.Ico 1 m, (-1 : K) ^ r *
              ∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
                psiPrime mu nu q * bRowK nu q t) * hlP y mu q := by
      have := eq_sub_of_add_eq hrec
      rw [this, hcol_eq, htail, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun mu _ => by ring
    rw [hdiff]
    refine Finset.sum_congr rfl fun mu hmu => ?_
    congr 1
    -- Verify the scalar identity for mu = singleColPart d m and mu ≠ singleColPart d m!
    by_cases hL : partGe mu 2 = 0
    · have hmu_col : mu = singleColPart d m := eq_singleCol_of_partGe2_zero hmd hmu hL
      subst hmu_col
      rw [if_pos rfl]
      have halt := CnkK_alt_sum hm1 q t
      have hsplit_alt : ∑ k ∈ Finset.range m, (-1 : K) ^ k * (gammaK (m - k) q t * qBinomK m k q) =
          gammaK m q t + ∑ k ∈ Finset.Ico 1 m, (-1 : K) ^ k * (gammaK (m - k) q t * qBinomK m k q) := by
        rw [← Finset.add_sum_erase (Finset.range m) _ (Finset.mem_range.mpr hm1)]
        congr 1
        · simp [qBinomK_zero_right]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      have hsum_col : ∑ r ∈ Finset.Ico 1 m, (-1 : K) ^ r *
            ∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu (singleColPart d m)),
              psiPrime (singleColPart d m) nu q * bRowK nu q t =
          ∑ k ∈ Finset.Ico 1 m, (-1 : K) ^ k * (gammaK (m - k) q t * qBinomK m k q) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := le_of_lt (Finset.mem_Ico.mp hr).2
        rw [singleCol_vertStrip_pred hmd hrm, Finset.sum_singleton]
        obtain ⟨hp, hb⟩ := singleCol_psiPrime_bRowK hmd hrm q t
        rw [hp, hb]; ring
      have hb0 := (singleCol_psiPrime_bRowK (r := 0) hmd (Nat.zero_le m) q t).2
      rw [Nat.sub_zero] at hb0
      rw [hsum_col, hb0]
      linear_combination -halt + hsplit_alt
    · have hL1 : 1 ≤ partGe mu 2 := Nat.pos_of_ne_zero hL
      have hne_col : mu ≠ singleColPart d m := by
        intro heq; subst heq
        have h0 : partGe (singleColPart d m) 2 = 0 := by
          unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; dsimp only [singleColPart]; split_ifs <;> simp
        omega
      rw [if_neg hne_col, zero_sub]
      have hRL := congrArg (Polynomial.eval (-1 : K)) (Rpoly_eq_Lpoly hm1 hmd hmu hL1 q t hq)
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        add_neg_cancel, zero_mul, Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_pow] at hRL
      have hsplit_r : ∑ r ∈ Finset.range m,
            (∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
              psiPrime mu nu q * bRowK nu q t) * (-1 : K) ^ r =
          bRowK mu q t +
          ∑ r ∈ Finset.Ico 1 m, (-1 : K) ^ r *
            ∑ nu ∈ (partsM d (m - r)).filter (fun nu => isVertStrip nu mu),
              psiPrime mu nu q * bRowK nu q t := by
        rw [← Finset.add_sum_erase (Finset.range m) _ (Finset.mem_range.mpr hm1)]
        congr 1
        · rw [Nat.sub_zero, pow_zero, mul_one]
          have hf0 : (partsM d m).filter (fun nu => isVertStrip nu mu) = {mu} := by
            ext nu; simp only [Finset.mem_filter, partsM, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hsum_nu⟩, hvs⟩
              have hsum_mu := (Finset.mem_filter.mp hmu).2.2
              have hle : ∀ i, (nu i).val ≤ (mu i).val := fun i => by rcases hvs i with h | h <;> omega
              funext i; apply Fin.ext
              by_contra hne
              have hlt : (nu i).val < (mu i).val := by have := hle i; omega
              have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
              omega
            · rintro rfl; exact ⟨(Finset.mem_filter.mp hmu).2, fun _ => Or.inl rfl⟩
          rw [hf0, Finset.sum_singleton]
          have hpsi_self : psiPrime mu mu q = 1 := by
            unfold psiPrime; refine Finset.prod_eq_one fun r _ => by simp [qBinomK_zero_right]
          rw [hpsi_self, one_mul]
        · refine Finset.sum_congr ?_ fun r _ => mul_comm _ _
          ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hsplit_r] at hRL
      linear_combination -hRL

-- Theorem 6.1: Hook transition formula for all 0 ≤ k ≤ d - 2!
private theorem hlP_hook_expansion {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (q t : K) (hq : q ≠ 0) (ht1 : t ≠ 1)
    (hfact_t : ∀ r ≤ d + 1, qFactK r t ≠ 0) (hfact_q : ∀ r ≤ d + 1, qFactK r q ≠ 0) :
    ∀ k : ℕ, k + 2 ≤ d →
      hlP y (hookPart d k) t = ∑ mu ∈ partsM d d, bHookK d k mu q t * hlP y mu q := by
  intro k
  induction k with
  | zero =>
    intro _
    have hhook0 : hookPart d 0 = singleRowPart d d := by
      funext i; apply Fin.ext
      dsimp only [hookPart, singleRowPart]
      by_cases hi : i = 0
      · subst hi; simp
      · have : ¬ i.val ≤ 0 := fun h => hi (Fin.ext (by simp only [Fin.val_zero]; omega))
        simp [hi, this]
    rw [hhook0, hlP_singleRow_expansion y hy hy0 q t hq ht1 hfact_t hfact_q d (by omega) le_rfl]
    refine Finset.sum_congr rfl fun mu hmu => ?_
    congr 1
    by_cases hL : partGe mu 2 = 0
    · have hmu_col := eq_singleCol_of_partGe2_zero le_rfl hmu hL
      unfold bHookK; rw [if_pos hL, hmu_col]
      have hb0 := (singleCol_psiPrime_bRowK (r := 0) (d := d) (m := d) le_rfl (Nat.zero_le d) q t).2
      rw [Nat.sub_zero] at hb0
      rw [hb0]; simp [CnkK, qBinomK_self]
    · have hL1 : 1 ≤ partGe mu 2 := Nat.pos_of_ne_zero hL
      have hRL0 := congrArg (fun P => P.coeff 0) (Rpoly_eq_Lpoly (by omega) le_rfl hmu hL1 q t hq)
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hRL0
      have hr0 : (∑ r ∈ Finset.range d,
          if 0 = r then ∑ nu ∈ (partsM d (d - r)).filter (fun nu => isVertStrip nu mu),
            psiPrime mu nu q * bRowK nu q t else 0) = bRowK mu q t := by
        rw [Finset.sum_eq_single 0]
        · rw [if_pos rfl, Nat.sub_zero]
          have hf0 : (partsM d d).filter (fun nu => isVertStrip nu mu) = {mu} := by
            ext nu; simp only [Finset.mem_filter, partsM, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hsum_nu⟩, hvs⟩
              have hsum_mu := (Finset.mem_filter.mp hmu).2.2
              have hle : ∀ i, (nu i).val ≤ (mu i).val := fun i => by rcases hvs i with h | h <;> omega
              funext i; apply Fin.ext
              by_contra hne
              have hlt : (nu i).val < (mu i).val := by have := hle i; omega
              have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
              omega
            · rintro rfl; exact ⟨(Finset.mem_filter.mp hmu).2, fun _ => Or.inl rfl⟩
          rw [hf0, Finset.sum_singleton]
          have hpsi_self : psiPrime mu mu q = 1 := by
            unfold psiPrime; refine Finset.prod_eq_one fun r _ => by simp [qBinomK_zero_right]
          rw [hpsi_self, one_mul]
        · intro r _ hr0; rw [if_neg hr0.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have hl0 : ((1 + Polynomial.X) * ∑ k ∈ Finset.range d,
          Polynomial.C (bHookK d k mu q t) * Polynomial.X ^ k).coeff 0 = bHookK d 0 mu q t := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero,
          Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro r _ hr0; rw [if_neg hr0.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hr0, hl0] at hRL0
      exact hRL0
  | succ k ih =>
    intro hk2
    have hpieri := hlP_hook_pieri (k := k + 1) (by omega) hk2 y hy t hfact_t
    rw [Nat.add_sub_cancel] at hpieri
    have hstep_eq : hlP y (hookPart d (k + 1)) t =
        hlP y (singleRowPart d (d - (k + 1))) t * elemSymm (k + 1) y - hlP y (hookPart d k) t :=
      eq_sub_of_add_eq hpieri.symm
    rw [hstep_eq, ih (by omega),
      hlP_singleRow_expansion y hy hy0 q t hq ht1 hfact_t hfact_q (d - (k + 1)) (by omega) (by omega),
      Finset.sum_mul]
    have hexp_pieri : ∑ nu ∈ partsM d (d - (k + 1)), bRowK nu q t * hlP y nu q * elemSymm (k + 1) y =
        ∑ mu ∈ partsM d d,
          (∑ nu ∈ (partsM d (d - (k + 1))).filter (fun nu => isVertStrip nu mu),
            psiPrime mu nu q * bRowK nu q t) * hlP y mu q := by
      have hterm : ∀ nu ∈ partsM d (d - (k + 1)),
          bRowK nu q t * hlP y nu q * elemSymm (k + 1) y =
          ∑ mu ∈ (partsM d d).filter (isVertStrip nu),
            (psiPrime mu nu q * bRowK nu q t) * hlP y mu q := by
        intro nu hnu
        have hp := hlP_mul_elemSymm (a := d - (k + 1)) (m := k + 1) (by omega) y hy q hfact_q hnu
        rw [show d - (k + 1) + (k + 1) = d by omega] at hp
        rw [mul_assoc, hp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mu _ => by ring
      rw [Finset.sum_congr rfl hterm]
      have hswap : ∑ nu ∈ partsM d (d - (k + 1)),
            ∑ mu ∈ (partsM d d).filter (isVertStrip nu),
              (psiPrime mu nu q * bRowK nu q t) * hlP y mu q =
          ∑ mu ∈ partsM d d,
            ∑ nu ∈ (partsM d (d - (k + 1))).filter (fun nu => isVertStrip nu mu),
              (psiPrime mu nu q * bRowK nu q t) * hlP y mu q := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      rw [hswap]
      refine Finset.sum_congr rfl fun mu _ => by rw [Finset.sum_mul]
    rw [hexp_pieri, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun mu hmu => ?_
    rw [← sub_mul]
    congr 1
    by_cases hL : partGe mu 2 = 0
    · have hmu_col := eq_singleCol_of_partGe2_zero le_rfl hmu hL
      subst hmu_col
      rw [singleCol_vertStrip_pred le_rfl (by omega), Finset.sum_singleton]
      obtain ⟨hp, hb⟩ := singleCol_psiPrime_bRowK (d := d) (m := d) (r := k + 1) le_rfl (by omega) q t
      rw [hp, hb]
      unfold bHookK
      rw [if_pos hL, if_pos hL]
      have hCrec := CnkK_recurrence (n := d) (k := k + 1) (by omega) (by omega) q t
      rw [Nat.add_sub_cancel] at hCrec
      linear_combination -hCrec
    · have hL1 : 1 ≤ partGe mu 2 := Nat.pos_of_ne_zero hL
      have hRLk := congrArg (fun P => P.coeff (k + 1)) (Rpoly_eq_Lpoly (by omega) le_rfl hmu hL1 q t hq)
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hRLk
      have hrk : (∑ r ∈ Finset.range d,
          if k + 1 = r then ∑ nu ∈ (partsM d (d - r)).filter (fun nu => isVertStrip nu mu),
            psiPrime mu nu q * bRowK nu q t else 0) =
          ∑ nu ∈ (partsM d (d - (k + 1))).filter (fun nu => isVertStrip nu mu),
            psiPrime mu nu q * bRowK nu q t := by
        rw [Finset.sum_eq_single (k + 1)]
        · simp
        · intro r _ hr; rw [if_neg hr.symm]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      have hlk : ((1 + Polynomial.X) * ∑ j ∈ Finset.range d,
          Polynomial.C (bHookK d j mu q t) * Polynomial.X ^ j).coeff (k + 1) =
          bHookK d (k + 1) mu q t + bHookK d k mu q t := by
        rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
          Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
        simp_rw [Polynomial.coeff_C_mul_X_pow]
        congr 1
        · rw [Finset.sum_eq_single (k + 1)]
          · simp
          · intro j _ hj; rw [if_neg hj.symm]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hj; rw [if_neg hj.symm]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hrk, hlk] at hRLk
      linear_combination hRLk

/-! ### Section 6: Positivity of `bHookPoly`, Specialization to `FractionRing`, and `OMA.solution` -/

private lemma polyNonneg_bHookPoly {d : ℕ} (m k : ℕ) (mu : Fin (d + 1) → Fin (d + 1)) :
    PolyNonneg (bHookPoly m k mu) := by
  unfold bHookPoly
  split_ifs with h0
  · exact polyNonneg_CnkPoly m k
  · refine polyNonneg_sum _ _ fun α hα => polyNonneg_sum _ _ fun β _ => ?_
    split_ifs
    · have hαL : α < partGe mu 2 := Finset.mem_range.mp hα
      refine polyNonneg_mul (polyNonneg_mul (polyNonneg_mul (polyNonneg_mul ?_ ?_) ?_) ?_) ?_
      · exact polyNonneg_pow polyNonneg_X_add_one _
      · exact polyNonneg_prod _ _ fun j _ => polyNonneg_X_add_one_pow_sub_X (by omega)
      · exact polyNonneg_prod _ _ fun j _ => polyNonneg_X_add_one_pow_sub_X (by omega)
      · exact polyNonneg_comp (polyNonneg_qBinom _ _) polyNonneg_X_add_one
      · exact polyNonneg_comp (polyNonneg_qBinom _ _) polyNonneg_X_add_one
    · exact polyNonneg_zero

private lemma eval₂_bHookPoly {K : Type*} [Field K] {d : ℕ} (m k : ℕ)
    (mu : Fin (d + 1) → Fin (d + 1)) (t : K) :
    (bHookPoly m k mu).eval₂ (Int.castRingHom K) t = bHookK m k mu (t + 1) t := by
  have hcomp_q : ∀ a b : ℕ,
      ((qBinom a b).comp (Polynomial.X + 1)).eval₂ (Int.castRingHom K) t = qBinomK a b (t + 1) := by
    intro a b
    rw [Polynomial.eval₂_comp]
    simp [qBinomK]
  unfold bHookPoly bHookK
  split_ifs with h0
  · unfold CnkPoly CnkK gammaK
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd, Polynomial.eval₂_finsetSum,
      Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X,
      Polynomial.eval₂_one, hcomp_q]
  · simp only [Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun α _ => ?_
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs
    · simp only [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd, Polynomial.eval₂_sub,
        Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one, hcomp_q]
    · simp

private lemma hook_shape_eq_hookPart {d : ℕ} {lambda : Fin (d + 1) → Fin (d + 1)}
    (hlam : lambda ∈ partsM d d) (h0 : 2 ≤ (lambda 0).val) (h1 : (lambda 1).val ≤ 1) :
    lambda = hookPart d (d - (lambda 0).val) := by
  have hant : Antitone lambda := (Finset.mem_filter.mp hlam).2.1
  have hsum : (∑ i, (lambda i).val) = d := (Finset.mem_filter.mp hlam).2.2
  have hle_d : (lambda 0).val ≤ d := Nat.lt_succ_iff.mp (lambda 0).isLt
  let k := d - (lambda 0).val
  have hrest : ∀ i : Fin (d + 1), i ≠ 0 → (lambda i).val ≤ 1 := by
    intro i hi
    have h1i : (1 : Fin (d + 1)) ≤ i := by
      change (1 : Fin (d + 1)).val ≤ i.val
      have h1v : (1 : Fin (d + 1)).val = 1 := by
        have : 1 < d + 1 := by omega
        exact Nat.mod_eq_of_lt this
      have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
      omega
    have hle_val : (lambda i).val ≤ (lambda 1).val := hant h1i
    exact hle_val.trans h1
  have htail_sum : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (lambda i).val = k := by
    have := Finset.add_sum_erase Finset.univ (fun i => (lambda i).val) (Finset.mem_univ 0)
    omega
  have hpart1 : partGe lambda 1 = k + 1 := by
    have hset : (Finset.univ.filter fun i : Fin (d + 1) => 1 ≤ (lambda i).val) =
        insert 0 ((Finset.univ.erase 0).filter fun i => 1 ≤ (lambda i).val) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
      by_cases hi : i = 0
      · subst hi; simp; omega
      · simp [hi]
    have htail_card : ((Finset.univ.erase 0).filter fun i : Fin (d + 1) => 1 ≤ (lambda i).val).card = k := by
      rw [← htail_sum]
      have : ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (lambda i).val =
          ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), if 1 ≤ (lambda i).val then 1 else 0 :=
        Finset.sum_congr rfl fun i hi => by have := hrest i (Finset.mem_erase.mp hi).1; split_ifs <;> omega
      rw [this, Finset.sum_boole, Nat.cast_id]
    unfold partGe; rw [hset, Finset.card_insert_of_notMem (by simp), htail_card]
  funext i; apply Fin.ext
  dsimp only [hookPart]
  by_cases hi0 : i = 0
  · subst hi0; simp; omega
  · rw [if_neg hi0]
    have hiff := partGe_iff_lt hant 1 i
    rw [hpart1] at hiff
    split_ifs with hik
    · have ha := hiff.mpr (by omega)
      have hb := hrest i hi0
      simp [Nat.min_eq_left (by omega : 1 ≤ d)]; omega
    · have ha : ¬ 1 ≤ (lambda i).val := fun h => hik (Nat.lt_succ_iff.mp (hiff.mp h))
      simp only [Fin.val_zero]; omega

private lemma main_H1 : OMA.R_arxiv_2610_41155_R1.H1 := by
  intro d hd parts lambda hlam h0 h1
  have hlam' : lambda ∈ partsM d d := hlam
  let k := d - (lambda 0).val
  have hk2 : k + 2 ≤ d := by
    have : (lambda 0).val ≤ d := Nat.lt_succ_iff.mp (lambda 0).isLt
    omega
  have hlam_eq : lambda = hookPart d k := hook_shape_eq_hookPart hlam' h0 h1
  refine ⟨bHookPoly d k, fun mu _ j => polyNonneg_bHookPoly d k mu j, ?_⟩
  refine (OMA.R_arxiv_2610_41155_R1.expansion_iff_int_mvPolynomial d lambda (bHookPoly d k)).mp ?_
  let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
  let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
  let y : Fin (d + 1) → F := fun i =>
    algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
  have hy_inj : Function.Injective y := OMA.R_arxiv_2610_41155_R1.varAt_some_injective (d + 1)
  have hy_ne : ∀ i, y i ≠ 0 := OMA.R_arxiv_2610_41155_R1.varAt_some_ne_zero
  -- Check t ≠ 1, t + 1 ≠ 0, qFactK r t ≠ 0, qFactK r (t + 1) ≠ 0 by evaluating at none ↦ 2!
  have hne_of_eval_pos : ∀ p : MvPolynomial (Option (Fin (d + 1))) ℚ,
      MvPolynomial.eval (fun _ : Option (Fin (d + 1)) => (2 : ℚ)) p ≠ 0 →
      algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F p ≠ 0 := by
    intro p hp h0
    rw [← map_zero (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F)] at h0
    have hp0 := IsFractionRing.injective (MvPolynomial (Option (Fin (d + 1))) ℚ) F h0
    rw [hp0, map_zero] at hp; exact hp rfl
  have ht1 : t ≠ 1 := by
    intro h
    have hsub : algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none - 1) = 0 := by
      rw [map_sub, map_one]; exact sub_eq_zero.mpr h
    exact hne_of_eval_pos (MvPolynomial.X none - 1) (by norm_num) hsub
  have ht_add_ne : t + 1 ≠ 0 := by
    have heq : t + 1 = algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none + 1) := by
      simp [t]
    rw [heq]
    exact hne_of_eval_pos (MvPolynomial.X none + 1) (by norm_num)
  have hqfact_pos : ∀ u_poly : MvPolynomial (Option (Fin (d + 1))) ℚ,
      0 < MvPolynomial.eval (fun _ : Option (Fin (d + 1)) => (2 : ℚ)) u_poly →
      ∀ r : ℕ, qFactK r (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F u_poly) ≠ 0 := by
    intro u_poly hu r
    have hmap : qFactK r (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F u_poly) =
        algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F
          (∏ j ∈ Finset.range r, ∑ i ∈ Finset.range (j + 1), u_poly ^ i) := by
      simp [qFactK]
    rw [hmap]
    refine hne_of_eval_pos _ (ne_of_gt ?_)
    rw [map_prod]
    refine Finset.prod_pos fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_pos (fun i _ => by rw [map_pow]; exact pow_pos hu i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
  have hfact_t : ∀ r ≤ d + 1, qFactK r t ≠ 0 := fun r _ => hqfact_pos (MvPolynomial.X none) (by norm_num) r
  have hfact_q : ∀ r ≤ d + 1, qFactK r (t + 1) ≠ 0 := fun r _ => by
    have heq : t + 1 = algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none + 1) := by simp [t]
    rw [heq]; exact hqfact_pos (MvPolynomial.X none + 1) (by norm_num) r
  have hexp := hlP_hook_expansion (by omega) y hy_inj hy_ne (t + 1) t ht_add_ne ht1 hfact_t hfact_q k hk2
  rw [← hlam_eq] at hexp
  -- Match goal with hexp!
  change hlP y lambda t = ∑ mu ∈ partsM d d, (bHookPoly d k mu).eval₂ (Int.castRingHom F) t * hlP y mu (t + 1)
  rw [hexp]
  refine Finset.sum_congr rfl fun mu _ => by rw [eval₂_bHookPoly]

end Arxiv261041155H1

theorem OMA.solution : OMA.R_arxiv_2610_41155_R1.H1 :=
  Arxiv261041155H1.main_H1
