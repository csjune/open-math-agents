import OMAReductions.R_arxiv_2610_41155_R1

/-!
# Step H2 of `arxiv-2610.41155.R1`: Two-Column Shapes Positivity

Elementary proof of Bhattacharya-Dai-Hou-Tong (arXiv:2610.41155), Theorem 1.3 / Section 7,
for all two-column shapes `lambda = (2^r, 1^s)` with `r >= 2` and `d = 2r + s >= 4`,
using only the vertical-strip Pieri rule, a finite q-telescoping triangular inversion,
and direct polynomial recurrences for q-ballot and pairing positivity.
-/

namespace Arxiv261041155H2

open scoped BigOperators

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
  ∏ j ∈ Finset.range m, ∑ i ∈ Finset.range (j + 1), q ^ i

private def qPoch {K : Type*} [CommRing K] (t : K) (n : ℕ) : K :=
  ∏ i ∈ Finset.range n, (1 - t ^ (i + 1))

private def PolyNonneg (p : Polynomial ℤ) : Prop :=
  ∀ k : ℕ, 0 ≤ p.coeff k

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

private def singleColPart (d m : ℕ) : Fin (d + 1) → Fin (d + 1) :=
  fun i => if i.val < m then ⟨min 1 d, by omega⟩ else 0

private def twoColPart (d r s : ℕ) : Fin (d + 1) → Fin (d + 1) :=
  fun i => if i.val < r then ⟨min 2 d, by omega⟩
    else if i.val < r + s then ⟨min 1 d, by omega⟩ else 0

private def partMult {n : ℕ} (p : Fin n → Fin n) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (p i).val = r).card

private def partGe {n : ℕ} (p : Fin n → Fin n) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun i => r ≤ (p i).val).card

private def isVertStrip {n : ℕ} (nu mu : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, (mu i).val = (nu i).val ∨ (mu i).val = (nu i).val + 1

private instance {n : ℕ} (nu mu : Fin n → Fin n) : Decidable (isVertStrip nu mu) :=
  Fintype.decidableForallFintype

private noncomputable def psiPrime {K : Type*} [CommRing K] {n : ℕ}
    (mu nu : Fin n → Fin n) (u : K) : K :=
  ∏ r ∈ Finset.Icc 1 n, qBinomK (partMult mu r) (partGe mu r - partGe nu r) u

private noncomputable def GtwoColK {K : Type*} [CommRing K] (r s j : ℕ) (t : K) : K :=
  if j ≤ r then
    (-1 : K) ^ (r - j) * t ^ ((r - j + 1) * (r - j) / 2) * qBinomK (s + r - j) (r - j) t
  else 0

private noncomputable def FtwoColK {K : Type*} [CommRing K] (r s j : ℕ) (t : K) : K :=
  GtwoColK r s j t - GtwoColK r s (j + 1) t

private noncomputable def DPoly (N j : ℕ) : Polynomial ℤ :=
  if j = 0 then 1 else qBinom N j - qBinom N (j - 1)

private noncomputable def Cpoly (N j : ℕ) : Polynomial ℤ :=
  if j = 0 then 1 else qBinom N j - Polynomial.X ^ (N + 1 - 2 * j) * qBinom N (j - 1)

private noncomputable def ABpoly : ℕ → ℕ → Polynomial ℤ × Polynomial ℤ
  | 0, _ => (0, 0)
  | _ + 1, 0 => (1, 0)
  | m + 1, j + 1 =>
    if m < j then (0, 0)
    else
      let A := if m = j then 0 else (ABpoly m (j + 1)).1 + (ABpoly m (j + 1)).2
      let prev := ABpoly (m + 1) j
      (A, Polynomial.X ^ (m + j + 1) * prev.1 + prev.2)

private noncomputable def Paux (s m : ℕ) : Polynomial ℤ :=
  qBinom (s + m - 1) (m - 1) * ((Polynomial.X + 1) ^ (s + m) - 1) -
    Polynomial.X ^ m * qBinom (s + m) m

private noncomputable def BpairPoly (r s j : ℕ) : Polynomial ℤ :=
  let N := 2 * r + s
  let m := r - j + 1
  (DPoly N j).comp (Polynomial.X + 1) * qBinom (s + m - 1) (m - 1) -
    Polynomial.X ^ m * (DPoly N (j - 1)).comp (Polynomial.X + 1) * qBinom (s + m) m

private noncomputable def bTwoColPoly (r s : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (r + 1),
    (-1 : Polynomial ℤ) ^ (r - j) * Polynomial.X ^ ((r - j + 1) * (r - j) / 2) *
      (DPoly (2 * r + s) j).comp (Polynomial.X + 1) * qBinom (s + r - j) (r - j)

private noncomputable def bTwoColMap (d r s : ℕ) (mu : Fin (d + 1) → Fin (d + 1)) : Polynomial ℤ :=
  if (mu 0).val ≤ 2 ∧ partGe mu 2 ≤ r then bTwoColPoly (r - partGe mu 2) s else 0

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

/-! ### Section 3: Two-Column Pieri Rule, q-Telescoping Inversion, and Expansion Formula -/

private lemma qInt_ne_zero {m : ℕ} (hm : 1 ≤ m) : qInt m ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval (1 : ℤ)) h0
  simp only [qInt, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Polynomial.eval_zero] at hev
  omega

private lemma qFact_ne_zero (m : ℕ) : qFact m ≠ 0 := by
  unfold qFact
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact qInt_ne_zero (Nat.succ_pos j)

private lemma qInt_mul_qBinom_left {n k : ℕ} (hk : k < n) :
    qInt (n - k) * qBinom n k = qInt n * qBinom (n - 1) k := by
  have h1 := qBinom_mul_qFact (n := n) (k := k) hk.le
  have h2 := qBinom_mul_qFact (n := n - 1) (k := k) (by omega)
  have hf1 : qFact n = qFact (n - 1) * qInt n := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, qFact_succ, show n - 1 + 1 = n by omega]
  have hf2 : qFact (n - k) = qFact (n - 1 - k) * qInt (n - k) := by
    conv_lhs => rw [show n - k = (n - 1 - k) + 1 by omega, qFact_succ, show n - 1 - k + 1 = n - k by omega]
  have hne : qFact k * qFact (n - 1 - k) ≠ 0 := mul_ne_zero (qFact_ne_zero k) (qFact_ne_zero _)
  apply mul_left_cancel₀ hne
  linear_combination h1 - qInt n * h2 - qBinom n k * qFact k * hf2 + hf1

private lemma qInt_mul_qBinom_right {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    qInt k * qBinom n k = qInt n * qBinom (n - 1) (k - 1) := by
  have h1 := qBinom_mul_qFact (n := n) (k := k) hkn
  have h2 := qBinom_mul_qFact (n := n - 1) (k := k - 1) (by omega)
  have hf1 : qFact n = qFact (n - 1) * qInt n := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, qFact_succ, show n - 1 + 1 = n by omega]
  have hf2 : qFact k = qFact (k - 1) * qInt k := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, qFact_succ, show k - 1 + 1 = k by omega]
  have hsub : n - 1 - (k - 1) = n - k := by omega
  rw [hsub] at h2
  have hne : qFact (k - 1) * qFact (n - k) ≠ 0 := mul_ne_zero (qFact_ne_zero _) (qFact_ne_zero _)
  apply mul_left_cancel₀ hne
  linear_combination h1 - qInt n * h2 - qBinom n k * qFact (n - k) * hf2 + hf1

private lemma one_sub_X_mul_qInt (m : ℕ) :
    (1 - Polynomial.X : Polynomial ℤ) * qInt m = 1 - Polynomial.X ^ m := by
  unfold qInt
  have h := geom_sum_mul (Polynomial.X : Polynomial ℤ) m
  linear_combination -h

private lemma one_sub_pow_mul_qBinom_left {n k : ℕ} (hk : k < n) :
    (1 - Polynomial.X ^ (n - k)) * qBinom n k = (1 - Polynomial.X ^ n) * qBinom (n - 1) k := by
  rw [← one_sub_X_mul_qInt (n - k), ← one_sub_X_mul_qInt n, mul_assoc, mul_assoc,
    qInt_mul_qBinom_left hk]

private lemma one_sub_pow_mul_qBinom_right {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (1 - Polynomial.X ^ k) * qBinom n k = (1 - Polynomial.X ^ n) * qBinom (n - 1) (k - 1) := by
  rw [← one_sub_X_mul_qInt k, ← one_sub_X_mul_qInt n, mul_assoc, mul_assoc,
    qInt_mul_qBinom_right hk1 hkn]

private lemma one_sub_pow_mul_qBinomK_left {K : Type*} [CommRing K] {n k : ℕ} (hk : k < n) (t : K) :
    (1 - t ^ (n - k)) * qBinomK n k t = (1 - t ^ n) * qBinomK (n - 1) k t := by
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom K) t) (one_sub_pow_mul_qBinom_left hk)
  simpa [qBinomK] using h

private lemma one_sub_pow_mul_qBinomK_right {K : Type*} [CommRing K] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (t : K) :
    (1 - t ^ k) * qBinomK n k t = (1 - t ^ n) * qBinomK (n - 1) (k - 1) t := by
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom K) t) (one_sub_pow_mul_qBinom_right hk1 hkn)
  simpa [qBinomK] using h

private lemma qPoch_zero {K : Type*} [CommRing K] (t : K) : qPoch t 0 = 1 := by
  simp [qPoch]

private lemma qPoch_succ {K : Type*} [CommRing K] (t : K) (n : ℕ) :
    qPoch t (n + 1) = qPoch t n * (1 - t ^ (n + 1)) := by
  simp [qPoch, Finset.prod_range_succ]

private lemma qPoch_eq_pow_mul_qFactK {K : Type*} [CommRing K] (t : K) (n : ℕ) :
    qPoch t n = (1 - t) ^ n * qFactK n t := by
  induction n with
  | zero => simp [qPoch, qFactK]
  | succ n ih =>
    rw [qPoch_succ, ih]
    have hqf : qFactK (n + 1) t = qFactK n t * ∑ i ∈ Finset.range (n + 1), t ^ i := by
      unfold qFactK; rw [Finset.prod_range_succ]
    rw [hqf]
    have hgeom : (1 - t) * ∑ i ∈ Finset.range (n + 1), t ^ i = 1 - t ^ (n + 1) := by
      have := geom_sum_mul t (n + 1)
      linear_combination -this
    rw [pow_succ]
    linear_combination -(1 - t) ^ n * qFactK n t * hgeom

private lemma qPoch_ne_zero {K : Type*} [Field K] {t : K} {n : ℕ}
    (ht1 : t ≠ 1) (hfact : qFactK n t ≠ 0) : qPoch t n ≠ 0 := by
  rw [qPoch_eq_pow_mul_qFactK]
  exact mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr ht1.symm)) hfact

private lemma one_sub_pow_ne_zero_of_qPoch {K : Type*} [Field K] {t : K} {n i : ℕ}
    (hpoch : qPoch t n ≠ 0) (hi1 : 1 ≤ i) (hin : i ≤ n) : 1 - t ^ i ≠ 0 := by
  unfold qPoch at hpoch
  rw [Finset.prod_ne_zero_iff] at hpoch
  have h := hpoch (i - 1) (Finset.mem_range.mpr (by omega))
  rwa [show i - 1 + 1 = i by omega] at h

private lemma qBinomK_mul_qPoch {K : Type*} [CommRing K] {n k : ℕ} (hk : k ≤ n) (t : K) :
    qBinomK n k t * qPoch t k * qPoch t (n - k) = qPoch t n := by
  rw [qPoch_eq_pow_mul_qFactK t k, qPoch_eq_pow_mul_qFactK t (n - k), qPoch_eq_pow_mul_qFactK t n]
  have hpow : (1 - t) ^ k * (1 - t) ^ (n - k) = (1 - t) ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hf := qBinomK_mul_qFactK hk t
  linear_combination (1 - t) ^ k * (1 - t) ^ (n - k) * hf + qFactK n t * hpow

private lemma qPoch_add_eq_mul_prod {K : Type*} [CommRing K] (t : K) (a b : ℕ) :
    qPoch t (a + b) = qPoch t a * ∏ j ∈ Finset.range b, (1 - t ^ (a + j + 1)) := by
  induction b with
  | zero => simp [qPoch]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, qPoch_succ, ih, Finset.prod_range_succ, mul_assoc]

-- Two-column partition helpers
private lemma twoColPart_val {d r s : ℕ} (hd : 2 ≤ d) (i : Fin (d + 1)) :
    (twoColPart d r s i).val = if i.val < r then 2 else if i.val < r + s then 1 else 0 := by
  dsimp only [twoColPart]
  split_ifs with h1 h2
  · simp [Nat.min_eq_left hd]
  · simp [Nat.min_eq_left (by omega : 1 ≤ d)]
  · rfl

private lemma twoColPart_props {d r s : ℕ} (hd : 2 ≤ d) (hsum : 2 * r + s = d) :
    twoColPart d r s ∈ partsM d d ∧
    (twoColPart d r s 0).val ≤ 2 ∧
    partGe (twoColPart d r s) 2 = r ∧
    partGe (twoColPart d r s) 1 = r + s ∧
    partMult (twoColPart d r s) 2 = r ∧
    partMult (twoColPart d r s) 1 = s ∧
    (∀ v : ℕ, 3 ≤ v → partGe (twoColPart d r s) v = 0) := by
  have hval := twoColPart_val (r := r) (s := s) hd
  have hant : Antitone (twoColPart d r s) := by
    intro i j hij
    change (twoColPart d r s j).val ≤ (twoColPart d r s i).val
    rw [hval i, hval j]
    have hijv : i.val ≤ j.val := hij
    split_ifs <;> omega
  have hge2 : partGe (twoColPart d r s) 2 = r := by
    unfold partGe
    refine Finset.card_bij (t := Finset.range r) (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (Finset.card_range r)
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval i] at hi
      exact Finset.mem_range.mpr (by split_ifs at hi with h1 h2 <;> [exact h1; omega; omega])
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval]; simp [hk]⟩, rfl⟩
  have hge1 : partGe (twoColPart d r s) 1 = r + s := by
    unfold partGe
    refine Finset.card_bij (t := Finset.range (r + s)) (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (Finset.card_range (r + s))
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval i] at hi
      exact Finset.mem_range.mpr (by split_ifs at hi with h1 h2 <;> [omega; exact h2; omega])
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hval]; split_ifs <;> omega⟩, rfl⟩
  have hge3 : ∀ v : ℕ, 3 ≤ v → partGe (twoColPart d r s) v = 0 := by
    intro v hv; unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rw [hval i]; split_ifs <;> omega
  have hm2 : partMult (twoColPart d r s) 2 = r := by
    have := partGe_eq_partGe_add_partMult (twoColPart d r s) 2
    rw [hge2, hge3 3 le_rfl] at this; omega
  have hm1 : partMult (twoColPart d r s) 1 = s := by
    have := partGe_eq_partGe_add_partMult (twoColPart d r s) 1
    rw [hge1, hge2] at this; omega
  have htot : (∑ i : Fin (d + 1), (twoColPart d r s i).val) = d := by
    have hsplit : ∑ i : Fin (d + 1), (twoColPart d r s i).val =
        (∑ i : Fin (d + 1), if 2 ≤ (twoColPart d r s i).val then 1 else 0) +
        (∑ i : Fin (d + 1), if 1 ≤ (twoColPart d r s i).val then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hval i]; split_ifs <;> omega
    rw [hsplit, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
    change partGe (twoColPart d r s) 2 + partGe (twoColPart d r s) 1 = d
    omega
  have h0le : (twoColPart d r s 0).val ≤ 2 := by rw [hval 0]; split_ifs <;> omega
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hant, htot⟩, h0le, hge2, hge1, hm2, hm1, hge3⟩

private lemma twoCol_eq_of_le_two {d : ℕ} (hd : 2 ≤ d)
    {mu : Fin (d + 1) → Fin (d + 1)} (hmu : mu ∈ partsM d d) (h0 : (mu 0).val ≤ 2) :
    2 * partGe mu 2 ≤ d ∧ mu = twoColPart d (partGe mu 2) (d - 2 * partGe mu 2) := by
  have hant : Antitone mu := (Finset.mem_filter.mp hmu).2.1
  have hsum : (∑ i : Fin (d + 1), (mu i).val) = d := (Finset.mem_filter.mp hmu).2.2
  have hle2 : ∀ i : Fin (d + 1), (mu i).val ≤ 2 := fun i =>
    le_trans (hant (Fin.zero_le i)) h0
  have hsplit : ∑ i : Fin (d + 1), (mu i).val = partGe mu 2 + partGe mu 1 := by
    have : ∑ i : Fin (d + 1), (mu i).val =
        (∑ i : Fin (d + 1), if 2 ≤ (mu i).val then 1 else 0) +
        (∑ i : Fin (d + 1), if 1 ≤ (mu i).val then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by have := hle2 i; split_ifs <;> omega
    rw [this, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id]
    rfl
  have h2le1 : partGe mu 2 ≤ partGe mu 1 := partGe_antitone mu (by omega)
  have h2m : 2 * partGe mu 2 ≤ d := by omega
  have hge1 : partGe mu 1 = partGe mu 2 + (d - 2 * partGe mu 2) := by omega
  refine ⟨h2m, ?_⟩
  funext i; apply Fin.ext
  rw [twoColPart_val hd i]
  have hiff2 := partGe_iff_lt hant 2 i
  have hiff1 := partGe_iff_lt hant 1 i
  rw [hge1] at hiff1
  have hi2 := hle2 i
  split_ifs with c1 c2
  · have := hiff2.mpr c1; omega
  · have h1 := hiff1.mpr c2
    have h2 : ¬ 2 ≤ (mu i).val := fun h => c1 (hiff2.mp h)
    omega
  · have h1 : ¬ 1 ≤ (mu i).val := fun h => c2 (hiff1.mp h)
    omega

-- Two-column Pieri rule: e_j * e_{d-j} = sum_{m=0}^j qBinomK (d - 2m) (j - m) u * P_{(2^m, 1^{d-2m})}(u)
private lemma hlP_twoCol_pieri {K : Type*} [Field K] {d j : ℕ} (hd : 2 ≤ d) (hj : 2 * j ≤ d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0) (u : K)
    (hfact : ∀ r ≤ d + 1, qFactK r u ≠ 0) :
    elemSymm j y * elemSymm (d - j) y =
      ∑ m ∈ Finset.range (j + 1),
        qBinomK (d - 2 * m) (j - m) u * hlP y (twoColPart d m (d - 2 * m)) u := by
  have hcol_val : ∀ i : Fin (d + 1), (singleColPart d (d - j) i).val = if i.val < d - j then 1 else 0 := by
    intro i; dsimp only [singleColPart]
    split_ifs with h
    · simp [Nat.min_eq_left (by omega : 1 ≤ d)]
    · rfl
  have hcol_mem : singleColPart d (d - j) ∈ partsM d (d - j) := by
    simp only [partsM, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun a b hab => ?_, ?_⟩
    · change (singleColPart d (d - j) b).val ≤ (singleColPart d (d - j) a).val
      rw [hcol_val a, hcol_val b]; have : a.val ≤ b.val := hab; split_ifs <;> omega
    · simp_rw [hcol_val]; rw [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (t := Finset.range (d - j)) (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (Finset.card_range (d - j))
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  have hcol_ge1 : partGe (singleColPart d (d - j)) 1 = d - j := by
    unfold partGe
    refine Finset.card_bij (t := Finset.range (d - j)) (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ |>.trans (Finset.card_range (d - j))
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcol_val i] at hi
      exact Finset.mem_range.mpr (by split_ifs at hi with h <;> [exact h; omega])
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcol_val]; simp [hk]⟩, rfl⟩
  have hcol_ge2 : ∀ v : ℕ, 2 ≤ v → partGe (singleColPart d (d - j)) v = 0 := by
    intro v hv; unfold partGe; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rw [hcol_val i]; split_ifs <;> omega
  rw [mul_comm, ← hlP_singleCol (by omega) y hy hy0 u hfact,
    hlP_mul_elemSymm (a := d - j) (m := j) (by omega) y hy u hfact hcol_mem]
  have hdj : d - j + j = d := by omega
  rw [hdj]
  symm
  refine Finset.sum_bij (fun m _ => twoColPart d m (d - 2 * m)) ?_ ?_ ?_ ?_
  · intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hprops := twoColPart_props hd (show 2 * m + (d - 2 * m) = d by omega)
    refine Finset.mem_filter.mpr ⟨hprops.1, fun i => ?_⟩
    rw [twoColPart_val hd i, hcol_val i]
    split_ifs <;> omega
  · intro m1 hm1 m2 hm2 heq
    have h1 := (twoColPart_props hd (show 2 * m1 + (d - 2 * m1) = d by have := Finset.mem_range.mp hm1; omega)).2.2.1
    have h2 := (twoColPart_props hd (show 2 * m2 + (d - 2 * m2) = d by have := Finset.mem_range.mp hm2; omega)).2.2.1
    rw [← h1, ← h2, heq]
  · intro mu hmu
    have hmu1 := (Finset.mem_filter.mp hmu).1
    have hvs := (Finset.mem_filter.mp hmu).2
    have h0le : (mu 0).val ≤ 2 := by
      have h0 := hvs 0; rw [hcol_val 0] at h0; split_ifs at h0 <;> rcases h0 with h0 | h0 <;> omega
    have ⟨h2m, hmu_eq⟩ := twoCol_eq_of_le_two hd hmu1 h0le
    have hge1_le := (partGe_le_partGe_of_vertStrip hvs 1).1
    have hge1_mu := (twoColPart_props hd (show 2 * partGe mu 2 + (d - 2 * partGe mu 2) = d by omega)).2.2.2.1
    rw [← hmu_eq] at hge1_mu
    rw [hcol_ge1, hge1_mu] at hge1_le
    refine ⟨partGe mu 2, Finset.mem_range.mpr (by omega), hmu_eq.symm⟩
  · intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hprops := twoColPart_props hd (show 2 * m + (d - 2 * m) = d by omega)
    congr 1
    unfold psiPrime
    rw [← Finset.mul_prod_erase (Finset.Icc 1 (d + 1)) _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    have hrest : (∏ r ∈ (Finset.Icc 1 (d + 1)).erase 1,
        qBinomK (partMult (twoColPart d m (d - 2 * m)) r)
          (partGe (twoColPart d m (d - 2 * m)) r - partGe (singleColPart d (d - j)) r) u) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hr2 : 2 ≤ r := by
        have h1 := Finset.mem_erase.mp hr
        have h2 := Finset.mem_Icc.mp h1.2
        omega
      by_cases hreq : r = 2
      · subst hreq
        rw [hprops.2.2.1, hprops.2.2.2.2.1, hcol_ge2 2 le_rfl, Nat.sub_zero, qBinomK_self]
      · rw [hprops.2.2.2.2.2.2 r (by omega), Nat.zero_sub, qBinomK_zero_right]
    rw [hrest, mul_one, hprops.2.2.2.2.2.1, hprops.2.2.2.1, hcol_ge1,
      show m + (d - 2 * m) - (d - j) = j - m by omega]

-- Core 5-line q-telescoping identity!
private lemma qTelescope_twoCol {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r) (t a : K)
    (htr : 1 - t ^ r ≠ 0) (ha : ∀ m ∈ Finset.Icc 1 (2 * r), 1 - a * t ^ m ≠ 0) :
    ∑ k ∈ Finset.range (r + 1),
      (if k = 0 then (∏ j ∈ Finset.range r, (1 - a * t ^ (j + 1)))⁻¹
       else (-1 : K) ^ k * t ^ (k * (k - 1) / 2) * qBinomK r k t * (1 - a * t ^ (2 * k)) /
              ∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j))) = 0 := by
  let A : ℕ → K := fun k =>
    (-1 : K) ^ k * t ^ ((k + 1) * k / 2) * qBinomK (r - 1) k t /
      ∏ j ∈ Finset.range r, (1 - a * t ^ (k + 1 + j))
  have hprod_ne : ∀ k : ℕ, k ≤ r → (∏ j ∈ Finset.range r, (1 - a * t ^ (k + 1 + j))) ≠ 0 := by
    intro k hk
    rw [Finset.prod_ne_zero_iff]
    intro j hj; exact ha (k + 1 + j) (Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (if k = 0 then (∏ j ∈ Finset.range r, (1 - a * t ^ (j + 1)))⁻¹
       else (-1 : K) ^ k * t ^ (k * (k - 1) / 2) * qBinomK r k t * (1 - a * t ^ (2 * k)) /
              ∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j))) =
      (if k < r then A k else 0) - (if 1 ≤ k then A (k - 1) else 0) := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0
      rw [if_pos rfl, if_pos (by omega : 0 < r), if_neg (by omega : ¬ 1 ≤ 0), sub_zero]
      dsimp only [A]
      simp only [pow_zero, mul_zero, Nat.zero_div, one_mul, qBinomK_zero_right, zero_add, one_div]
      congr 1; refine Finset.prod_congr rfl fun j _ => by rw [add_comm]
    · rw [if_neg hk0, if_pos (by omega : 1 ≤ k)]
      have hden_eq1 : (∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j))) =
          (1 - a * t ^ k) * ∏ j ∈ Finset.range r, (1 - a * t ^ (k + 1 + j)) := by
        rw [Finset.prod_range_succ', add_zero, mul_comm]
        congr 1; refine Finset.prod_congr rfl fun j _ => by rw [show k + (j + 1) = k + 1 + j by omega]
      have hden_eq2 : (∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j))) =
          (∏ j ∈ Finset.range r, (1 - a * t ^ (k - 1 + 1 + j))) * (1 - a * t ^ (k + r)) := by
        rw [Finset.prod_range_succ]
        congr 1; refine Finset.prod_congr rfl fun j _ => by rw [show k + j = k - 1 + 1 + j by omega]
      have hp1 : 1 - a * t ^ k ≠ 0 := ha k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hp2 : 1 - a * t ^ (k + r) ≠ 0 := ha (k + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hd1 : (∏ j ∈ Finset.range r, (1 - a * t ^ (k + 1 + j))) ≠ 0 := hprod_ne k hkr
      have hd2 : (∏ j ∈ Finset.range r, (1 - a * t ^ (k - 1 + 1 + j))) ≠ 0 := hprod_ne (k - 1) (by omega)
      have hsplit : (1 - t ^ r) * (1 - a * t ^ (2 * k)) =
          t ^ k * (1 - t ^ (r - k)) * (1 - a * t ^ k) + (1 - t ^ k) * (1 - a * t ^ (k + r)) := by
        have h1 : t ^ k * t ^ (r - k) = t ^ r := by rw [← pow_add, Nat.add_sub_of_le hkr]
        have h2 : t ^ k * t ^ k = t ^ (2 * k) := by rw [← pow_add, two_mul]
        have h3 : t ^ k * t ^ (k + r) = t ^ (2 * k) * t ^ r := by rw [← pow_add, ← pow_add]; congr 1; omega
        have h5 : t ^ r * t ^ k = t ^ (k + r) := by rw [← pow_add, add_comm]
        linear_combination h1 + a * h2 - a * t ^ k * h1 - a * h5 - a * h3
      have hqR := one_sub_pow_mul_qBinomK_right (by omega : 1 ≤ k) hkr t
      have hsign : (-1 : K) ^ k = -((-1 : K) ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      have htri_prev : (k - 1 + 1) * (k - 1) / 2 = k * (k - 1) / 2 := by rw [show k - 1 + 1 = k by omega]
      apply mul_left_cancel₀ htr
      by_cases hlt : k < r
      · rw [if_pos hlt]
        have hqL := one_sub_pow_mul_qBinomK_left hlt t
        have htri_k : (k + 1) * k / 2 = k * (k - 1) / 2 + k := tri_succ k
        have hpow_k : t ^ ((k + 1) * k / 2) = t ^ (k * (k - 1) / 2) * t ^ k := by
          rw [htri_k, pow_add]
        have hLHS_split :
            (1 - t ^ r) * ((-1 : K) ^ k * t ^ (k * (k - 1) / 2) * qBinomK r k t * (1 - a * t ^ (2 * k)) /
              ∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j))) =
            ((-1 : K) ^ k * t ^ (k * (k - 1) / 2) * t ^ k * ((1 - t ^ (r - k)) * qBinomK r k t) * (1 - a * t ^ k)) /
              ∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j)) +
            ((-1 : K) ^ k * t ^ (k * (k - 1) / 2) * ((1 - t ^ k) * qBinomK r k t) * (1 - a * t ^ (k + r))) /
              ∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j)) := by
          rw [← add_div, ← mul_div_assoc]
          congr 1
          linear_combination (-1 : K) ^ k * t ^ (k * (k - 1) / 2) * qBinomK r k t * hsplit
        rw [hLHS_split, hqL, hqR]
        have hpart1 :
            ((-1 : K) ^ k * t ^ (k * (k - 1) / 2) * t ^ k * ((1 - t ^ r) * qBinomK (r - 1) k t) * (1 - a * t ^ k)) /
              ∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j)) = (1 - t ^ r) * A k := by
          rw [hden_eq1]
          dsimp only [A]
          rw [hpow_k, ← div_div, mul_div_cancel_right₀ _ hp1, ← mul_div_assoc]
          congr 1; ring
        have hpart2 :
            ((-1 : K) ^ k * t ^ (k * (k - 1) / 2) * ((1 - t ^ r) * qBinomK (r - 1) (k - 1) t) * (1 - a * t ^ (k + r))) /
              ∏ j ∈ Finset.range (r + 1), (1 - a * t ^ (k + j)) = -((1 - t ^ r) * A (k - 1)) := by
          rw [hden_eq2]
          dsimp only [A]
          rw [htri_prev, hsign]
          field_simp [hp2, hd2]
        rw [hpart1, hpart2]; ring
      · rw [if_neg hlt, zero_sub]
        have hkeq : k = r := by omega
        subst k
        rw [qBinomK_self, mul_one, hden_eq2]
        dsimp only [A]
        rw [htri_prev, hsign, qBinomK_self, mul_one, two_mul]
        field_simp [hp2, hd2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  have hS1 : (∑ k ∈ Finset.range (r + 1), if k < r then A k else 0) = ∑ k ∈ Finset.range r, A k := by
    rw [Finset.sum_range_succ, if_neg (lt_irrefl r), add_zero]
    exact Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.mp hk)
  have hS2 : (∑ k ∈ Finset.range (r + 1), if 1 ≤ k then A (k - 1) else 0) = ∑ k ∈ Finset.range r, A k := by
    rw [Finset.sum_range_succ', if_neg (by omega), add_zero]
    exact Finset.sum_congr rfl fun k _ => by rw [if_pos (by omega), Nat.add_sub_cancel]
  rw [hS1, hS2, sub_self]

-- Triangular inversion identity: sum_{j=0}^r FtwoColK r s j t * qBinomK (2r+s) j t = delta_{r, 0}
private lemma FtwoColK_inversion {K : Type*} [Field K] (r s : ℕ) (t : K)
    (ht1 : t ≠ 1) (hfact : ∀ m ≤ 2 * r + s, qFactK m t ≠ 0) :
    ∑ j ∈ Finset.range (r + 1), FtwoColK r s j t * qBinomK (2 * r + s) j t =
      if r = 0 then 1 else 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp [FtwoColK, GtwoColK, qBinomK_zero_right]
  · rw [if_neg hr0]
    have hr1 : 1 ≤ r := by omega
    have hpoch_N : qPoch t (2 * r + s) ≠ 0 := qPoch_ne_zero ht1 (hfact (2 * r + s) le_rfl)
    have hpoch_s : qPoch t s ≠ 0 := qPoch_ne_zero ht1 (hfact s (by omega))
    have hpoch_r : qPoch t r ≠ 0 := qPoch_ne_zero ht1 (hfact r (by omega))
    have htr : 1 - t ^ r ≠ 0 := one_sub_pow_ne_zero_of_qPoch hpoch_N hr1 (by omega)
    have ha : ∀ m ∈ Finset.Icc 1 (2 * r), 1 - t ^ s * t ^ m ≠ 0 := by
      intro m hm
      rw [← pow_add]
      exact one_sub_pow_ne_zero_of_qPoch hpoch_N (by rw [Finset.mem_Icc] at hm; omega)
        (by rw [Finset.mem_Icc] at hm; omega)
    -- Reindex k = r - j via sum_range_reflect!
    rw [← Finset.sum_range_reflect (fun j => FtwoColK r s j t * qBinomK (2 * r + s) j t) (r + 1)]
    have hmatch : ∀ k ∈ Finset.range (r + 1),
        FtwoColK r s (r + 1 - 1 - k) t * qBinomK (2 * r + s) (r + 1 - 1 - k) t =
        (qPoch t (2 * r + s) / (qPoch t s * qPoch t r)) *
          (if k = 0 then (∏ j ∈ Finset.range r, (1 - t ^ s * t ^ (j + 1)))⁻¹
           else (-1 : K) ^ k * t ^ (k * (k - 1) / 2) * qBinomK r k t * (1 - t ^ s * t ^ (2 * k)) /
                  ∏ j ∈ Finset.range (r + 1), (1 - t ^ s * t ^ (k + j))) := by
      intro k hk
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hidx : r + 1 - 1 - k = r - k := by omega
      rw [hidx]
      have hpoch_rk : qPoch t (r - k) ≠ 0 := qPoch_ne_zero ht1 (hfact (r - k) (by omega))
      have hpoch_rsk : qPoch t (r + s + k) ≠ 0 := qPoch_ne_zero ht1 (hfact (r + s + k) (by omega))
      have hqb_N : qBinomK (2 * r + s) (r - k) t =
          qPoch t (2 * r + s) / (qPoch t (r - k) * qPoch t (r + s + k)) := by
        have h := qBinomK_mul_qPoch (n := 2 * r + s) (k := r - k) (by omega) t
        rw [show 2 * r + s - (r - k) = r + s + k by omega] at h
        rw [eq_div_iff (mul_ne_zero hpoch_rk hpoch_rsk)]
        linear_combination h
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl]
        have hF0 : FtwoColK r s r t = 1 := by
          simp [FtwoColK, GtwoColK, qBinomK_zero_right]
        rw [Nat.sub_zero, add_zero] at hqb_N
        rw [Nat.sub_zero, hF0, one_mul, hqb_N]
        have hpa := qPoch_add_eq_mul_prod t s r
        have hprod_eq : ∏ j ∈ Finset.range r, (1 - t ^ s * t ^ (j + 1)) =
            ∏ j ∈ Finset.range r, (1 - t ^ (s + j + 1)) :=
          Finset.prod_congr rfl fun j _ => by rw [← pow_add, show s + (j + 1) = s + j + 1 by omega]
        rw [hprod_eq]
        have hsr : r + s = s + r := add_comm r s
        rw [hsr, hpa]
        have hp_ne : (∏ j ∈ Finset.range r, (1 - t ^ (s + j + 1))) ≠ 0 := by
          rw [← hprod_eq, Finset.prod_ne_zero_iff]
          intro j hj; exact ha (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        field_simp [hpoch_s, hpoch_r, hp_ne]
      · rw [if_neg hk0]
        have hk1 : 1 ≤ k := by omega
        have hpoch_k : qPoch t k ≠ 0 := qPoch_ne_zero ht1 (hfact k (by omega))
        have hpoch_sk1 : qPoch t (s + k - 1) ≠ 0 := qPoch_ne_zero ht1 (hfact (s + k - 1) (by omega))
        have hqb_r : qBinomK r k t = qPoch t r / (qPoch t k * qPoch t (r - k)) := by
          have h := qBinomK_mul_qPoch (n := r) (k := k) hkr t
          rw [eq_div_iff (mul_ne_zero hpoch_k hpoch_rk)]
          linear_combination h
        have hF_k : FtwoColK r s (r - k) t =
            (-1 : K) ^ k * t ^ (k * (k - 1) / 2) *
              (qPoch t (s + k - 1) * (1 - t ^ s * t ^ (2 * k)) / (qPoch t k * qPoch t s)) := by
          unfold FtwoColK GtwoColK
          rw [if_pos (Nat.sub_le r k), if_pos (by omega : r - k + 1 ≤ r)]
          have h1 : r - (r - k) = k := by omega
          have h2 : r - (r - k + 1) = k - 1 := by omega
          have h3 : s + r - (r - k) = s + k := by omega
          have h4 : s + r - (r - k + 1) = s + k - 1 := by omega
          rw [h1, h2, h3, h4]
          have hsign : (-1 : K) ^ k = -((-1 : K) ^ (k - 1)) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
            ring
          have htri1 : (k + 1) * k / 2 = k * (k - 1) / 2 + k := tri_succ k
          have htri2 : (k - 1 + 1) * (k - 1) / 2 = k * (k - 1) / 2 := by rw [show k - 1 + 1 = k by omega]
          rw [htri1, htri2, pow_add]
          have hqb1 : qBinomK (s + k) k t = qPoch t (s + k) / (qPoch t k * qPoch t s) := by
            have h := qBinomK_mul_qPoch (n := s + k) (k := k) (by omega) t
            rw [show s + k - k = s by omega] at h
            rw [eq_div_iff (mul_ne_zero hpoch_k hpoch_s)]
            linear_combination h
          have hpoch_k1 : qPoch t (k - 1) ≠ 0 := qPoch_ne_zero ht1 (hfact (k - 1) (by omega))
          have hqb2 : qBinomK (s + k - 1) (k - 1) t = qPoch t (s + k - 1) / (qPoch t (k - 1) * qPoch t s) := by
            have h := qBinomK_mul_qPoch (n := s + k - 1) (k := k - 1) (by omega) t
            rw [show s + k - 1 - (k - 1) = s by omega] at h
            rw [eq_div_iff (mul_ne_zero hpoch_k1 hpoch_s)]
            linear_combination h
          have hpk : qPoch t k = qPoch t (k - 1) * (1 - t ^ k) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, qPoch_succ, show k - 1 + 1 = k by omega]
          have hpsk : qPoch t (s + k) = qPoch t (s + k - 1) * (1 - t ^ (s + k)) := by
            conv_lhs => rw [show s + k = (s + k - 1) + 1 by omega, qPoch_succ, show s + k - 1 + 1 = s + k by omega]
          have hnum : t ^ k * (1 - t ^ (s + k)) + (1 - t ^ k) = 1 - t ^ s * t ^ (2 * k) := by
            have : t ^ k * t ^ (s + k) = t ^ s * t ^ (2 * k) := by rw [← pow_add, ← pow_add]; congr 1; omega
            linear_combination -this
          rw [hqb1, hqb2]
          field_simp [hpoch_k, hpoch_k1, hpoch_s]
          rw [hsign, hpk, hpsk]
          linear_combination -((-1 : K) ^ (k - 1) * t ^ (k * (k - 1) / 2) * qPoch t (k - 1) * qPoch t (s + k - 1) * hnum)
        have hprod_rel : qPoch t (r + s + k) =
            qPoch t (s + k - 1) * ∏ j ∈ Finset.range (r + 1), (1 - t ^ s * t ^ (k + j)) := by
          have h := qPoch_add_eq_mul_prod t (s + k - 1) (r + 1)
          rw [show s + k - 1 + (r + 1) = r + s + k by omega] at h
          rw [h]; congr 1
          refine Finset.prod_congr rfl fun j _ => by rw [← pow_add]; congr 2; omega
        have hp_ne : (∏ j ∈ Finset.range (r + 1), (1 - t ^ s * t ^ (k + j))) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro j hj; exact ha (k + j) (Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
        rw [hF_k, hqb_N, hqb_r, hprod_rel]
        field_simp [hpoch_k, hpoch_s, hpoch_r, hpoch_rk, hpoch_sk1, hp_ne]
    rw [Finset.sum_congr rfl hmatch, ← Finset.mul_sum, qTelescope_twoCol hr1 t (t ^ s) htr ha, mul_zero]

-- Evaluation of bTwoColPoly at t in K (with q = t + 1)
private lemma eval₂_DPoly {K : Type*} [CommRing K] (N j : ℕ) (q : K) :
    (DPoly N j).eval₂ (Int.castRingHom K) q =
      if j = 0 then 1 else qBinomK N j q - qBinomK N (j - 1) q := by
  unfold DPoly
  split_ifs <;> simp [qBinomK]

private lemma eval₂_bTwoColPoly {K : Type*} [CommRing K] (r s : ℕ) (t : K) :
    (bTwoColPoly r s).eval₂ (Int.castRingHom K) t =
      ∑ j ∈ Finset.range (r + 1),
        GtwoColK r s j t * (if j = 0 then 1 else qBinomK (2 * r + s) j (t + 1) - qBinomK (2 * r + s) (j - 1) (t + 1)) := by
  unfold bTwoColPoly
  rw [Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_comp, Polynomial.eval₂_add, eval₂_DPoly, GtwoColK, if_pos hjr]
  change (-1 : K) ^ (r - j) * t ^ ((r - j + 1) * (r - j) / 2) *
      (if j = 0 then 1 else qBinomK (2 * r + s) j (t + 1) - qBinomK (2 * r + s) (j - 1) (t + 1)) *
      qBinomK (s + r - j) (r - j) t = _
  ring

-- Main algebraic expansion for two-column shapes (combines KRTW26 (7.2), Prop 4.5, and Lemma 7.1!)
private theorem hlP_twoCol_expansion {K : Type*} [Field K] {d r s : ℕ}
    (hd : 2 ≤ d) (hsum : 2 * r + s = d)
    (y : Fin (d + 1) → K) (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (t : K) (ht1 : t ≠ 1)
    (hfact_t : ∀ m ≤ d + 1, qFactK m t ≠ 0)
    (hfact_q : ∀ m ≤ d + 1, qFactK m (t + 1) ≠ 0) :
    hlP y (twoColPart d r s) t =
      ∑ mu ∈ partsM d d,
        (bTwoColMap d r s mu).eval₂ (Int.castRingHom K) t * hlP y mu (t + 1) := by
  -- Step 1: Express P_{(2^r, 1^s)}(t) in terms of e_j * e_{d-j} via Pieri at u = t and FtwoColK_inversion!
  have helem : hlP y (twoColPart d r s) t =
      ∑ j ∈ Finset.range (r + 1), FtwoColK r s j t * (elemSymm j y * elemSymm (d - j) y) := by
    have h1 : ∑ j ∈ Finset.range (r + 1), FtwoColK r s j t * (elemSymm j y * elemSymm (d - j) y) =
        ∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
          if m ≤ j then
            FtwoColK r s j t * qBinomK (d - 2 * m) (j - m) t * hlP y (twoColPart d m (d - 2 * m)) t
          else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hlP_twoCol_pieri hd (by omega) y hy hy0 t hfact_t, Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (r + 1)).filter (fun m => m ≤ j) = Finset.range (j + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [h1, Finset.sum_comm]
    have hinner : ∀ m ∈ Finset.range (r + 1),
        (∑ j ∈ Finset.range (r + 1),
          if m ≤ j then
            FtwoColK r s j t * qBinomK (d - 2 * m) (j - m) t * hlP y (twoColPart d m (d - 2 * m)) t
          else 0) =
        if m = r then hlP y (twoColPart d r s) t else 0 := by
      intro m hm
      have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have hshift : ∑ j ∈ (Finset.range (r + 1)).filter (fun j => m ≤ j),
          FtwoColK r s j t * qBinomK (d - 2 * m) (j - m) t =
          ∑ k ∈ Finset.range (r - m + 1), FtwoColK (r - m) s k t * qBinomK (2 * (r - m) + s) k t := by
        refine Finset.sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 h
          simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨m + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro j hj
          have hjm : m ≤ j := (Finset.mem_filter.mp hj).2
          have hF_eq : FtwoColK r s j t = FtwoColK (r - m) s (j - m) t := by
            unfold FtwoColK GtwoColK
            congr 1
            · by_cases h1 : j ≤ r
              · rw [if_pos h1, if_pos (by omega : j - m ≤ r - m)]
                have hsub : r - m - (j - m) = r - j := by omega
                have hsub2 : s + (r - m) - (j - m) = s + r - j := by omega
                rw [hsub, hsub2]
              · rw [if_neg h1, if_neg (by omega : ¬ j - m ≤ r - m)]
            · by_cases h1 : j + 1 ≤ r
              · rw [if_pos h1, if_pos (by omega : j - m + 1 ≤ r - m)]
                have hsub : r - m - (j - m + 1) = r - (j + 1) := by omega
                have hsub2 : s + (r - m) - (j - m + 1) = s + r - (j + 1) := by omega
                rw [hsub, hsub2]
              · rw [if_neg h1, if_neg (by omega : ¬ j - m + 1 ≤ r - m)]
          rw [hF_eq, show d - 2 * m = 2 * (r - m) + s by omega]
      rw [hshift, FtwoColK_inversion (r - m) s t ht1 (fun n hn => hfact_t n (by omega))]
      by_cases hmeq : m = r
      · rw [hmeq]; simp [show d - 2 * r = s by omega]
      · rw [if_neg (by omega : r - m ≠ 0), if_neg hmeq, zero_mul]
    rw [Finset.sum_congr rfl hinner]
    simp
  -- Step 2: Expand e_j * e_{d-j} at u = t + 1 via Pieri, swap sums, and sum by parts!
  have hexp_m : hlP y (twoColPart d r s) t =
      ∑ m ∈ Finset.range (r + 1),
        (bTwoColPoly (r - m) s).eval₂ (Int.castRingHom K) t * hlP y (twoColPart d m (d - 2 * m)) (t + 1) := by
    rw [helem]
    have h1 : ∑ j ∈ Finset.range (r + 1), FtwoColK r s j t * (elemSymm j y * elemSymm (d - j) y) =
        ∑ j ∈ Finset.range (r + 1), ∑ m ∈ Finset.range (r + 1),
          if m ≤ j then
            FtwoColK r s j t * qBinomK (d - 2 * m) (j - m) (t + 1) * hlP y (twoColPart d m (d - 2 * m)) (t + 1)
          else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hlP_twoCol_pieri hd (by omega) y hy hy0 (t + 1) hfact_q, Finset.mul_sum]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (r + 1)).filter (fun m => m ≤ j) = Finset.range (j + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    congr 1
    have hshift : ∑ j ∈ (Finset.range (r + 1)).filter (fun j => m ≤ j),
        FtwoColK r s j t * qBinomK (d - 2 * m) (j - m) (t + 1) =
        ∑ k ∈ Finset.range (r - m + 1), FtwoColK (r - m) s k t * qBinomK (2 * (r - m) + s) k (t + 1) := by
      refine Finset.sum_bij (fun j _ => j - m) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
      · intro j1 hj1 j2 hj2 h
        simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        exact ⟨m + k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro j hj
        have hjm : m ≤ j := (Finset.mem_filter.mp hj).2
        have hF_eq : FtwoColK r s j t = FtwoColK (r - m) s (j - m) t := by
          unfold FtwoColK GtwoColK
          congr 1
          · by_cases h1 : j ≤ r
            · rw [if_pos h1, if_pos (by omega : j - m ≤ r - m)]
              rw [show r - m - (j - m) = r - j by omega, show s + (r - m) - (j - m) = s + r - j by omega]
            · rw [if_neg h1, if_neg (by omega : ¬ j - m ≤ r - m)]
          · by_cases h1 : j + 1 ≤ r
            · rw [if_pos h1, if_pos (by omega : j - m + 1 ≤ r - m)]
              rw [show r - m - (j - m + 1) = r - (j + 1) by omega,
                  show s + (r - m) - (j - m + 1) = s + r - (j + 1) by omega]
            · rw [if_neg h1, if_neg (by omega : ¬ j - m + 1 ≤ r - m)]
        rw [hF_eq, show d - 2 * m = 2 * (r - m) + s by omega]
    rw [hshift, eval₂_bTwoColPoly]
    -- Summation by parts: sum_{k=0}^{r'} (G_k - G_{k+1}) * B_k = sum_{k=0}^{r'} G_k * (B_k - B_{k-1})!
    let r' := r - m
    let N' := 2 * r' + s
    change ∑ k ∈ Finset.range (r' + 1), (GtwoColK r' s k t - GtwoColK r' s (k + 1) t) * qBinomK N' k (t + 1) =
      ∑ k ∈ Finset.range (r' + 1), GtwoColK r' s k t *
        (if k = 0 then 1 else qBinomK N' k (t + 1) - qBinomK N' (k - 1) (t + 1))
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    have hshift2 : ∑ k ∈ Finset.range (r' + 1), GtwoColK r' s (k + 1) t * qBinomK N' k (t + 1) =
        ∑ k ∈ Finset.range (r' + 1),
          GtwoColK r' s k t * (if k = 0 then 0 else qBinomK N' (k - 1) (t + 1)) := by
      rw [Finset.sum_range_succ, show GtwoColK r' s (r' + 1) t = 0 by simp [GtwoColK], zero_mul, add_zero]
      rw [Finset.sum_range_succ', if_pos rfl, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => by rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel]
    rw [hshift2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp [qBinomK_zero_right]
    · simp only [if_neg hk0]; ring
  -- Step 3: Extend from m ∈ range (r + 1) to mu ∈ partsM d d via bTwoColMap!
  rw [hexp_m]
  have hzero_out : ∑ mu ∈ partsM d d,
        (bTwoColMap d r s mu).eval₂ (Int.castRingHom K) t * hlP y mu (t + 1) =
      ∑ mu ∈ (partsM d d).filter (fun mu => (mu 0).val ≤ 2 ∧ partGe mu 2 ≤ r),
        (bTwoColPoly (r - partGe mu 2) s).eval₂ (Int.castRingHom K) t * hlP y mu (t + 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (partsM d d) (fun mu => (mu 0).val ≤ 2 ∧ partGe mu 2 ≤ r)]
    have hrest0 : ∑ mu ∈ (partsM d d).filter (fun mu => ¬((mu 0).val ≤ 2 ∧ partGe mu 2 ≤ r)),
        (bTwoColMap d r s mu).eval₂ (Int.castRingHom K) t * hlP y mu (t + 1) = 0 :=
      Finset.sum_eq_zero fun mu hmu => by
        unfold bTwoColMap; rw [if_neg (Finset.mem_filter.mp hmu).2, Polynomial.eval₂_zero, zero_mul]
    rw [hrest0, add_zero]
    refine Finset.sum_congr rfl fun mu hmu => by
      unfold bTwoColMap; rw [if_pos (Finset.mem_filter.mp hmu).2]
  rw [hzero_out]
  refine Finset.sum_bij (fun m _ => twoColPart d m (d - 2 * m)) ?_ ?_ ?_ ?_
  · intro m hm
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hprops := twoColPart_props hd (show 2 * m + (d - 2 * m) = d by omega)
    exact Finset.mem_filter.mpr ⟨hprops.1, hprops.2.1, by rw [hprops.2.2.1]; exact hmr⟩
  · intro m1 hm1 m2 hm2 heq
    have h1 := (twoColPart_props hd (show 2 * m1 + (d - 2 * m1) = d by have := Finset.mem_range.mp hm1; omega)).2.2.1
    have h2 := (twoColPart_props hd (show 2 * m2 + (d - 2 * m2) = d by have := Finset.mem_range.mp hm2; omega)).2.2.1
    rw [← h1, ← h2, heq]
  · intro mu hmu
    have ⟨hmu1, h0, hmr⟩ := Finset.mem_filter.mp hmu
    have ⟨_, hmu_eq⟩ := twoCol_eq_of_le_two hd hmu1 h0
    exact ⟨partGe mu 2, Finset.mem_range.mpr (by omega), hmu_eq.symm⟩
  · intro m hm
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hprops := twoColPart_props hd (show 2 * m + (d - 2 * m) = d by omega)
    rw [hprops.2.2.1]

/-! ### Section 4: Positivity of `bTwoColPoly` via `ABpoly`, `Paux`, and Term Pairing -/

private lemma polyNonneg_ABpoly (m j : ℕ) :
    PolyNonneg (ABpoly m j).1 ∧ PolyNonneg (ABpoly m j).2 := by
  induction m generalizing j with
  | zero => simp [ABpoly, polyNonneg_zero]
  | succ m ihm =>
    induction j with
    | zero => simp [ABpoly, polyNonneg_one, polyNonneg_zero]
    | succ j ihj =>
      unfold ABpoly
      split_ifs with h1 h2
      · exact ⟨polyNonneg_zero, polyNonneg_zero⟩
      · exact ⟨polyNonneg_zero, polyNonneg_add (polyNonneg_mul (polyNonneg_pow polyNonneg_X _) ihj.1) ihj.2⟩
      · exact ⟨polyNonneg_add (ihm (j + 1)).1 (ihm (j + 1)).2,
          polyNonneg_add (polyNonneg_mul (polyNonneg_pow polyNonneg_X _) ihj.1) ihj.2⟩

private lemma qBinom_one_right (n : ℕ) : qBinom n 1 = qInt n := by
  induction n with
  | zero => simp [qBinom, qInt]
  | succ n ih =>
    rw [qBinom, qBinom_zero_right, Nat.sub_zero, ih, qInt_succ, mul_one]

private lemma Cpoly_border (j : ℕ) (hj : 1 ≤ j) : Cpoly (2 * j - 1) j = 0 := by
  unfold Cpoly
  rw [if_neg (by omega), show 2 * j - 1 + 1 - 2 * j = 0 by omega, pow_zero, one_mul]
  have hsym := qBinom_symm (n := 2 * j - 1) (k := j) (by omega)
  rw [show 2 * j - 1 - j = j - 1 by omega] at hsym
  rw [hsym, sub_self]

private lemma Cpoly_step_identity {N j : ℕ} (hj : 1 ≤ j) (hN : 2 * j ≤ N) :
    Polynomial.X * (Cpoly N j - Cpoly (N - 1) j) =
      (Polynomial.X ^ (N - 1) - 1) * Cpoly (N - 2) (j - 1) + Cpoly (N - 1) (j - 1) := by
  by_cases hj1 : j = 1
  · subst hj1
    have hN2 : 2 ≤ N := by omega
    unfold Cpoly
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, qBinom_zero_right, mul_one]
    have hp : qBinom N 1 = qBinom (N - 1) 1 + Polynomial.X ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega]
      rw [qBinom, qBinom_zero_right, Nat.sub_zero, mul_one]
    have hsub1 : N + 1 - 2 * 1 = N - 1 := by omega
    have hsub2 : N - 1 + 1 - 2 * 1 = N - 2 := by omega
    rw [hsub1, hsub2, hp]
    have hpow : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (N - 2) = Polynomial.X ^ (N - 1) := by
      rw [← pow_succ', show N - 2 + 1 = N - 1 by omega]
    linear_combination hpow
  · have hj2 : 2 ≤ j := by omega
    have hN4 : 4 ≤ N := by omega
    unfold Cpoly
    rw [if_neg (by omega : j ≠ 0), if_neg (by omega : j ≠ 0),
        if_neg (by omega : j - 1 ≠ 0), if_neg (by omega : j - 1 ≠ 0)]
    have he1 : N + 1 - 2 * j = N - 2 * j + 1 := by omega
    have he2 : N - 1 + 1 - 2 * j = N - 2 * j := by omega
    have he3 : N - 2 + 1 - 2 * (j - 1) = N - 2 * j + 1 := by omega
    have he4 : N - 1 + 1 - 2 * (j - 1) = N - 2 * j + 2 := by omega
    rw [he1, he2, he3, he4, show j - 1 - 1 = j - 2 by omega]
    -- Simplify LHS using q-Pascal!
    have hp1 : qBinom N j = qBinom (N - 1) j + Polynomial.X ^ (N - j) * qBinom (N - 1) (j - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, show j = (j - 1) + 1 by omega]
      rw [qBinom, show j - 1 + 1 = j by omega, show N - 1 - (j - 1) = N - j by omega]
    have hp2 := qBinom_pascal_alt (N - 1) (j - 2)
    rw [show N - 1 + 1 = N by omega, show j - 2 + 1 = j - 1 by omega] at hp2
    have hLHS : Polynomial.X * ((qBinom N j - Polynomial.X ^ (N - 2 * j + 1) * qBinom N (j - 1)) -
        (qBinom (N - 1) j - Polynomial.X ^ (N - 2 * j) * qBinom (N - 1) (j - 1))) =
        Polynomial.X ^ (N - 2 * j + 1) * qBinom (N - 1) (j - 1) -
          Polynomial.X ^ (N - 2 * j + 2) * qBinom (N - 1) (j - 2) := by
      have hpow1 : (Polynomial.X : Polynomial ℤ) ^ (N - 2 * j + 1) * Polynomial.X ^ (j - 1) = Polynomial.X ^ (N - j) := by
        rw [← pow_add]; congr 1; omega
      have hpow2 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (N - 2 * j) = Polynomial.X ^ (N - 2 * j + 1) := by
        rw [← pow_succ']
      have hpow3 : (Polynomial.X : Polynomial ℤ) * Polynomial.X ^ (N - 2 * j + 1) = Polynomial.X ^ (N - 2 * j + 2) := by
        rw [← pow_succ']
      linear_combination Polynomial.X * hp1 - Polynomial.X * Polynomial.X ^ (N - 2 * j + 1) * hp2
        - Polynomial.X * qBinom (N - 1) (j - 1) * hpow1 + qBinom (N - 1) (j - 1) * hpow2
        - qBinom (N - 1) (j - 2) * hpow3
    rw [hLHS]
    have hL := one_sub_pow_mul_qBinom_left (n := N - 1) (k := j - 1) (by omega)
    have hR := one_sub_pow_mul_qBinom_right (n := N - 1) (k := j - 1) (by omega) (by omega)
    rw [show N - 1 - 1 = N - 2 by omega, show N - 1 - (j - 1) = N - j by omega] at hL
    rw [show N - 1 - 1 = N - 2 by omega, show j - 1 - 1 = j - 2 by omega] at hR
    have hpow_m : (Polynomial.X : Polynomial ℤ) ^ (N - 2 * j + 1) * Polynomial.X ^ (j - 1) = Polynomial.X ^ (N - j) := by
      rw [← pow_add]; congr 1; omega
    linear_combination -hL + Polynomial.X ^ (N - 2 * j + 1) * hR + qBinom (N - 1) (j - 1) * hpow_m

private lemma ABpoly_eq_Cpoly (m j : ℕ) (hm : 1 ≤ m) (hjm : j ≤ m) :
    (ABpoly m j).1 = Polynomial.X ^ j * Cpoly (m + j - 1) j ∧
    (ABpoly m j).1 + (ABpoly m j).2 = Polynomial.X ^ j * Cpoly (m + j) j := by
  induction m generalizing j with
  | zero => omega
  | succ m ihm =>
    induction j with
    | zero =>
      simp [ABpoly, Cpoly]
    | succ j ihj =>
      have hjm' : j ≤ m := by omega
      have hihj := ihj (by omega)
      unfold ABpoly
      rw [if_neg (by omega : ¬ m < j)]
      have hA : (if m = j then (0 : Polynomial ℤ) else (ABpoly m (j + 1)).1 + (ABpoly m (j + 1)).2) =
          Polynomial.X ^ (j + 1) * Cpoly (m + 1 + (j + 1) - 1) (j + 1) := by
        by_cases hmj : m = j
        · subst hmj
          rw [if_pos rfl, show m + 1 + (m + 1) - 1 = 2 * (m + 1) - 1 by omega,
            Cpoly_border (m + 1) (Nat.succ_pos m), mul_zero]
        · rw [if_neg hmj, (ihm (j + 1) (by omega) (by omega)).2]
          congr 2; omega
      refine ⟨hA, ?_⟩
      dsimp only
      rw [hA]
      have hstep := Cpoly_step_identity (N := m + 1 + (j + 1)) (j := j + 1) (Nat.succ_pos j) (by omega)
      rw [show m + 1 + (j + 1) - 1 = m + j + 1 by omega,
          show m + 1 + (j + 1) - 2 = m + j by omega,
          show m + 1 + (j + 1) = m + j + 2 by omega,
          show j + 1 - 1 = j by omega] at hstep
      have hprev1 : (ABpoly (m + 1) j).1 = Polynomial.X ^ j * Cpoly (m + j) j := by
        simpa [show m + 1 + j - 1 = m + j by omega] using hihj.1
      have hprev12 : (ABpoly (m + 1) j).1 + (ABpoly (m + 1) j).2 = Polynomial.X ^ j * Cpoly (m + j + 1) j := by
        simpa [show m + 1 + j = m + j + 1 by omega] using hihj.2
      rw [show m + 1 + (j + 1) - 1 = m + j + 1 by omega, show m + 1 + (j + 1) = m + j + 2 by omega]
      rw [show Polynomial.X ^ (j + 1) = Polynomial.X ^ j * Polynomial.X by rw [pow_succ]]
      linear_combination -Polynomial.X ^ j * hstep + (Polynomial.X ^ (m + j + 1) - 1) * hprev1 + hprev12

private lemma polyNonneg_Cpoly {N j : ℕ} (h2j : 2 * j ≤ N) : PolyNonneg (Cpoly N j) := by
  by_cases hj0 : j = 0
  · subst hj0; simp [Cpoly, polyNonneg_one]
  · have hm : 1 ≤ N - j := by omega
    have hjm : j ≤ N - j := by omega
    have hAB := ABpoly_eq_Cpoly (N - j) j hm hjm
    rw [show N - j + j = N by omega] at hAB
    have hpos : PolyNonneg (Polynomial.X ^ j * Cpoly N j) := by
      rw [← hAB.2]
      exact polyNonneg_add (polyNonneg_ABpoly (N - j) j).1 (polyNonneg_ABpoly (N - j) j).2
    intro k
    have hk := hpos (k + j)
    rw [Polynomial.coeff_X_pow_mul'] at hk
    simpa [Nat.add_sub_cancel] using hk

private lemma coeff_X_add_one_pow (n k : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℤ) ^ n).coeff k = (n.choose k : ℤ) := by
  rw [add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.coeff_natCast_ite]
  · intro b _ hbk
    split_ifs with h
    · simp only [Polynomial.coeff_natCast_ite]; split_ifs <;> [omega; rfl]
    · rfl
  · intro hk
    have hlt : n < k := by rw [Finset.mem_range] at hk; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma polyNonneg_X_add_one_pow_sub_one (n : ℕ) :
    PolyNonneg ((Polynomial.X + 1 : Polynomial ℤ) ^ n - 1) := by
  intro k
  rw [Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_one]
  split_ifs with hk0
  · subst hk0; simp
  · exact Nat.cast_nonneg _

private lemma polyNonneg_Paux (s m : ℕ) (hm : 1 ≤ m) : PolyNonneg (Paux s m) := by
  -- Strong induction on n = s + m!
  suffices h : ∀ n s m : ℕ, s + m = n → 1 ≤ m → PolyNonneg (Paux s m) from h (s + m) s m rfl hm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s m hsm hm1
    by_cases hm_eq : m = 1
    · subst hm_eq
      unfold Paux
      simp only [Nat.sub_self, qBinom_zero_right, one_mul, pow_one, qBinom_one_right]
      intro k
      rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_one]
      cases k with
      | zero => simp
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        unfold qInt
        rw [Polynomial.finsetSum_coeff]
        simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_X_pow]
        have hsum : (∑ x ∈ Finset.range (s + 1), if k = x then (1 : ℤ) else 0) =
            if k < s + 1 then 1 else 0 := by
          split_ifs with hk
          · rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hbk; rw [if_neg hbk.symm]
            · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
          · exact Finset.sum_eq_zero fun b hb => if_neg (by rw [Finset.mem_range] at hb; omega)
        rw [hsum]
        split_ifs with hk
        · have hpos : 1 ≤ (s + 1).choose (k + 1) := Nat.choose_pos (by omega)
          omega
        · exact sub_nonneg.mpr (Nat.cast_nonneg _)
    · by_cases hs0 : s = 0
      · subst hs0
        unfold Paux
        simp only [zero_add, qBinom_self, one_mul, mul_one]
        intro k
        rw [Polynomial.coeff_sub, Polynomial.coeff_sub, coeff_X_add_one_pow, Polynomial.coeff_one,
          Polynomial.coeff_X_pow]
        by_cases hk0 : k = 0
        · subst hk0; simp [show (0 : ℕ) ≠ m by omega]
        · by_cases hkm : k = m
          · subst hkm; simp [hk0]
          · simp only [if_neg hk0, if_neg hkm, sub_zero]; exact Nat.cast_nonneg _
      · -- Recursive step: s ≥ 1, m ≥ 2!
        have hs1 : 1 ≤ s := by omega
        have hm2 : 2 ≤ m := by omega
        have hp1 : qBinom (s + m - 1) (m - 1) =
            qBinom (s + m - 2) (m - 1) + Polynomial.X ^ s * qBinom (s + m - 2) (m - 2) := by
          conv_lhs => rw [show s + m - 1 = (s + m - 2) + 1 by omega, show m - 1 = (m - 2) + 1 by omega]
          rw [qBinom, show m - 2 + 1 = m - 1 by omega, show s + m - 2 - (m - 2) = s by omega]
        have hp2 : qBinom (s + m) m =
            qBinom (s + m - 1) m + Polynomial.X ^ s * qBinom (s + m - 1) (m - 1) := by
          conv_lhs => rw [show s + m = (s + m - 1) + 1 by omega, show m = (m - 1) + 1 by omega]
          rw [qBinom, show m - 1 + 1 = m by omega, show s + m - 1 - (m - 1) = s by omega]
        have hstep : Paux s m =
            Paux (s - 1) m + Polynomial.X ^ (s + 1) * Paux s (m - 1) +
            Polynomial.X * (Polynomial.X + 1) ^ (s + m - 1) * qBinom (s + m - 2) (m - 1) +
            Polynomial.X ^ s * ((Polynomial.X + 1) ^ (s + m - 1) - 1 + Polynomial.X) *
              qBinom (s + m - 2) (m - 2) := by
          unfold Paux
          rw [show s - 1 + m - 1 = s + m - 2 by omega, show s - 1 + m = s + m - 1 by omega,
              show s + (m - 1) - 1 = s + m - 2 by omega, show m - 1 - 1 = m - 2 by omega,
              show s + (m - 1) = s + m - 1 by omega]
          have hpow1 : (Polynomial.X + 1 : Polynomial ℤ) ^ (s + m) =
              (Polynomial.X + 1) ^ (s + m - 1) * (Polynomial.X + 1) := by
            conv_lhs => rw [show s + m = (s + m - 1) + 1 by omega, pow_succ]
          have hpow2 : (Polynomial.X : Polynomial ℤ) ^ m * Polynomial.X ^ s = Polynomial.X ^ (s + 1) * Polynomial.X ^ (m - 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have hpow3 : (Polynomial.X : Polynomial ℤ) ^ (s + 1) = Polynomial.X ^ s * Polynomial.X := by rw [pow_succ]
          linear_combination ((Polynomial.X + 1) ^ (s + m) - 1) * hp1 - Polynomial.X ^ m * hp2
            + qBinom (s + m - 2) (m - 1) * hpow1 + Polynomial.X ^ s * qBinom (s + m - 2) (m - 2) * hpow1
            - qBinom (s + m - 1) (m - 1) * hpow2
            - ((Polynomial.X + 1) ^ (s + m - 1) - 1) * qBinom (s + m - 2) (m - 2) * hpow3
        rw [hstep]
        refine polyNonneg_add (polyNonneg_add (polyNonneg_add ?_ ?_) ?_) ?_
        · exact ih (s - 1 + m) (by omega) (s - 1) m rfl hm1
        · exact polyNonneg_mul (polyNonneg_pow polyNonneg_X _)
            (ih (s + (m - 1)) (by omega) s (m - 1) rfl (by omega))
        · exact polyNonneg_mul (polyNonneg_mul polyNonneg_X (polyNonneg_pow polyNonneg_X_add_one _))
            (polyNonneg_qBinom _ _)
        · exact polyNonneg_mul (polyNonneg_mul (polyNonneg_pow polyNonneg_X _)
            (polyNonneg_add (polyNonneg_X_add_one_pow_sub_one _) polyNonneg_X))
            (polyNonneg_qBinom _ _)

private lemma polyNonneg_BpairPoly {r s j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) :
    PolyNonneg (BpairPoly r s j) := by
  let N := 2 * r + s
  let m := r - j + 1
  have hm1 : 1 ≤ m := by omega
  have h2j : 2 * j ≤ N := by omega
  have hdiff : s + m ≤ N + 1 - 2 * j := by omega
  have hpow_split : (Polynomial.X + 1 : Polynomial ℤ) ^ (N + 1 - 2 * j) - 1 =
      (Polynomial.X + 1) ^ (s + m) * ((Polynomial.X + 1) ^ (N + 1 - 2 * j - (s + m)) - 1) +
      ((Polynomial.X + 1) ^ (s + m) - 1) := by
    have hmul : (Polynomial.X + 1 : Polynomial ℤ) ^ (s + m) *
        (Polynomial.X + 1) ^ (N + 1 - 2 * j - (s + m)) =
        (Polynomial.X + 1) ^ (N + 1 - 2 * j) := by
      rw [← pow_add, Nat.add_sub_of_le hdiff]
    linear_combination -hmul
  have hCcomp : (Cpoly N j).comp (Polynomial.X + 1) =
      (qBinom N j).comp (Polynomial.X + 1) -
        (Polynomial.X + 1) ^ (N + 1 - 2 * j) * (qBinom N (j - 1)).comp (Polynomial.X + 1) := by
    unfold Cpoly
    rw [if_neg (by omega), Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have hDj : (DPoly N j).comp (Polynomial.X + 1) =
      (qBinom N j).comp (Polynomial.X + 1) - (qBinom N (j - 1)).comp (Polynomial.X + 1) := by
    unfold DPoly; rw [if_neg (by omega), Polynomial.sub_comp]
  have hPos_core : PolyNonneg (
      (Cpoly N j).comp (Polynomial.X + 1) * qBinom (s + m - 1) (m - 1) +
      (qBinom (s + m - 1) (m - 1) * ((Polynomial.X + 1) ^ (s + m) *
        ((Polynomial.X + 1) ^ (N + 1 - 2 * j - (s + m)) - 1)) + Paux s m) *
        (qBinom N (j - 1)).comp (Polynomial.X + 1)) :=
    polyNonneg_add
      (polyNonneg_mul (polyNonneg_comp (polyNonneg_Cpoly h2j) polyNonneg_X_add_one) (polyNonneg_qBinom _ _))
      (polyNonneg_mul
        (polyNonneg_add
          (polyNonneg_mul (polyNonneg_qBinom _ _)
            (polyNonneg_mul (polyNonneg_pow polyNonneg_X_add_one _) (polyNonneg_X_add_one_pow_sub_one _)))
          (polyNonneg_Paux s m hm1))
        (polyNonneg_comp (polyNonneg_qBinom _ _) polyNonneg_X_add_one))
  by_cases hjeq1 : j = 1
  · subst hjeq1
    have hD0 : (DPoly N 0).comp (Polynomial.X + 1) = (qBinom N 0).comp (Polynomial.X + 1) := by
      simp [DPoly, qBinom_zero_right]
    have heq : BpairPoly r s 1 =
        (Cpoly N 1).comp (Polynomial.X + 1) * qBinom (s + m - 1) (m - 1) +
        (qBinom (s + m - 1) (m - 1) * ((Polynomial.X + 1) ^ (s + m) *
          ((Polynomial.X + 1) ^ (N + 1 - 2 * 1 - (s + m)) - 1)) + Paux s m) *
          (qBinom N 0).comp (Polynomial.X + 1) := by
      unfold BpairPoly Paux
      change (DPoly N 1).comp (Polynomial.X + 1) * qBinom (s + m - 1) (m - 1) -
          Polynomial.X ^ m * (DPoly N 0).comp (Polynomial.X + 1) * qBinom (s + m) m = _
      rw [hDj, hD0, hCcomp]
      simp only [Nat.sub_self]
      linear_combination (qBinom (s + m - 1) (m - 1) * (qBinom N 0).comp (Polynomial.X + 1)) * hpow_split
    rw [heq]
    exact hPos_core
  · have hDprev : (DPoly N (j - 1)).comp (Polynomial.X + 1) =
        (qBinom N (j - 1)).comp (Polynomial.X + 1) - (qBinom N (j - 2)).comp (Polynomial.X + 1) := by
      unfold DPoly
      rw [if_neg (by omega), Polynomial.sub_comp, show j - 1 - 1 = j - 2 by omega]
    have heq : BpairPoly r s j =
        Polynomial.X ^ m * qBinom (s + m) m * (qBinom N (j - 2)).comp (Polynomial.X + 1) +
        ((Cpoly N j).comp (Polynomial.X + 1) * qBinom (s + m - 1) (m - 1) +
          (qBinom (s + m - 1) (m - 1) * ((Polynomial.X + 1) ^ (s + m) *
            ((Polynomial.X + 1) ^ (N + 1 - 2 * j - (s + m)) - 1)) + Paux s m) *
            (qBinom N (j - 1)).comp (Polynomial.X + 1)) := by
      unfold BpairPoly Paux
      change (DPoly N j).comp (Polynomial.X + 1) * qBinom (s + m - 1) (m - 1) -
          Polynomial.X ^ m * (DPoly N (j - 1)).comp (Polynomial.X + 1) * qBinom (s + m) m = _
      rw [hDj, hDprev, hCcomp]
      linear_combination (qBinom (s + m - 1) (m - 1) * (qBinom N (j - 1)).comp (Polynomial.X + 1)) * hpow_split
    rw [heq]
    exact polyNonneg_add
      (polyNonneg_mul (polyNonneg_mul (polyNonneg_pow polyNonneg_X _) (polyNonneg_qBinom _ _))
        (polyNonneg_comp (polyNonneg_qBinom _ _) polyNonneg_X_add_one))
      hPos_core

private lemma polyNonneg_sum_range_paired (f : ℕ → Polynomial ℤ) :
    ∀ n : ℕ, (∀ p : ℕ, 2 * p + 1 < n → PolyNonneg (f (2 * p) + f (2 * p + 1))) →
      (n % 2 = 1 → PolyNonneg (f (n - 1))) →
      PolyNonneg (∑ k ∈ Finset.range n, f k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hpair hodd
    cases n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact polyNonneg_zero
    | succ n =>
      cases n with
      | zero =>
        rw [show (0 + 1 : ℕ) = 1 by rfl, Finset.sum_range_one]
        exact hodd rfl
      | succ n =>
        by_cases hpar : (n + 2) % 2 = 0
        · rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
          refine polyNonneg_add (ih n (by omega) (fun p hp => hpair p (by omega)) (by omega)) ?_
          have hpeq : n = 2 * (n / 2) := by omega
          have := hpair (n / 2) (by omega)
          rwa [← hpeq] at this
        · rw [Finset.sum_range_succ]
          refine polyNonneg_add (ih (n + 1) (by omega) (fun p hp => hpair p (by omega)) (by omega)) ?_
          exact hodd (by omega)

private lemma polyNonneg_bTwoColPoly (r s : ℕ) : PolyNonneg (bTwoColPoly r s) := by
  unfold bTwoColPoly
  rw [← Finset.sum_range_reflect _ (r + 1)]
  let f : ℕ → Polynomial ℤ := fun k =>
    (-1 : Polynomial ℤ) ^ k * Polynomial.X ^ ((k + 1) * k / 2) *
      (DPoly (2 * r + s) (r - k)).comp (Polynomial.X + 1) * qBinom (s + k) k
  have hrewrite : ∑ k ∈ Finset.range (r + 1),
      (-1 : Polynomial ℤ) ^ (r - (r + 1 - 1 - k)) *
        Polynomial.X ^ ((r - (r + 1 - 1 - k) + 1) * (r - (r + 1 - 1 - k)) / 2) *
        (DPoly (2 * r + s) (r + 1 - 1 - k)).comp (Polynomial.X + 1) *
        qBinom (s + r - (r + 1 - 1 - k)) (r - (r + 1 - 1 - k)) =
      ∑ k ∈ Finset.range (r + 1), f k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [f]
    rw [show r + 1 - 1 - k = r - k by omega, show r - (r - k) = k by omega,
        show s + r - (r - k) = s + k by omega]
  rw [hrewrite]
  apply polyNonneg_sum_range_paired f (r + 1)
  · intro p hp
    have h2p : 2 * p + 1 ≤ r := by omega
    have hpair_eq : f (2 * p) + f (2 * p + 1) =
        Polynomial.X ^ ((2 * p + 1) * (2 * p) / 2) * BpairPoly r s (r - 2 * p) := by
      dsimp only [f, BpairPoly]
      have hsign1 : (-1 : Polynomial ℤ) ^ (2 * p) = 1 := by rw [pow_mul]; norm_num
      have hsign2 : (-1 : Polynomial ℤ) ^ (2 * p + 1) = -1 := by rw [pow_succ, hsign1]; ring
      have htri : (2 * p + 1 + 1) * (2 * p + 1) / 2 = (2 * p + 1) * (2 * p) / 2 + (2 * p + 1) :=
        tri_succ (2 * p + 1)
      rw [hsign1, hsign2, htri, pow_add]
      have hm_eq : r - (r - 2 * p) + 1 = 2 * p + 1 := by omega
      have hsub1 : s + (2 * p + 1) - 1 = s + 2 * p := by omega
      have hsub2 : (2 * p + 1) - 1 = 2 * p := by omega
      have hsub3 : r - 2 * p - 1 = r - (2 * p + 1) := by omega
      rw [hm_eq, hsub1, hsub2, hsub3]
      ring
    rw [hpair_eq]
    exact polyNonneg_mul (polyNonneg_pow polyNonneg_X _)
      (polyNonneg_BpairPoly (by omega) (by omega))
  · intro hodd
    dsimp only [f]
    rw [Nat.add_sub_cancel, Nat.sub_self]
    have heven : Even r := Nat.even_iff.mpr (by omega)
    rcases heven with ⟨q, hq⟩
    have hsign : (-1 : Polynomial ℤ) ^ r = 1 := by
      rw [hq, ← two_mul, pow_mul]; norm_num
    have hD0 : (DPoly (2 * r + s) 0).comp (Polynomial.X + 1) = 1 := by simp [DPoly]
    rw [hsign, hD0, one_mul, mul_one]
    exact polyNonneg_mul (polyNonneg_pow polyNonneg_X _) (polyNonneg_qBinom _ _)

private lemma polyNonneg_bTwoColMap (d r s : ℕ) (mu : Fin (d + 1) → Fin (d + 1)) :
    PolyNonneg (bTwoColMap d r s mu) := by
  unfold bTwoColMap
  split_ifs
  · exact polyNonneg_bTwoColPoly _ _
  · exact polyNonneg_zero

/-! ### Section 5: Specialization to `FractionRing` and `OMA.solution` -/

private lemma main_H2 : OMA.R_arxiv_2610_41155_R1.H2 := by
  intro d hd parts lambda hlam h0 h1
  have hlam' : lambda ∈ partsM d d := hlam
  let r := partGe lambda 2
  have ⟨h2r, hlam_eq⟩ := twoCol_eq_of_le_two (by omega) hlam' (by omega)
  let s := d - 2 * r
  have hsum_rs : 2 * r + s = d := by omega
  refine ⟨bTwoColMap d r s, fun mu _ k => polyNonneg_bTwoColMap d r s mu k, ?_⟩
  refine (OMA.R_arxiv_2610_41155_R1.expansion_iff_int_mvPolynomial d lambda (bTwoColMap d r s)).mp ?_
  let F := FractionRing (MvPolynomial (Option (Fin (d + 1))) ℚ)
  let t : F := algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none)
  let y : Fin (d + 1) → F := fun i =>
    algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X (some i))
  have hy_inj : Function.Injective y := OMA.R_arxiv_2610_41155_R1.varAt_some_injective (d + 1)
  have hy_ne : ∀ i, y i ≠ 0 := OMA.R_arxiv_2610_41155_R1.varAt_some_ne_zero
  have hne_of_eval_pos : ∀ p : MvPolynomial (Option (Fin (d + 1))) ℚ,
      MvPolynomial.eval (fun _ : Option (Fin (d + 1)) => (2 : ℚ)) p ≠ 0 →
      algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F p ≠ 0 := by
    intro p hp hz
    rw [← map_zero (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F)] at hz
    have hp0 := IsFractionRing.injective (MvPolynomial (Option (Fin (d + 1))) ℚ) F hz
    rw [hp0, map_zero] at hp; exact hp rfl
  have ht1 : t ≠ 1 := by
    intro h
    have hsub : algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none - 1) = 0 := by
      rw [map_sub, map_one]; exact sub_eq_zero.mpr h
    exact hne_of_eval_pos (MvPolynomial.X none - 1) (by norm_num) hsub
  have hqfact_pos : ∀ u_poly : MvPolynomial (Option (Fin (d + 1))) ℚ,
      0 < MvPolynomial.eval (fun _ : Option (Fin (d + 1)) => (2 : ℚ)) u_poly →
      ∀ m : ℕ, qFactK m (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F u_poly) ≠ 0 := by
    intro u_poly hu m
    have hmap : qFactK m (algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F u_poly) =
        algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F
          (∏ j ∈ Finset.range m, ∑ i ∈ Finset.range (j + 1), u_poly ^ i) := by
      simp [qFactK]
    rw [hmap]
    refine hne_of_eval_pos _ (ne_of_gt ?_)
    rw [map_prod]
    refine Finset.prod_pos fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_pos (fun i _ => by rw [map_pow]; exact pow_pos hu i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩
  have hfact_t : ∀ m ≤ d + 1, qFactK m t ≠ 0 := fun m _ => hqfact_pos (MvPolynomial.X none) (by norm_num) m
  have hfact_q : ∀ m ≤ d + 1, qFactK m (t + 1) ≠ 0 := fun m _ => by
    have heq : t + 1 = algebraMap (MvPolynomial (Option (Fin (d + 1))) ℚ) F (MvPolynomial.X none + 1) := by simp [t]
    rw [heq]; exact hqfact_pos (MvPolynomial.X none + 1) (by norm_num) m
  have hexp := hlP_twoCol_expansion (by omega) hsum_rs y hy_inj hy_ne t ht1 hfact_t hfact_q
  rw [← hlam_eq] at hexp
  exact hexp

end Arxiv261041155H2

theorem OMA.solution : OMA.R_arxiv_2610_41155_R1.H2 :=
  Arxiv261041155H2.main_H2
