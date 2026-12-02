import OMAStatements.S_oeis_a032250

open scoped BigOperators
open PowerSeries OMA.S_oeis_a032250

namespace OMA.OeisA032250

/-! ### Section 1: Power series coefficients of `ff` -/

private lemma coeff_X_pow_mul {R : Type*} [Semiring R] (m n : ℕ) (φ : PowerSeries R) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries R) ^ m * φ) =
      if m ≤ n then PowerSeries.coeff (n - m) φ else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hmn : m ≤ n
  · rw [if_pos hmn, Finset.sum_eq_single (m, n - m)]
    · simp
    · intro p hp hne
      have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp1 : p.1 ≠ m := by
        intro h1
        apply hne
        ext
        · exact h1
        · omega
      simp [PowerSeries.coeff_X_pow, hp1]
    · intro hnot
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hmn)) hnot
  · rw [if_neg hmn]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ m := by omega
    simp [PowerSeries.coeff_X_pow, hp1]

private lemma one_sub_X_pow_mul_negBinom (m : ℕ) (hm : 0 < m) :
    ∀ r : ℕ,
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (r + 1) *
        PowerSeries.mk (fun n => if m ∣ n then (Nat.choose (n / m + r) r : ℚ) else 0) = 1
  | 0 => by
    ext n
    rw [pow_one, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, coeff_X_pow_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hn0 : n = 0
    · subst hn0
      simp [Nat.not_le.mpr hm]
    · rw [if_neg hn0]
      by_cases hdvd : m ∣ n
      · have hle : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
        have hdvd' : m ∣ n - m := (Nat.dvd_sub_iff_left hle (dvd_refl m)).mpr hdvd
        simp [hdvd, hle, hdvd']
      · by_cases hle : m ≤ n
        · have hdvd' : ¬ m ∣ n - m := fun h => hdvd ((Nat.dvd_sub_iff_left hle (dvd_refl m)).mp h)
          simp [hdvd, hle, hdvd']
        · simp [hdvd, hle]
  | r + 1 => by
    have hstep :
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) *
          PowerSeries.mk (fun n => if m ∣ n then (Nat.choose (n / m + (r + 1)) (r + 1) : ℚ) else 0) =
        PowerSeries.mk (fun n => if m ∣ n then (Nat.choose (n / m + r) r : ℚ) else 0) := by
      ext n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, coeff_X_pow_mul,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      by_cases hdvd : m ∣ n
      · rw [if_pos hdvd, if_pos hdvd]
        by_cases hle : m ≤ n
        · rw [if_pos hle]
          have hdvd' : m ∣ n - m := (Nat.dvd_sub_iff_left hle (dvd_refl m)).mpr hdvd
          rw [if_pos hdvd']
          rcases hdvd with ⟨j, rfl⟩
          have hj : 1 ≤ j := by
            rcases j with _ | j
            · simp at hle; omega
            · omega
          have hdiv1 : m * j / m = j := Nat.mul_div_cancel_left j hm
          have hdiv2 : (m * j - m) / m = j - 1 := by
            have heq : m * j - m = m * (j - 1) := by
              rw [Nat.mul_sub_left_distrib, mul_one]
            rw [heq, Nat.mul_div_cancel_left _ hm]
          rw [hdiv1, hdiv2]
          have hpas : Nat.choose (j + (r + 1)) (r + 1) =
              Nat.choose (j + r) r + Nat.choose (j - 1 + (r + 1)) (r + 1) := by
            have h1 : j + (r + 1) = (j + r) + 1 := by omega
            have h2 : j - 1 + (r + 1) = j + r := by omega
            rw [h1, h2, Nat.choose_succ_succ]
          push_cast [hpas]
          ring
        · rw [if_neg hle, sub_zero]
          have hn0 : n = 0 := by
            rcases hdvd with ⟨j, rfl⟩
            rcases j with _ | j
            · simp
            · have : m ≤ m * (j + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos j)
              omega
          subst hn0
          simp
      · rw [if_neg hdvd, if_neg hdvd]
        by_cases hle : m ≤ n
        · have hdvd' : ¬ m ∣ n - m := fun h => hdvd ((Nat.dvd_sub_iff_left hle (dvd_refl m)).mp h)
          simp [hle, hdvd']
        · simp [hle]
    calc
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (r + 1 + 1) *
          PowerSeries.mk (fun n => if m ∣ n then (Nat.choose (n / m + (r + 1)) (r + 1) : ℚ) else 0)
          = (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (r + 1) *
              ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m) *
                PowerSeries.mk (fun n => if m ∣ n then
                  (Nat.choose (n / m + (r + 1)) (r + 1) : ℚ) else 0)) := by
            rw [pow_succ, mul_assoc]
      _ = (1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (r + 1) *
            PowerSeries.mk (fun n => if m ∣ n then (Nat.choose (n / m + r) r : ℚ) else 0) := by
            rw [hstep]
      _ = 1 := one_sub_X_pow_mul_negBinom m hm r

private lemma inv_one_sub_X_pow_pow {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ^ r)⁻¹ =
      PowerSeries.mk (fun n => if m ∣ n then (Nat.choose (n / m + r - 1) (r - 1) : ℚ) else 0) := by
  cases r with
  | zero => exact absurd hr (Nat.lt_irrefl 0)
  | succ r' =>
    have hconst : PowerSeries.constantCoeff ((1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (r' + 1)) ≠ 0 := by
      rw [map_pow, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
        zero_pow (Nat.ne_of_gt hm), sub_zero, one_pow]
      exact one_ne_zero
    have hmul := one_sub_X_pow_mul_negBinom m hm r'
    have h := congrArg (((1 - (PowerSeries.X : PowerSeries ℚ) ^ m) ^ (r' + 1))⁻¹ * ·) hmul
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hconst, one_mul, mul_one] at h
    exact h.symm

private lemma choose_mul_div_identity {n k e : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (he_k : e ∣ k) (he_n : e ∣ n) :
    (1 / (k : ℚ)) * (Nat.choose ((n - k) / e + k / e - 1) (k / e - 1) : ℚ) =
      (1 / (n : ℚ)) * (Nat.choose (n / e) (k / e) : ℚ) := by
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_k hk
  have hke_pos : 0 < k / e := Nat.div_pos (Nat.le_of_dvd hk he_k) he_pos
  have hne_pos : 0 < n / e := Nat.div_pos (Nat.le_of_dvd (by omega) he_n) he_pos
  have hsub : (n - k) / e + k / e = n / e := by
    rcases he_k with ⟨a, rfl⟩
    rcases he_n with ⟨b, rfl⟩
    have hab : a ≤ b := Nat.le_of_mul_le_mul_left hkn he_pos
    have hdiff : e * b - e * a = e * (b - a) := (Nat.mul_sub_left_distrib e b a).symm
    rw [hdiff, Nat.mul_div_cancel_left _ he_pos, Nat.mul_div_cancel_left _ he_pos,
      Nat.mul_div_cancel_left _ he_pos]
    omega
  rw [hsub]
  have hnat : (n / e) * Nat.choose (n / e - 1) (k / e - 1) = (k / e) * Nat.choose (n / e) (k / e) := by
    have h1 := Nat.add_one_mul_choose_eq (n / e - 1) (k / e - 1)
    rw [Nat.sub_add_cancel hne_pos, Nat.sub_add_cancel hke_pos] at h1
    linarith
  have hnat2 : n * Nat.choose (n / e - 1) (k / e - 1) = k * Nat.choose (n / e) (k / e) := by
    have h1 := congrArg (e * ·) hnat
    have he1 : e * (n / e) = n := Nat.mul_div_cancel' he_n
    have he2 : e * (k / e) = k := Nat.mul_div_cancel' he_k
    calc
      n * Nat.choose (n / e - 1) (k / e - 1)
          = e * ((n / e) * Nat.choose (n / e - 1) (k / e - 1)) := by rw [← mul_assoc, he1]
      _ = e * ((k / e) * Nat.choose (n / e) (k / e)) := h1
      _ = k * Nat.choose (n / e) (k / e) := by rw [← mul_assoc, he2]
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq : (n : ℚ) * (Nat.choose (n / e - 1) (k / e - 1) : ℚ) =
      (k : ℚ) * (Nat.choose (n / e) (k / e) : ℚ) := by
    exact_mod_cast hnat2
  field_simp [hk0, hn0]
  linarith

private lemma coeff_ff_X_pow {k d n : ℕ} (hk : 0 < k) (hd : 0 < d) :
    PowerSeries.coeff n (ff k ((PowerSeries.X : PowerSeries ℚ) ^ d)) =
      if d ∣ n ∧ d * k ≤ n then
        (1 / 2 : ℚ) *
          ((1 / ((n / d : ℕ) : ℚ)) *
              ∑ e ∈ (Nat.gcd (n / d) k).divisors,
                (Nat.totient e : ℚ) * (Nat.choose ((n / d) / e) (k / e) : ℚ) -
            (Nat.choose (((n / d) - k) / 2 + k / 2) (k / 2) : ℚ))
      else 0 := by
  unfold ff
  rw [mul_assoc, PowerSeries.coeff_C_mul, ← pow_mul, coeff_X_pow_mul]
  by_cases hle : d * k ≤ n
  · rw [if_pos hle, map_sub, PowerSeries.coeff_C_mul, map_sum]
    have hsum :
        ∑ e ∈ k.divisors,
          PowerSeries.coeff (n - d * k)
            (PowerSeries.C (Nat.totient e : ℚ) * (((1 - (X ^ d) ^ e) ^ (k / e))⁻¹)) =
        if d ∣ n then
          ((k : ℚ) / ((n / d : ℕ) : ℚ)) *
            ∑ e ∈ (Nat.gcd (n / d) k).divisors,
              (Nat.totient e : ℚ) * (Nat.choose ((n / d) / e) (k / e) : ℚ)
        else 0 := by
      have hterm : ∀ e ∈ k.divisors,
          PowerSeries.coeff (n - d * k)
            (PowerSeries.C (Nat.totient e : ℚ) * (((1 - (X ^ d) ^ e) ^ (k / e))⁻¹)) =
          if d * e ∣ n then
            (Nat.totient e : ℚ) * (Nat.choose ((n - d * k) / (d * e) + k / e - 1) (k / e - 1) : ℚ)
          else 0 := by
        intro e he
        have he_dvd : e ∣ k := Nat.dvd_of_mem_divisors he
        have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hk
        have hke_pos : 0 < k / e := Nat.div_pos (Nat.le_of_dvd hk he_dvd) he_pos
        rw [PowerSeries.coeff_C_mul, ← pow_mul,
          inv_one_sub_X_pow_pow (Nat.mul_pos hd he_pos) hke_pos, PowerSeries.coeff_mk]
        have hde_dvd_dk : d * e ∣ d * k := mul_dvd_mul_left d he_dvd
        have hiff : d * e ∣ n - d * k ↔ d * e ∣ n :=
          Nat.dvd_sub_iff_left hle hde_dvd_dk
        by_cases hde : d * e ∣ n
        · rw [if_pos (hiff.mpr hde), if_pos hde]
        · rw [if_neg (fun h => hde (hiff.mp h)), if_neg hde, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hdn : d ∣ n
      · rw [if_pos hdn]
        set n' := n / d
        have hn_eq : n = d * n' := (Nat.mul_div_cancel' hdn).symm
        have hkn' : k ≤ n' := by
          rw [hn_eq] at hle
          exact Nat.le_of_mul_le_mul_left hle hd
        have hn'_pos : 0 < n' := lt_of_lt_of_le hk hkn'
        rw [Finset.mul_sum]
        have hsub : (Nat.gcd n' k).divisors ⊆ k.divisors := by
          intro e he
          rw [Nat.mem_divisors] at he ⊢
          exact ⟨dvd_trans he.1 (Nat.gcd_dvd_right n' k), Nat.ne_of_gt hk⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun e he => ?_
          have he_g : e ∣ Nat.gcd n' k := Nat.dvd_of_mem_divisors he
          have he_n' : e ∣ n' := dvd_trans he_g (Nat.gcd_dvd_left n' k)
          have he_k : e ∣ k := dvd_trans he_g (Nat.gcd_dvd_right n' k)
          have hde_n : d * e ∣ n := by
            rw [hn_eq]
            exact mul_dvd_mul_left d he_n'
          rw [if_pos hde_n]
          have hdiv_eq : (n - d * k) / (d * e) = (n' - k) / e := by
            rw [hn_eq, ← Nat.mul_sub_left_distrib, Nat.mul_div_mul_left _ _ hd]
          rw [hdiv_eq]
          have hid := choose_mul_div_identity hk hkn' he_k he_n'
          have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
          have hn'0 : (n' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn'_pos)
          have hid2 : (Nat.choose ((n' - k) / e + k / e - 1) (k / e - 1) : ℚ) =
              ((k : ℚ) / (n' : ℚ)) * (Nat.choose (n' / e) (k / e) : ℚ) := by
            field_simp [hk0, hn'0] at hid ⊢
            linarith
          rw [hid2]
          ring
        · intro e he hnot
          have he_k : e ∣ k := Nat.dvd_of_mem_divisors he
          have hndvd : ¬ d * e ∣ n := by
            intro hde
            apply hnot
            rw [Nat.mem_divisors]
            refine ⟨Nat.dvd_gcd ?_ he_k, Nat.ne_of_gt (Nat.gcd_pos_of_pos_right n' hk)⟩
            rw [hn_eq] at hde
            exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hd)).mp hde
          rw [if_neg hndvd]
      · rw [if_neg hdn]
        refine Finset.sum_eq_zero fun e _ => ?_
        have hndvd : ¬ d * e ∣ n := fun h => hdn (dvd_trans (dvd_mul_right d e) h)
        rw [if_neg hndvd]
    have hrefl :
        PowerSeries.coeff (n - d * k)
          ((1 + (X : PowerSeries ℚ) ^ d) * (((1 - (X ^ d) ^ 2) ^ (k / 2 + 1))⁻¹)) =
        if d ∣ n then (Nat.choose (((n / d) - k) / 2 + k / 2) (k / 2) : ℚ) else 0 := by
      rw [add_mul, one_mul, map_add, ← pow_mul,
        inv_one_sub_X_pow_pow (Nat.mul_pos hd (by decide : 0 < 2)) (Nat.succ_pos _),
        PowerSeries.coeff_mk, coeff_X_pow_mul, PowerSeries.coeff_mk]
      have hsub_add : ∀ a : ℕ, a + (k / 2 + 1) - 1 = a + k / 2 := fun a => by omega
      simp only [hsub_add, Nat.succ_sub_one]
      by_cases hdn : d ∣ n
      · rw [if_pos hdn]
        set n' := n / d
        have hn_eq : n = d * n' := (Nat.mul_div_cancel' hdn).symm
        have hkn' : k ≤ n' := by
          rw [hn_eq] at hle
          exact Nat.le_of_mul_le_mul_left hle hd
        have hdiff_eq : n - d * k = d * (n' - k) := by
          rw [hn_eq, Nat.mul_sub_left_distrib]
        rw [hdiff_eq]
        by_cases hpar : 2 ∣ (n' - k)
        · have h2d : d * 2 ∣ d * (n' - k) := mul_dvd_mul_left d hpar
          rw [if_pos h2d]
          have hdiv : d * (n' - k) / (d * 2) = (n' - k) / 2 :=
            Nat.mul_div_mul_left _ _ hd
          rw [hdiv]
          by_cases hd_le : d ≤ d * (n' - k)
          · rw [if_pos hd_le]
            have hnot : ¬ d * 2 ∣ d * (n' - k) - d := by
              intro h
              have hsub2 : d * (n' - k) - d = d * (n' - k - 1) := by
                symm; rw [Nat.mul_sub_left_distrib, mul_one]
              rw [hsub2] at h
              have h2' : 2 ∣ n' - k - 1 := (mul_dvd_mul_iff_left (Nat.ne_of_gt hd)).mp h
              have hpos : 1 ≤ n' - k := by
                rcases hpar with ⟨t, ht⟩
                rcases t with _ | t
                · simp [ht] at hd_le; omega
                · omega
              omega
            rw [if_neg hnot, add_zero]
          · rw [if_neg hd_le, add_zero]
        · have hnot2d : ¬ d * 2 ∣ d * (n' - k) := fun h =>
            hpar ((mul_dvd_mul_iff_left (Nat.ne_of_gt hd)).mp h)
          rw [if_neg hnot2d, zero_add]
          have hpos : 1 ≤ n' - k := by omega
          have hd_le : d ≤ d * (n' - k) := Nat.le_mul_of_pos_right d hpos
          rw [if_pos hd_le]
          have hsub2 : d * (n' - k) - d = d * (n' - k - 1) := by
            symm; rw [Nat.mul_sub_left_distrib, mul_one]
          rw [hsub2]
          have h2' : 2 ∣ n' - k - 1 := by omega
          have h2d' : d * 2 ∣ d * (n' - k - 1) := mul_dvd_mul_left d h2'
          rw [if_pos h2d', Nat.mul_div_mul_left _ _ hd]
          have heq : (n' - k - 1) / 2 = (n' - k) / 2 := by omega
          rw [heq]
      · rw [if_neg hdn]
        have hnot1 : ¬ d * 2 ∣ n - d * k := by
          intro h
          have hd1 : d ∣ n - d * k := dvd_trans (dvd_mul_right d 2) h
          exact hdn ((Nat.dvd_sub_iff_left hle (dvd_mul_right d k)).mp hd1)
        rw [if_neg hnot1, zero_add]
        by_cases hd_le : d ≤ n - d * k
        · rw [if_pos hd_le]
          have hnot2 : ¬ d * 2 ∣ n - d * k - d := by
            intro h
            have hd1 : d ∣ n - d * k - d := dvd_trans (dvd_mul_right d 2) h
            have hd2 : d ∣ n - d * k := (Nat.dvd_sub_iff_left hd_le (dvd_refl d)).mp hd1
            exact hdn ((Nat.dvd_sub_iff_left hle (dvd_mul_right d k)).mp hd2)
          rw [if_neg hnot2]
        · rw [if_neg hd_le]
    rw [hsum, hrefl]
    by_cases hdn : d ∣ n
    · rw [if_pos hdn, if_pos hdn, if_pos ⟨hdn, hle⟩]
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      field_simp [hk0]
    · rw [if_neg hdn, if_neg hdn, if_neg (fun h => hdn h.1)]
      ring
  · rw [if_neg hle, if_neg (fun h => hle h.2), mul_zero]

/-! ### Section 2: Dihedral operations and Burnside fixed-point counts -/

private lemma rot_subset {n r : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    rot n r S ⊆ Finset.range n := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact Finset.mem_range.mpr (Nat.mod_lt _ hn)

private lemma refl_subset {n r : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    refl n r S ⊆ Finset.range n := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact Finset.mem_range.mpr (Nat.mod_lt _ hn)

private lemma rot_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    rot n 0 S = S := by
  ext x
  simp only [rot, Finset.mem_image, add_zero]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (hS hi))]
  · intro hx
    exact ⟨x, hx, Nat.mod_eq_of_lt (Finset.mem_range.mp (hS hx))⟩

private lemma rot_mod {n r : ℕ} (S : Finset ℕ) :
    rot n (r % n) S = rot n r S := by
  ext x
  simp only [rot, Finset.mem_image, Nat.add_mod_mod]

private lemma rot_add {n r1 r2 : ℕ} (S : Finset ℕ) :
    rot n r1 (rot n r2 S) = rot n ((r1 + r2) % n) S := by
  ext x
  simp only [rot, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc, add_comm r2 r1]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i + r2) % n, ⟨i, hi, rfl⟩, ?_⟩
    rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc, add_comm r2 r1]

private lemma refl_mod {n r : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    OMA.S_oeis_a032250.refl n (r % n) S = OMA.S_oeis_a032250.refl n r S := by
  ext x
  simp only [OMA.S_oeis_a032250.refl, Finset.mem_image]
  constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨i, hi, ?_⟩
  · have hi_lt : i < n := Finset.mem_range.mp (hS hi)
    have h1 : r % n + n - i = r % n + (n - i) := by omega
    have h2 : r + n - i = r + (n - i) := by omega
    rw [h1, h2, Nat.mod_add_mod]
  · have hi_lt : i < n := Finset.mem_range.mp (hS hi)
    have h1 : r % n + n - i = r % n + (n - i) := by omega
    have h2 : r + n - i = r + (n - i) := by omega
    rw [h1, h2, Nat.mod_add_mod]

private lemma rot_refl {n r1 r2 : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    rot n r1 (OMA.S_oeis_a032250.refl n r2 S) = OMA.S_oeis_a032250.refl n ((r1 + r2) % n) S := by
  ext x
  simp only [rot, OMA.S_oeis_a032250.refl, Finset.mem_image]
  have hmod : ∀ i ∈ S, ((r2 + n - i) % n + r1) % n = ((r1 + r2) % n + n - i) % n := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp (hS hi)
    have h1 : r2 + n - i = r2 + (n - i) := by omega
    have h2 : (r1 + r2) % n + n - i = (r1 + r2) % n + (n - i) := by omega
    rw [Nat.mod_add_mod, h1, h2, Nat.mod_add_mod]
    congr 1
    omega
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (hmod i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(r2 + n - i) % n, ⟨i, hi, rfl⟩, hmod i hi⟩

private lemma refl_refl {n r1 r2 : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    OMA.S_oeis_a032250.refl n r1 (OMA.S_oeis_a032250.refl n r2 S) =
      rot n ((r1 + n - r2 % n) % n) S := by
  ext x
  simp only [rot, OMA.S_oeis_a032250.refl, Finset.mem_image]
  have hmod : ∀ i ∈ S,
      (r1 + n - (r2 + n - i) % n) % n = (i + (r1 + n - r2 % n) % n) % n := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp (hS hi)
    have hlt1 : (r2 + n - i) % n < n := Nat.mod_lt _ hn
    have hlt2 : r2 % n < n := Nat.mod_lt _ hn
    have hz : ((r1 + n - (r2 + n - i) % n : ℕ) : ZMod n) =
        ((i + (r1 + n - r2 % n) % n : ℕ) : ZMod n) := by
      have h1 : ((r2 + n - i) % n : ZMod n) = (r2 : ZMod n) - (i : ZMod n) := by
        rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
      have h2 : ((r2 % n : ℕ) : ZMod n) = (r2 : ZMod n) := ZMod.natCast_mod r2 n
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, h1,
        Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
        add_zero, h2]
      ring
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (hmod i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(r2 + n - i) % n, ⟨i, hi, rfl⟩, hmod i hi⟩

private lemma refl_rot {n r1 r2 : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    OMA.S_oeis_a032250.refl n r1 (rot n r2 S) =
      OMA.S_oeis_a032250.refl n ((r1 + n - r2 % n) % n) S := by
  ext x
  simp only [rot, OMA.S_oeis_a032250.refl, Finset.mem_image]
  have hmod : ∀ i ∈ S,
      (r1 + n - (i + r2) % n) % n = ((r1 + n - r2 % n) % n + n - i) % n := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp (hS hi)
    have hlt1 : (i + r2) % n < n := Nat.mod_lt _ hn
    have hlt2 : r2 % n < n := Nat.mod_lt _ hn
    have hz : ((r1 + n - (i + r2) % n : ℕ) : ZMod n) =
        (((r1 + n - r2 % n) % n + n - i : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod,
        Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
        ZMod.natCast_mod]
      ring
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hv := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
  constructor
  · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (hmod i hi).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(i + r2) % n, ⟨i, hi, rfl⟩, hmod i hi⟩

private lemma card_rot {n r : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    (rot n r S).card = S.card := by
  unfold rot
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  dsimp only at hij
  have hi_lt : i < n := Finset.mem_range.mp (hS hi)
  have hj_lt : j < n := Finset.mem_range.mp (hS hj)
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hz : ((i + r : ℕ) : ZMod n) = ((j + r : ℕ) : ZMod n) := by
    rw [← ZMod.natCast_mod (i + r) n, ← ZMod.natCast_mod (j + r) n, hij]
  rw [Nat.cast_add, Nat.cast_add] at hz
  have hijz : (i : ZMod n) = (j : ZMod n) := add_right_cancel hz
  have hv := congrArg ZMod.val hijz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hv
  exact hv

private lemma card_refl {n r : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    (OMA.S_oeis_a032250.refl n r S).card = S.card := by
  unfold OMA.S_oeis_a032250.refl
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  dsimp only at hij
  have hi_lt : i < n := Finset.mem_range.mp (hS hi)
  have hj_lt : j < n := Finset.mem_range.mp (hS hj)
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hz : ((r + n - i : ℕ) : ZMod n) = ((r + n - j : ℕ) : ZMod n) := by
    rw [← ZMod.natCast_mod (r + n - i) n, ← ZMod.natCast_mod (r + n - j) n, hij]
  rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
    Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero] at hz
  have hijz : (i : ZMod n) = (j : ZMod n) := sub_right_inj.mp hz
  have hv := congrArg ZMod.val hijz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hv
  exact hv

private lemma rot_iter_eq_self {n r : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (h : rot n r S = S) : ∀ m : ℕ, rot n (m * r) S = S
  | 0 => by simpa using rot_zero hS
  | m + 1 => by
    rw [Nat.succ_mul, add_comm, ← rot_mod, ← rot_add, rot_iter_eq_self hS h m, h]

private lemma rot_eq_self_iff_gcd {n r : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    rot n r S = S ↔ rot n (Nat.gcd r n) S = S := by
  set g := Nat.gcd r n
  constructor
  · intro hr
    have hbez : (g : ℤ) = (r : ℤ) * Nat.gcdA r n + (n : ℤ) * Nat.gcdB r n :=
      Nat.gcd_eq_gcd_ab r n
    have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr hn
    set u : ℕ := (Nat.gcdA r n % (n : ℤ)).toNat
    have hu_cast : (u : ℤ) = Nat.gcdA r n % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hn_pos))
    have hmod : (u * r) % n = g % n := by
      have hz : ((u * r : ℕ) : ZMod n) = (g : ZMod n) := by
        have h1 : ((u : ℤ) : ZMod n) = (Nat.gcdA r n : ZMod n) := by
          rw [hu_cast]
          have := Int.emod_add_mul_ediv (Nat.gcdA r n) (n : ℤ)
          have hz' := congrArg (Int.cast : ℤ → ZMod n) this
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
            add_zero] at hz'
          exact hz'
        have hz_bez := congrArg (Int.cast : ℤ → ZMod n) hbez
        simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
          add_zero] at hz_bez
        rw [Nat.cast_mul, ← Int.cast_natCast u, h1, mul_comm, ← hz_bez]
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    have h1 := rot_iter_eq_self hS hr u
    rw [← rot_mod, hmod, rot_mod] at h1
    exact h1
  · intro hg
    have hdvd : g ∣ r := Nat.gcd_dvd_left r n
    rcases hdvd with ⟨m, hm⟩
    rw [hm, mul_comm]
    exact rot_iter_eq_self hS hg m

private lemma rot_dvd_iff_mem_mod {n g : ℕ} (hn : 0 < n) (hg : g ∣ n)
    {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    rot n g S = S ↔ ∀ i < n, i ∈ S ↔ i % g ∈ S := by
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  constructor
  · intro hrot
    have hstep : ∀ q j, q * g + j < n → (q * g + j ∈ S ↔ j ∈ S) := by
      intro q
      induction q with
      | zero => intro j _; simp
      | succ q ih =>
        intro j hlt
        have hlt1 : q * g + j < n := by nlinarith
        have hmem_rot : q * g + j ∈ S ↔ (q * g + j + g) % n ∈ S := by
          constructor
          · intro hmem
            rw [← hrot]
            exact Finset.mem_image.mpr ⟨q * g + j, hmem, rfl⟩
          · intro hmem
            rw [← hrot] at hmem
            rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
            have hx_lt : x < n := Finset.mem_range.mp (hS hx)
            have hadd_lt : q * g + j + g < n := by
              calc
                q * g + j + g = (q + 1) * g + j := by ring
                _ < n := hlt
            rw [Nat.mod_eq_of_lt hadd_lt] at hxeq
            by_cases hxg : x + g < n
            · rw [Nat.mod_eq_of_lt hxg] at hxeq
              have : x = q * g + j := by omega
              rwa [← this]
            · have hxg2 : (x + g) % n = x + g - n := by
                have hlt2 : x + g < 2 * n := by
                  have : g ≤ n := Nat.le_of_dvd hn hg
                  omega
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hxg2] at hxeq
              omega
        have heq : (q + 1) * g + j = (q * g + j + g) % n := by
          have h1 : (q + 1) * g + j = q * g + j + g := by ring
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        rw [heq, ← hmem_rot, ih j hlt1]
    intro i hi
    have hdiv : i = (i / g) * g + i % g := by
      rw [mul_comm]
      exact (Nat.div_add_mod i g).symm
    have hlt : (i / g) * g + i % g < n := by rwa [← hdiv]
    conv_lhs => rw [hdiv]
    exact hstep (i / g) (i % g) hlt
  · intro hper
    ext x
    simp only [rot, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi_lt : i < n := Finset.mem_range.mp (hS hi)
      have hmod_lt : (i + g) % n < n := Nat.mod_lt _ hn
      have hmod_g : ((i + g) % n) % g = i % g := by
        rw [Nat.mod_mod_of_dvd _ hg, Nat.add_mod_right]
      rw [hper ((i + g) % n) hmod_lt, hmod_g, ← hper i hi_lt]
      exact hi
    · intro hx
      have hx_lt : x < n := Finset.mem_range.mp (hS hx)
      let y := (x + n - g) % n
      have hy_lt : y < n := Nat.mod_lt _ hn
      have hg_le : g ≤ n := Nat.le_of_dvd hn hg
      have hxy : (y + g) % n = x := by
        dsimp only [y]
        rw [Nat.mod_add_mod]
        have h1 : x + n - g + g = x + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
      have hyg : y % g = x % g := by
        have h1 := congrArg (· % g) hxy
        rw [Nat.mod_mod_of_dvd _ hg, Nat.add_mod_right] at h1
        exact h1
      refine ⟨y, ?_, hxy⟩
      rw [hper y hy_lt, hyg, ← hper x hx_lt]
      exact hx

private def repeatSet (g e : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (Finset.range e).biUnion (fun q => T.image (fun j => q * g + j))

private lemma repeatSet_mem {g e : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range g)
    {x : ℕ} :
    x ∈ repeatSet g e T ↔ x < e * g ∧ x % g ∈ T := by
  simp only [repeatSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, j, hj, rfl⟩
    have hj_lt : j < g := Finset.mem_range.mp (hT hj)
    refine ⟨?_, ?_⟩
    · calc
        q * g + j < q * g + g := Nat.add_lt_add_left hj_lt _
        _ = (q + 1) * g := by ring
        _ ≤ e * g := Nat.mul_le_mul_right g hq
    · rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj_lt]
  · rintro ⟨hlt, hmod⟩
    refine ⟨x / g, ?_, x % g, hmod, ?_⟩
    · exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    · rw [mul_comm]
      exact Nat.div_add_mod x g

private lemma repeatSet_card {g e : ℕ} (hg : 0 < g) {T : Finset ℕ} (hT : T ⊆ Finset.range g) :
    (repeatSet g e T).card = e * T.card := by
  unfold repeatSet
  rw [Finset.card_biUnion]
  · have hterm : ∀ q ∈ Finset.range e, (T.image (fun j => q * g + j)).card = T.card := by
      intro q _
      apply Finset.card_image_of_injective
      intro a b hab
      exact Nat.add_left_cancel hab
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro q1 _ q2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j2, hj2, hxeq⟩
    have hj1_lt : j1 < g := Finset.mem_range.mp (hT hj1)
    have hj2_lt : j2 < g := Finset.mem_range.mp (hT hj2)
    have hq1 : (q1 * g + j1) / g = q1 := by
      rw [mul_comm q1 g, Nat.mul_add_div hg, Nat.div_eq_of_lt hj1_lt, add_zero]
    have hq2 : (q2 * g + j2) / g = q2 := by
      rw [mul_comm q2 g, Nat.mul_add_div hg, Nat.div_eq_of_lt hj2_lt, add_zero]
    exact hne (by rw [← hq1, ← hq2, hxeq])

private lemma card_fix_rot_dvd {n g k : ℕ} (hn : 0 < n) (hg : g ∣ n) :
    (((Finset.range n).powersetCard k).filter (fun S => rot n g S = S)).card =
      if n / g ∣ k then Nat.choose g (k / (n / g)) else 0 := by
  set e := n / g
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  have hge : e * g = n := Nat.div_mul_cancel hg
  have he_pos : 0 < e := by
    rcases eq_or_ne e 0 with h0 | hne
    · rw [h0, zero_mul] at hge; omega
    · exact Nat.pos_of_ne_zero hne
  by_cases hek : e ∣ k
  · rw [if_pos hek]
    conv_rhs => rw [← Finset.card_range g, ← Finset.card_powersetCard]
    apply Finset.card_bij (fun S _ => S.filter (· < g))
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      rw [Finset.mem_powersetCard]
      have hsub : S.filter (· < g) ⊆ Finset.range g := by
        intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      have hrep : S = repeatSet g e (S.filter (· < g)) := by
        ext x
        rw [repeatSet_mem hsub, hge, Finset.mem_filter]
        constructor
        · intro hx
          have hx_lt : x < n := Finset.mem_range.mp (hS.1.1 hx)
          exact ⟨hx_lt, ((rot_dvd_iff_mem_mod hn hg hS.1.1).mp hS.2 x hx_lt).mp hx,
            Nat.mod_lt _ hg_pos⟩
        · rintro ⟨hx_lt, hmod, _⟩
          exact ((rot_dvd_iff_mem_mod hn hg hS.1.1).mp hS.2 x hx_lt).mpr hmod
      have hcard := congrArg Finset.card hrep
      rw [hS.1.2, repeatSet_card hg_pos hsub] at hcard
      refine ⟨hsub, ?_⟩
      have hmul : e * (k / e) = e * (S.filter (· < g)).card := by
        rw [Nat.mul_div_cancel' hek, hcard]
      exact (Nat.mul_left_cancel he_pos hmul).symm
    · intro S1 hS1 S2 hS2 heq
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS1 hS2
      ext x
      by_cases hx : x < n
      · rw [(rot_dvd_iff_mem_mod hn hg hS1.1.1).mp hS1.2 x hx,
          (rot_dvd_iff_mem_mod hn hg hS2.1.1).mp hS2.2 x hx]
        have hlt : x % g < g := Nat.mod_lt _ hg_pos
        have h1 : x % g ∈ S1.filter (· < g) ↔ x % g ∈ S2.filter (· < g) := by rw [heq]
        simpa [Finset.mem_filter, hlt] using h1
      · constructor <;> intro hmem <;>
          exact absurd (Finset.mem_range.mp (by first | exact hS1.1.1 hmem | exact hS2.1.1 hmem)) hx
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      refine ⟨repeatSet g e T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hsub : repeatSet g e T ⊆ Finset.range n := by
          intro x hx
          rw [repeatSet_mem hT.1, hge] at hx
          exact Finset.mem_range.mpr hx.1
        refine ⟨⟨hsub, ?_⟩, ?_⟩
        · rw [repeatSet_card hg_pos hT.1, hT.2, Nat.mul_div_cancel' hek]
        · rw [rot_dvd_iff_mem_mod hn hg hsub]
          intro i hi
          rw [repeatSet_mem hT.1, repeatSet_mem hT.1, hge]
          have hlt : i % g < n := lt_of_lt_of_le (Nat.mod_lt _ hg_pos) (Nat.le_of_dvd hn hg)
          simp [hi, hlt]
      · ext x
        rw [Finset.mem_filter, repeatSet_mem hT.1, hge]
        constructor
        · rintro ⟨⟨_, hmod⟩, hxg⟩
          rwa [Nat.mod_eq_of_lt hxg] at hmod
        · intro hx
          have hxg : x < g := Finset.mem_range.mp (hT.1 hx)
          exact ⟨⟨lt_of_lt_of_le hxg (Nat.le_of_dvd hn hg), by rwa [Nat.mod_eq_of_lt hxg]⟩, hxg⟩
  · rw [if_neg hek, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hrot
    rw [Finset.mem_powersetCard] at hS
    have hsub : S.filter (· < g) ⊆ Finset.range g := fun x hx =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hrep : S = repeatSet g e (S.filter (· < g)) := by
      ext x
      rw [repeatSet_mem hsub, hge, Finset.mem_filter]
      constructor
      · intro hx
        have hx_lt : x < n := Finset.mem_range.mp (hS.1 hx)
        exact ⟨hx_lt, ((rot_dvd_iff_mem_mod hn hg hS.1).mp hrot x hx_lt).mp hx,
          Nat.mod_lt _ hg_pos⟩
      · rintro ⟨hx_lt, hmod, _⟩
        exact ((rot_dvd_iff_mem_mod hn hg hS.1).mp hrot x hx_lt).mpr hmod
    have hcard := congrArg Finset.card hrep
    rw [hS.2, repeatSet_card hg_pos hsub] at hcard
    exact hek ⟨(S.filter (· < g)).card, hcard⟩

private lemma card_gcd_eq {n g : ℕ} (hn : 0 < n) (hg : g ∣ n) :
    ((Finset.range n).filter (fun r => Nat.gcd r n = g)).card = Nat.totient (n / g) := by
  set e := n / g
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  have hge : g * e = n := Nat.mul_div_cancel' hg
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_bij (fun r _ => r / g)
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    have hgr : g ∣ r := hr.2 ▸ Nat.gcd_dvd_left r n
    refine ⟨?_, ?_⟩
    · exact Nat.div_lt_of_lt_mul (by rw [hge]; exact hr.1)
    · have h1 : Nat.gcd (g * (r / g)) (g * e) = g := by
        rw [Nat.mul_div_cancel' hgr, hge, hr.2]
      rw [Nat.gcd_mul_left] at h1
      have hmul : g * Nat.gcd (r / g) e = g * 1 := by simpa using h1
      rw [Nat.Coprime, Nat.gcd_comm]
      exact Nat.mul_left_cancel hg_pos hmul
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_filter] at hr1 hr2
    have hgr1 : g ∣ r1 := hr1.2 ▸ Nat.gcd_dvd_left r1 n
    have hgr2 : g ∣ r2 := hr2.2 ▸ Nat.gcd_dvd_left r2 n
    rw [← Nat.mul_div_cancel' hgr1, ← Nat.mul_div_cancel' hgr2, heq]
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨g * j, ?_, Nat.mul_div_cancel_left j hg_pos⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by rw [← hge]; exact Nat.mul_lt_mul_of_pos_left hj.1 hg_pos, ?_⟩
    rw [← hge, Nat.gcd_mul_left, hj.2.symm.gcd_eq_one, mul_one]

private lemma sum_fix_rot {n k : ℕ} (hn : 0 < n) (_hk : 0 < k) :
    (∑ r ∈ Finset.range n,
      (((Finset.range n).powersetCard k).filter (fun S => rot n r S = S)).card) =
    ∑ e ∈ (Nat.gcd n k).divisors, Nat.totient e * Nat.choose (n / e) (k / e) := by
  have h1 :
      (∑ r ∈ Finset.range n,
        (((Finset.range n).powersetCard k).filter (fun S => rot n r S = S)).card) =
      ∑ r ∈ Finset.range n,
        if n / Nat.gcd r n ∣ k then Nat.choose (Nat.gcd r n) (k / (n / Nat.gcd r n)) else 0 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfilt :
        ((Finset.range n).powersetCard k).filter (fun S => rot n r S = S) =
        ((Finset.range n).powersetCard k).filter (fun S => rot n (Nat.gcd r n) S = S) := by
      refine Finset.filter_congr fun S hS => ?_
      exact rot_eq_self_iff_gcd hn (Finset.mem_powersetCard.mp hS).1
    rw [hfilt, card_fix_rot_dvd hn (Nat.gcd_dvd_right r n)]
  rw [h1]
  have hmap : ∀ r ∈ Finset.range n, Nat.gcd r n ∈ n.divisors := fun r _ =>
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r n, Nat.ne_of_gt hn⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfib : ∀ g ∈ n.divisors,
      (∑ r ∈ (Finset.range n).filter (fun r => Nat.gcd r n = g),
        if n / Nat.gcd r n ∣ k then Nat.choose (Nat.gcd r n) (k / (n / Nat.gcd r n)) else 0) =
      Nat.totient (n / g) * (if n / g ∣ k then Nat.choose g (k / (n / g)) else 0) := by
    intro g hg
    have hg_dvd : g ∣ n := Nat.dvd_of_mem_divisors hg
    have hconst :
        (∑ r ∈ (Finset.range n).filter (fun r => Nat.gcd r n = g),
          if n / Nat.gcd r n ∣ k then Nat.choose (Nat.gcd r n) (k / (n / Nat.gcd r n)) else 0) =
        ∑ _ ∈ (Finset.range n).filter (fun r => Nat.gcd r n = g),
          if n / g ∣ k then Nat.choose g (k / (n / g)) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, card_gcd_eq hn hg_dvd]
  rw [Finset.sum_congr rfl hfib]
  have hreidx :
      (∑ g ∈ n.divisors,
        Nat.totient (n / g) * (if n / g ∣ k then Nat.choose g (k / (n / g)) else 0)) =
      ∑ e ∈ n.divisors,
        Nat.totient e * (if e ∣ k then Nat.choose (n / e) (k / e) else 0) := by
    apply Finset.sum_bij (fun g _ => n / g)
    · intro g hg
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg), Nat.ne_of_gt hn⟩
    · intro g1 hg1 g2 hg2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg1)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg2)
      have he_pos : 0 < n / g1 :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hg1))
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg1) hn)
      have hmul : g1 * (n / g1) = g2 * (n / g1) := by rw [h1, heq, h2]
      exact Nat.mul_right_cancel he_pos hmul
    · intro e he
      have he_dvd : e ∣ n := Nat.dvd_of_mem_divisors he
      refine ⟨n / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he_dvd, Nat.ne_of_gt hn⟩,
        Nat.div_div_self he_dvd (Nat.ne_of_gt hn)⟩
    · intro g hg
      have hg_dvd : g ∣ n := Nat.dvd_of_mem_divisors hg
      rw [Nat.div_div_self hg_dvd (Nat.ne_of_gt hn)]
  rw [hreidx]
  have hsub : (Nat.gcd n k).divisors ⊆ n.divisors := fun e he =>
    Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors he) (Nat.gcd_dvd_left n k),
      Nat.ne_of_gt hn⟩
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e he => ?_
    have hek : e ∣ k := dvd_trans (Nat.dvd_of_mem_divisors he) (Nat.gcd_dvd_right n k)
    rw [if_pos hek]
  · intro e he hnot
    have he_n : e ∣ n := Nat.dvd_of_mem_divisors he
    have hnot_k : ¬ e ∣ k := fun hek =>
      hnot (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd he_n hek,
        Nat.ne_of_gt (Nat.gcd_pos_of_pos_left k hn)⟩)
    rw [if_neg hnot_k, mul_zero]

private lemma card_fix_involution {n k : ℕ} (τ : ℕ → ℕ)
    (hτ_mem : ∀ i < n, τ i < n) (hτ_inv : ∀ i < n, τ (τ i) = i) :
    let Fix := (Finset.range n).filter (fun i => τ i = i)
    let Low := (Finset.range n).filter (fun i => i < τ i)
    (((Finset.range n).powersetCard k).filter (fun S => S.image τ = S)).card =
      ∑ j ∈ Finset.range (Fix.card + 1),
        if j ≤ k ∧ 2 ∣ (k - j) then
          Nat.choose Fix.card j * Nat.choose Low.card ((k - j) / 2)
        else 0 := by
  intro Fix Low
  have hsym : ∀ S ⊆ Finset.range n, S.image τ = S ↔ ∀ i < n, i ∈ S ↔ τ i ∈ S := by
    intro S hS
    constructor
    · intro himg i hi
      constructor
      · intro hmem
        rw [← himg]
        exact Finset.mem_image.mpr ⟨i, hmem, rfl⟩
      · intro hmem
        rw [← himg] at hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
        have hx_lt : x < n := Finset.mem_range.mp (hS hx)
        have : x = i := by
          have := congrArg τ hxeq
          rwa [hτ_inv x hx_lt, hτ_inv i hi] at this
        rwa [← this]
    · intro hiff
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (hiff i (Finset.mem_range.mp (hS hi))).mp hi
      · intro hx
        have hx_lt : x < n := Finset.mem_range.mp (hS hx)
        exact ⟨τ x, (hiff x hx_lt).mp hx, hτ_inv x hx_lt⟩
  have hpart : ∀ S ∈ ((Finset.range n).powersetCard k).filter (fun S => S.image τ = S),
      (S ∩ Fix).card ∈ Finset.range (Fix.card + 1) := by
    intro S _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right))
  rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hpart]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one]
  set F_j := (((Finset.range n).powersetCard k).filter (fun S => S.image τ = S)).filter
    (fun S => (S ∩ Fix).card = j)
  have hdecomp : ∀ S ∈ F_j,
      S = (S ∩ Fix) ∪ (S ∩ Low) ∪ (S ∩ Low).image τ ∧
      Disjoint (S ∩ Fix) (S ∩ Low) ∧
      Disjoint ((S ∩ Fix) ∪ (S ∩ Low)) ((S ∩ Low).image τ) ∧
      ((S ∩ Low).image τ).card = (S ∩ Low).card := by
    intro S hS
    have hS1 := (Finset.mem_filter.mp hS).1
    have hS_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS1).1
    have hS_img := (Finset.mem_filter.mp hS1).2
    have hS_iff := (hsym S hS_pc.1).mp hS_img
    have hd1 : Disjoint (S ∩ Fix) (S ∩ Low) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx1).2).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2
      omega
    have hd2 : Disjoint ((S ∩ Fix) ∪ (S ∩ Low)) ((S ∩ Low).image τ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
      have hy_low := Finset.mem_filter.mp (Finset.mem_inter.mp hy).2
      have hy_lt : y < n := Finset.mem_range.mp hy_low.1
      have hty_lt : τ y < n := hτ_mem y hy_lt
      rcases Finset.mem_union.mp hx1 with hfx | hlw
      · have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hfx).2).2
        rw [hτ_inv y hy_lt] at h1
        have := hy_low.2
        omega
      · have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hlw).2).2
        rw [hτ_inv y hy_lt] at h1
        have := hy_low.2
        omega
    have hcard_img : ((S ∩ Low).image τ).card = (S ∩ Low).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha_lt : a < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).1
      have hb_lt : b < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).1
      have := congrArg τ hab
      rwa [hτ_inv a ha_lt, hτ_inv b hb_lt] at this
    refine ⟨?_, hd1, hd2, hcard_img⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_image, Fix, Low, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · intro hx
      have hx_lt : x < n := Finset.mem_range.mp (hS_pc.1 hx)
      rcases lt_trichotomy x (τ x) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hx, hx_lt, hlt⟩)
      · exact Or.inl (Or.inl ⟨hx, hx_lt, heq.symm⟩)
      · refine Or.inr ⟨τ x, ⟨(hS_iff x hx_lt).mp hx, hτ_mem x hx_lt, ?_⟩, hτ_inv x hx_lt⟩
        rwa [hτ_inv x hx_lt]
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨y, ⟨hy, hy_lt, _⟩, rfl⟩)
      · exact hx
      · exact hx
      · exact (hS_iff y hy_lt).mp hy
  by_cases hcond : j ≤ k ∧ 2 ∣ (k - j)
  · rw [if_pos hcond, ← Finset.card_powersetCard, ← Finset.card_powersetCard, ← Finset.card_product]
    apply Finset.card_bij (fun S _ => (S ∩ Fix, S ∩ Low))
    · intro S hS
      rcases hdecomp S hS with ⟨hU, hd1, hd2, hcimg⟩
      have hcard := congrArg Finset.card hU
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcimg] at hcard
      have hSk := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2
      have hSj := (Finset.mem_filter.mp hS).2
      rw [hSk, hSj] at hcard
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      dsimp only
      refine ⟨⟨Finset.inter_subset_right, hSj⟩, ⟨Finset.inter_subset_right, by omega⟩⟩
    · intro S1 hS1 S2 hS2 heq
      have h1 : S1 ∩ Fix = S2 ∩ Fix := congrArg Prod.fst heq
      have h2 : S1 ∩ Low = S2 ∩ Low := congrArg Prod.snd heq
      rw [(hdecomp S1 hS1).1, (hdecomp S2 hS2).1, h1, h2]
    · rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAB
      set S := A ∪ B ∪ B.image τ
      have hA_sub : A ⊆ Finset.range n := fun x hx =>
        (Finset.mem_filter.mp (hAB.1.1 hx)).1
      have hB_sub : B ⊆ Finset.range n := fun x hx =>
        (Finset.mem_filter.mp (hAB.2.1 hx)).1
      have hBimg_sub : B.image τ ⊆ Finset.range n := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        exact Finset.mem_range.mpr (hτ_mem y (Finset.mem_range.mp (hB_sub hy)))
      have hS_sub : S ⊆ Finset.range n :=
        Finset.union_subset (Finset.union_subset hA_sub hB_sub) hBimg_sub
      have hd1 : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        have h1 := (Finset.mem_filter.mp (hAB.1.1 hxA)).2
        have h2 := (Finset.mem_filter.mp (hAB.2.1 hxB)).2
        omega
      have hd2 : Disjoint (A ∪ B) (B.image τ) := by
        rw [Finset.disjoint_left]
        intro x hxAB hxImg
        rcases Finset.mem_image.mp hxImg with ⟨y, hy, rfl⟩
        have hy_low := Finset.mem_filter.mp (hAB.2.1 hy)
        have hy_lt : y < n := Finset.mem_range.mp hy_low.1
        rcases Finset.mem_union.mp hxAB with hA | hB
        · have h1 := (Finset.mem_filter.mp (hAB.1.1 hA)).2
          rw [hτ_inv y hy_lt] at h1
          have := hy_low.2
          omega
        · have h1 := (Finset.mem_filter.mp (hAB.2.1 hB)).2
          rw [hτ_inv y hy_lt] at h1
          have := hy_low.2
          omega
      have hcimg : (B.image τ).card = B.card := by
        apply Finset.card_image_of_injOn
        intro a ha b hb hab
        have ha_lt : a < n := Finset.mem_range.mp (hB_sub ha)
        have hb_lt : b < n := Finset.mem_range.mp (hB_sub hb)
        have := congrArg τ hab
        rwa [hτ_inv a ha_lt, hτ_inv b hb_lt] at this
      have hS_card : S.card = k := by
        dsimp only [S]
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcimg,
          hAB.1.2, hAB.2.2]
        have := hcond.1
        have := hcond.2
        omega
      have hS_img : S.image τ = S := by
        rw [hsym S hS_sub]
        intro i hi
        simp only [S, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ((hA | hB) | ⟨y, hy, rfl⟩)
          · have hfx := (Finset.mem_filter.mp (hAB.1.1 hA)).2
            rw [hfx]
            exact Or.inl (Or.inl hA)
          · exact Or.inr ⟨i, hB, rfl⟩
          · have hy_lt : y < n := Finset.mem_range.mp (hB_sub hy)
            rw [hτ_inv y hy_lt]
            exact Or.inl (Or.inr hy)
        · rintro ((hA | hB) | ⟨y, hy, hyeq⟩)
          · have hfx := (Finset.mem_filter.mp (hAB.1.1 hA)).2
            rw [hτ_inv i hi] at hfx
            rw [← hfx] at hA
            exact Or.inl (Or.inl hA)
          · refine Or.inr ⟨τ i, hB, hτ_inv i hi⟩
          · have hy_lt : y < n := Finset.mem_range.mp (hB_sub hy)
            have : y = i := by
              have := congrArg τ hyeq
              rwa [hτ_inv y hy_lt, hτ_inv i hi] at this
            rw [← this]
            exact Or.inl (Or.inr hy)
      have hSF : S ∩ Fix = A := by
        ext x
        simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨((hA | hB) | ⟨y, hy, rfl⟩), hxF⟩
          · exact hA
          · have h1 := (Finset.mem_filter.mp hxF).2
            have h2 := (Finset.mem_filter.mp (hAB.2.1 hB)).2
            omega
          · have hy_low := Finset.mem_filter.mp (hAB.2.1 hy)
            have hy_lt : y < n := Finset.mem_range.mp hy_low.1
            have h1 := (Finset.mem_filter.mp hxF).2
            rw [hτ_inv y hy_lt] at h1
            have := hy_low.2
            omega
        · intro hA
          exact ⟨Or.inl (Or.inl hA), hAB.1.1 hA⟩
      have hSL : S ∩ Low = B := by
        ext x
        simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨((hA | hB) | ⟨y, hy, rfl⟩), hxL⟩
          · have h1 := (Finset.mem_filter.mp (hAB.1.1 hA)).2
            have h2 := (Finset.mem_filter.mp hxL).2
            omega
          · exact hB
          · have hy_low := Finset.mem_filter.mp (hAB.2.1 hy)
            have hy_lt : y < n := Finset.mem_range.mp hy_low.1
            have h1 := (Finset.mem_filter.mp hxL).2
            rw [hτ_inv y hy_lt] at h1
            have := hy_low.2
            omega
        · intro hB
          exact ⟨Or.inl (Or.inr hB), hAB.2.1 hB⟩
      refine ⟨S, ?_, Prod.ext hSF hSL⟩
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨⟨hS_sub, hS_card⟩, hS_img⟩, by rw [hSF, hAB.1.2]⟩
  · rw [if_neg hcond, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    rcases hdecomp S hS with ⟨hU, hd1, hd2, hcimg⟩
    have hcard := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcimg] at hcard
    have hSk := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1).2
    have hSj := (Finset.mem_filter.mp hS).2
    rw [hSk, hSj] at hcard
    exact hcond ⟨by omega, ⟨(S ∩ Low).card, by omega⟩⟩

private lemma card_fix_and_low_involution {n : ℕ} (τ : ℕ → ℕ)
    (hτ_mem : ∀ i < n, τ i < n) (hτ_inv : ∀ i < n, τ (τ i) = i) :
    ((Finset.range n).filter (fun i => τ i = i)).card +
      2 * ((Finset.range n).filter (fun i => i < τ i)).card = n := by
  set Fix := (Finset.range n).filter (fun i => τ i = i)
  set Low := (Finset.range n).filter (fun i => i < τ i)
  set High := (Finset.range n).filter (fun i => τ i < i)
  have hLH : High.card = Low.card := by
    apply Finset.card_bij (fun i _ => τ i)
    · intro i hi
      have h := Finset.mem_filter.mp hi
      have hi_lt : i < n := Finset.mem_range.mp h.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hτ_mem i hi_lt),
        by rw [hτ_inv i hi_lt]; exact h.2⟩
    · intro a ha b hb hab
      have ha_lt : a < n := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb_lt : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have := congrArg τ hab
      rwa [hτ_inv a ha_lt, hτ_inv b hb_lt] at this
    · intro j hj
      have h := Finset.mem_filter.mp hj
      have hj_lt : j < n := Finset.mem_range.mp h.1
      exact ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hτ_mem j hj_lt),
        by rw [hτ_inv j hj_lt]; exact h.2⟩, hτ_inv j hj_lt⟩
  have hU : Fix ∪ Low ∪ High = Finset.range n := by
    ext i
    simp only [Fix, Low, High, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hi
      rcases lt_trichotomy i (τ i) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hi, hlt⟩)
      · exact Or.inl (Or.inl ⟨hi, heq.symm⟩)
      · exact Or.inr ⟨hi, hgt⟩
  have hd1 : Disjoint Fix Low := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    omega
  have hd2 : Disjoint (Fix ∪ Low) High := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hF | hL
    · have a := (Finset.mem_filter.mp hF).2; omega
    · have b := (Finset.mem_filter.mp hL).2; omega
  have hcard := congrArg Finset.card hU
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hLH,
    Finset.card_range] at hcard
  omega

private lemma card_fix_refl_pt {n r : ℕ} (hn : 0 < n) (hr : r < n) :
    ((Finset.range n).filter (fun i => (r + n - i) % n = i)).card =
      if n % 2 = 1 then 1 else if r % 2 = 0 then 2 else 0 := by
  have hiff : ∀ i < n, (r + n - i) % n = i ↔ 2 * i = r ∨ 2 * i = r + n := by
    intro i hi
    constructor
    · intro h
      by_cases hlt : r + n - i < n
      · rw [Nat.mod_eq_of_lt hlt] at h
        omega
      · have hlt2 : r + n - i < 2 * n := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
        omega
    · rintro (h | h)
      · have : r + n - i = n + i := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
      · have : r + n - i = i := by omega
        rw [this, Nat.mod_eq_of_lt hi]
  by_cases hnodd : n % 2 = 1
  · rw [if_pos hnodd]
    let i0 := if r % 2 = 0 then r / 2 else (r + n) / 2
    have heq : (Finset.range n).filter (fun i => (r + n - i) % n = i) = {i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, h⟩
        rcases (hiff i hi).mp h with h1 | h2
        · dsimp only [i0]; rw [if_pos (by omega)]; omega
        · dsimp only [i0]; rw [if_neg (by omega)]; omega
      · rintro rfl
        dsimp only [i0]
        split_ifs with hr2
        · refine ⟨by omega, (hiff _ (by omega)).mpr (Or.inl (by omega))⟩
        · refine ⟨by omega, (hiff _ (by omega)).mpr (Or.inr (by omega))⟩
    rw [heq, Finset.card_singleton]
  · rw [if_neg hnodd]
    by_cases hr2 : r % 2 = 0
    · rw [if_pos hr2]
      have heq : (Finset.range n).filter (fun i => (r + n - i) % n = i) =
          {r / 2, (r + n) / 2} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, h⟩
          rcases (hiff i hi).mp h with h1 | h2
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · rintro (rfl | rfl)
          · exact ⟨by omega, (hiff _ (by omega)).mpr (Or.inl (by omega))⟩
          · exact ⟨by omega, (hiff _ (by omega)).mpr (Or.inr (by omega))⟩
      rw [heq, Finset.card_pair (by omega)]
    · rw [if_neg hr2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi h
      rcases (hiff i (Finset.mem_range.mp hi)).mp h with h1 | h2 <;> omega

private lemma sum_fix_refl {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (∑ r ∈ Finset.range n,
      (((Finset.range n).powersetCard k).filter (fun S => refl n r S = S)).card) =
    n * Nat.choose ((n - k) / 2 + k / 2) (k / 2) := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hsingle : ∀ r ∈ Finset.range n,
      (((Finset.range n).powersetCard k).filter (fun S => refl n r S = S)).card =
      if n % 2 = 1 then Nat.choose ((n - 1) / 2) (k / 2)
      else if r % 2 = 0 then
        (if k % 2 = 0 then Nat.choose (n / 2) (k / 2) else 2 * Nat.choose (n / 2 - 1) (k / 2))
      else
        (if k % 2 = 0 then Nat.choose (n / 2) (k / 2) else 0) := by
    intro r hr
    have hr_lt : r < n := Finset.mem_range.mp hr
    let τ : ℕ → ℕ := fun i => (r + n - i) % n
    have hτ_mem : ∀ i < n, τ i < n := fun i _ => Nat.mod_lt _ hn
    have hτ_inv : ∀ i < n, τ (τ i) = i := by
      intro i hi
      dsimp only [τ]
      have hlt : (r + n - i) % n < n := Nat.mod_lt _ hn
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hz : ((r + n - (r + n - i) % n : ℕ) : ZMod n) = (i : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]
        ring
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at hv
    have hcard := card_fix_involution (k := k) τ hτ_mem hτ_inv
    have hfl := card_fix_and_low_involution τ hτ_mem hτ_inv
    have hfix := card_fix_refl_pt hn hr_lt
    change (((Finset.range n).powersetCard k).filter (fun S => S.image τ = S)).card = _
    rw [hcard]
    set Fix := (Finset.range n).filter (fun i => τ i = i)
    set Low := (Finset.range n).filter (fun i => i < τ i)
    by_cases hnodd : n % 2 = 1
    · rw [if_pos hnodd] at hfix ⊢
      have hlow : Low.card = (n - 1) / 2 := by omega
      rw [hfix, hlow, Finset.sum_range_succ, Finset.sum_range_one]
      by_cases hk2 : k % 2 = 0
      · have h0 : 0 ≤ k ∧ 2 ∣ k - 0 := ⟨Nat.zero_le k, by omega⟩
        have h1 : ¬ (1 ≤ k ∧ 2 ∣ k - 1) := by omega
        rw [if_pos h0, if_neg h1]
        simp
      · have h0 : ¬ (0 ≤ k ∧ 2 ∣ k - 0) := by omega
        have h1 : 1 ≤ k ∧ 2 ∣ k - 1 := ⟨hk, by omega⟩
        rw [if_neg h0, if_pos h1]
        have hkdiv : (k - 1) / 2 = k / 2 := by omega
        simp [hkdiv]
    · rw [if_neg hnodd] at hfix ⊢
      by_cases hr2 : r % 2 = 0
      · rw [if_pos hr2] at hfix ⊢
        have hlow : Low.card = n / 2 - 1 := by omega
        rw [hfix, hlow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        by_cases hk2 : k % 2 = 0
        · rw [if_pos hk2]
          have h0 : 0 ≤ k ∧ 2 ∣ k - 0 := ⟨Nat.zero_le k, by omega⟩
          have h1 : ¬ (1 ≤ k ∧ 2 ∣ k - 1) := by omega
          have h2 : 2 ≤ k ∧ 2 ∣ k - 2 := ⟨by omega, by omega⟩
          rw [if_pos h0, if_neg h1, if_pos h2]
          simp only [Nat.choose_zero_right, Nat.choose_self, one_mul, add_zero, Nat.sub_zero]
          have hn2 : n / 2 = (n / 2 - 1) + 1 := by omega
          have hk2' : k / 2 = (k - 2) / 2 + 1 := by omega
          have hpasc := Nat.choose_succ_succ (n / 2 - 1) ((k - 2) / 2)
          simp only [Nat.succ_eq_add_one] at hpasc
          rw [← hn2, ← hk2'] at hpasc
          linarith
        · rw [if_neg hk2]
          have h0 : ¬ (0 ≤ k ∧ 2 ∣ k - 0) := by omega
          have h1 : 1 ≤ k ∧ 2 ∣ k - 1 := ⟨hk, by omega⟩
          have h2 : ¬ (2 ≤ k ∧ 2 ∣ k - 2) := by omega
          rw [if_neg h0, if_pos h1, if_neg h2]
          have hkdiv : (k - 1) / 2 = k / 2 := by omega
          simp [hkdiv]
      · rw [if_neg hr2] at hfix ⊢
        have hlow : Low.card = n / 2 := by omega
        rw [hfix, hlow, Finset.sum_range_one]
        by_cases hk2 : k % 2 = 0
        · rw [if_pos hk2, if_pos ⟨Nat.zero_le k, by omega⟩]
          simp
        · rw [if_neg hk2, if_neg (by omega)]
  rw [Finset.sum_congr rfl hsingle]
  by_cases hnodd : n % 2 = 1
  · simp only [if_pos hnodd, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have heq : (n - 1) / 2 = (n - k) / 2 + k / 2 := by omega
    rw [heq]
  · simp only [if_neg hnodd]
    by_cases hk2 : k % 2 = 0
    · simp only [if_pos hk2, ite_self, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have heq : n / 2 = (n - k) / 2 + k / 2 := by omega
      rw [heq]
    · simp only [if_neg hk2]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcard_even : ((Finset.range n).filter (fun r => r % 2 = 0)).card = n / 2 := by
        rw [← Finset.card_range (n / 2)]
        apply Finset.card_bij (fun r _ => r / 2)
        · intro r hr
          rw [Finset.mem_filter, Finset.mem_range] at hr
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          rw [Finset.mem_filter] at ha hb
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      rw [hcard_even]
      have heq1 : (n / 2) * (2 * Nat.choose (n / 2 - 1) (k / 2)) =
          n * Nat.choose (n / 2 - 1) (k / 2) := by
        have h2n : (n / 2) * 2 = n := by omega
        rw [← mul_assoc, h2n]
      have heq2 : n / 2 - 1 = (n - k) / 2 + k / 2 := by omega
      rw [heq1, heq2]

/-! ### Section 3: Orbit counting for `gg` -/

private lemma asymAperiodic_rot {n r : ℕ} (hn : 0 < n) {S : Finset ℕ}
    (hS : S ⊆ Finset.range n) (h : AsymAperiodic n S) :
    AsymAperiodic n (rot n r S) := by
  refine ⟨?_, ?_⟩
  · intro t ht hfix
    rw [rot_add] at hfix
    have hinv := congrArg (rot n (n - r % n)) hfix
    rw [rot_add, rot_add] at hinv
    have h1 : (n - r % n + (t + r) % n) % n = t := by
      have ht_lt : t < n := (Finset.mem_Ioo.mp ht).2
      have hr_lt : r % n < n := Nat.mod_lt _ hn
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hz : ((n - r % n + (t + r) % n : ℕ) : ZMod n) = (t : ZMod n) := by
        rw [Nat.cast_add, Nat.cast_sub hr_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod,
          ZMod.natCast_mod, Nat.cast_add]
        ring
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt] at hv
    have h2 : (n - r % n + r) % n = 0 := by
      have hr_lt : r % n < n := Nat.mod_lt _ hn
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hz : ((n - r % n + r : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_add, Nat.cast_sub hr_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
        ring
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    rw [h1, h2, rot_zero hS] at hinv
    exact h.1 t ht hinv
  · intro t ht hfix
    rw [refl_rot hn hS] at hfix
    have hinv := congrArg (rot n (n - r % n)) hfix
    rw [rot_refl hS, rot_add] at hinv
    have h2 : (n - r % n + r) % n = 0 := by
      have hr_lt : r % n < n := Nat.mod_lt _ hn
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hz : ((n - r % n + r : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_add, Nat.cast_sub hr_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
        ring
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    rw [h2, rot_zero hS] at hinv
    exact h.2 _ (Finset.mem_range.mpr (Nat.mod_lt _ hn)) hinv

private lemma asymAperiodic_refl {n r : ℕ} (hn : 0 < n) {S : Finset ℕ}
    (hS : S ⊆ Finset.range n) (h : AsymAperiodic n S) :
    AsymAperiodic n (OMA.S_oeis_a032250.refl n r S) := by
  refine ⟨?_, ?_⟩
  · intro t ht hfix
    rw [rot_refl hS] at hfix
    have hinv := congrArg (OMA.S_oeis_a032250.refl n r) hfix
    rw [refl_refl hn hS, refl_refl hn hS] at hinv
    have h1 : (r + n - (t + r) % n % n) % n = n - t := by
      have ht_pos : 0 < t := (Finset.mem_Ioo.mp ht).1
      have ht_lt : t < n := (Finset.mem_Ioo.mp ht).2
      have hlt : (t + r) % n % n < n := Nat.mod_lt _ hn
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hz : ((r + n - (t + r) % n % n : ℕ) : ZMod n) = ((n - t : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub ht_lt.le,
          ZMod.natCast_self, zero_sub]
        ring
      have hv := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (show n - t < n by omega)] at hv
      exact hv
    have h2 : (r + n - r % n) % n = 0 := by
      have hr_lt : r % n < n := Nat.mod_lt _ hn
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hz : ((r + n - r % n : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
        ring
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    rw [h1, h2, rot_zero hS] at hinv
    have ht' : n - t ∈ Finset.Ioo 0 n := by
      have := Finset.mem_Ioo.mp ht
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    exact h.1 (n - t) ht' hinv
  · intro t ht hfix
    rw [refl_refl hn hS] at hfix
    have hinv := congrArg (OMA.S_oeis_a032250.refl n r) hfix
    rw [refl_rot hn hS, refl_refl hn hS] at hinv
    have h2 : (r + n - r % n) % n = 0 := by
      have hr_lt : r % n < n := Nat.mod_lt _ hn
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hz : ((r + n - r % n : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
        ring
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_zero] at hv
    rw [h2, rot_zero hS] at hinv
    exact h.2 _ (Finset.mem_range.mpr (Nat.mod_lt _ hn)) hinv

private lemma mem_bracelet_self {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    S ∈ bracelet n S := by
  unfold bracelet
  refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr hn, ?_⟩
  simp [rot_zero hS]

private lemma bracelet_eq_of_mem {n : ℕ} (hn : 0 < n) {S T : Finset ℕ}
    (hS : S ⊆ Finset.range n) (hTS : T ∈ bracelet n S) :
    bracelet n T = bracelet n S := by
  have hmem_iff : ∀ A ⊆ Finset.range n, ∀ B,
      B ∈ bracelet n A ↔ (∃ r < n, B = rot n r A) ∨ (∃ r < n, B = refl n r A) := by
    intro A _ B
    simp only [bracelet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr, rfl | rfl⟩
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨r, hr, rfl⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨r, hr, Or.inl rfl⟩
      · exact ⟨r, hr, Or.inr rfl⟩
  have hT_sub : T ⊆ Finset.range n := by
    rcases (hmem_iff S hS T).mp hTS with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · exact rot_subset hn S
    · exact refl_subset hn S
  have hsub : ∀ A ⊆ Finset.range n, ∀ B, B ∈ bracelet n A → bracelet n B ⊆ bracelet n A := by
    intro A hA B hBA X hXB
    have hB_sub : B ⊆ Finset.range n := by
      rcases (hmem_iff A hA B).mp hBA with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
      · exact rot_subset hn A
      · exact refl_subset hn A
    rw [hmem_iff A hA X]
    rcases (hmem_iff A hA B).mp hBA with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · rcases (hmem_iff _ hB_sub X).mp hXB with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
      · rw [rot_add]; exact Or.inl ⟨(t + r) % n, Nat.mod_lt _ hn, rfl⟩
      · rw [refl_rot hn hA]; exact Or.inr ⟨(t + n - r % n) % n, Nat.mod_lt _ hn, rfl⟩
    · rcases (hmem_iff _ hB_sub X).mp hXB with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
      · rw [rot_refl hA]; exact Or.inr ⟨(t + r) % n, Nat.mod_lt _ hn, rfl⟩
      · rw [refl_refl hn hA]; exact Or.inl ⟨(t + n - r % n) % n, Nat.mod_lt _ hn, rfl⟩
  have hST : S ∈ bracelet n T := by
    rw [hmem_iff T hT_sub S]
    rcases (hmem_iff S hS T).mp hTS with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · refine Or.inl ⟨(n - r) % n, Nat.mod_lt _ hn, ?_⟩
      rw [rot_add]
      have h0 : ((n - r) % n + r) % n = 0 := by
        rw [Nat.mod_add_mod]
        have : n - r + r = n := Nat.sub_add_cancel hr.le
        rw [this, Nat.mod_self]
      rw [h0, rot_zero hS]
    · refine Or.inr ⟨r, hr, ?_⟩
      rw [refl_refl hn hS]
      have h0 : (r + n - r % n) % n = 0 := by
        rw [Nat.mod_eq_of_lt hr]
        have : r + n - r = n := by omega
        rw [this, Nat.mod_self]
      rw [h0, rot_zero hS]
  exact Finset.Subset.antisymm (hsub S hS T hTS) (hsub T hT_sub S hST)

private lemma card_bracelet_asymAperiodic {n : ℕ} (hn : 0 < n) {S : Finset ℕ}
    (hS : S ⊆ Finset.range n) (h : AsymAperiodic n S) :
    (bracelet n S).card = 2 * n := by
  have hunion : bracelet n S =
      (Finset.range n).image (fun r => rot n r S) ∪
      (Finset.range n).image (fun r => refl n r S) := by
    ext T
    simp only [bracelet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr, rfl | rfl⟩
      · exact Or.inl ⟨r, hr, rfl⟩
      · exact Or.inr ⟨r, hr, rfl⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
      · exact ⟨r, hr, Or.inl rfl⟩
      · exact ⟨r, hr, Or.inr rfl⟩
  have hdisj : Disjoint ((Finset.range n).image (fun r => rot n r S))
      ((Finset.range n).image (fun r => refl n r S)) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT1 with ⟨r1, hr1, rfl⟩
    rcases Finset.mem_image.mp hT2 with ⟨r2, hr2, heq⟩
    have hr1_lt : r1 < n := Finset.mem_range.mp hr1
    have hinv := congrArg (rot n (n - r1)) heq
    rw [rot_add, rot_refl hS] at hinv
    have h0 : (n - r1 + r1) % n = 0 := by
      rw [Nat.sub_add_cancel hr1_lt.le, Nat.mod_self]
    rw [h0, rot_zero hS] at hinv
    exact h.2 _ (Finset.mem_range.mpr (Nat.mod_lt _ hn)) hinv
  have hc1 : ((Finset.range n).image (fun r => rot n r S)).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r1 hr1 r2 hr2 heq
    have hr1_lt : r1 < n := Finset.mem_range.mp hr1
    have hr2_lt : r2 < n := Finset.mem_range.mp hr2
    by_contra hne
    have hinv := congrArg (rot n (n - r2)) heq
    rw [rot_add, rot_add] at hinv
    have h0 : (n - r2 + r2) % n = 0 := by
      rw [Nat.sub_add_cancel hr2_lt.le, Nat.mod_self]
    rw [h0, rot_zero hS] at hinv
    have hpos : 0 < (n - r2 + r1) % n := by
      by_contra hle
      have hz : (n - r2 + r1) % n = 0 := by omega
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hzm : ((n - r2 + r1 : ℕ) : ZMod n) = 0 := by
        rw [← ZMod.natCast_mod, hz, Nat.cast_zero]
      rw [Nat.cast_add, Nat.cast_sub hr2_lt.le, ZMod.natCast_self, zero_sub] at hzm
      have heqz : (r1 : ZMod n) = (r2 : ZMod n) := by linear_combination hzm
      have hv := congrArg ZMod.val heqz
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hr2_lt] at hv
      exact hne hv
    exact h.1 _ (Finset.mem_Ioo.mpr ⟨hpos, Nat.mod_lt _ hn⟩) hinv
  have hc2 : ((Finset.range n).image (fun r => OMA.S_oeis_a032250.refl n r S)).card = n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r1 hr1 r2 hr2 heq
    have hr1_lt : r1 < n := Finset.mem_range.mp hr1
    have hr2_lt : r2 < n := Finset.mem_range.mp hr2
    by_contra hne
    have hinv := congrArg (OMA.S_oeis_a032250.refl n r2) heq
    rw [refl_refl hn hS, refl_refl hn hS] at hinv
    have h0 : (r2 + n - r2 % n) % n = 0 := by
      rw [Nat.mod_eq_of_lt hr2_lt]
      have : r2 + n - r2 = n := by omega
      rw [this, Nat.mod_self]
    rw [h0, rot_zero hS] at hinv
    have hpos : 0 < (r2 + n - r1 % n) % n := by
      rw [Nat.mod_eq_of_lt hr1_lt]
      by_contra hle
      have hz : (r2 + n - r1) % n = 0 := by omega
      have : NeZero n := ⟨Nat.ne_of_gt hn⟩
      have hzm : ((r2 + n - r1 : ℕ) : ZMod n) = 0 := by
        rw [← ZMod.natCast_mod, hz, Nat.cast_zero]
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero] at hzm
      have heqz : (r2 : ZMod n) = (r1 : ZMod n) := eq_of_sub_eq_zero hzm
      have hv := congrArg ZMod.val heqz
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hr2_lt] at hv
      exact hne hv.symm
    exact h.1 _ (Finset.mem_Ioo.mpr ⟨hpos, Nat.mod_lt _ hn⟩) hinv
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc1, hc2]
  ring

private lemma card_asymAperiodic_eq_two_mul_n_mul_gg {k n : ℕ} (hn : 0 < n) :
    (((Finset.range n).powersetCard k).filter (AsymAperiodic n)).card = 2 * n * gg k n := by
  set W := ((Finset.range n).powersetCard k).filter (AsymAperiodic n)
  unfold gg
  change W.card = 2 * n * (W.image (bracelet n)).card
  have hfib : ∀ S ∈ W, W.filter (fun T => bracelet n T = bracelet n S) = bracelet n S := by
    intro S hS
    have hS_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
    have hS_ap := (Finset.mem_filter.mp hS).2
    ext T
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hTW, hbr⟩
      have hT_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTW).1
      rw [← hbr]
      exact mem_bracelet_self hn hT_pc.1
    · intro hTS
      refine ⟨?_, bracelet_eq_of_mem hn hS_pc.1 hTS⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      simp only [bracelet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hTS
      rcases hTS with ⟨r, _, rfl | rfl⟩
      · exact ⟨⟨rot_subset hn S, by rw [card_rot hn hS_pc.1, hS_pc.2]⟩,
          asymAperiodic_rot hn hS_pc.1 hS_ap⟩
      · exact ⟨⟨refl_subset hn S, by rw [card_refl hn hS_pc.1, hS_pc.2]⟩,
          asymAperiodic_refl hn hS_pc.1 hS_ap⟩
  have hcard_eq : W.card = ∑ O ∈ W.image (bracelet n), (W.filter (fun T => bracelet n T = O)).card := by
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := bracelet n) (fun S hS => Finset.mem_image_of_mem _ hS)]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard_eq]
  have hterm : ∀ O ∈ W.image (bracelet n), (W.filter (fun T => bracelet n T = O)).card = 2 * n := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨S, hS, rfl⟩
    rw [hfib S hS]
    have hS_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
    have hS_ap := (Finset.mem_filter.mp hS).2
    exact card_bracelet_asymAperiodic hn hS_pc.1 hS_ap
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Section 4: Periodic decomposition and Burnside identity -/

private lemma card_stab_rot_dvd {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : S ⊆ Finset.range n) :
    ∃ g : ℕ, g ∣ n ∧
      (Finset.range n).filter (fun r => rot n r S = S) =
        (Finset.range (n / g)).image (fun q => q * g) ∧
      ((Finset.range n).filter (fun r => rot n r S = S)).card = n / g ∧
      rot n g S = S ∧
      ∀ r ∈ Finset.Ioo 0 g, rot n r S ≠ S := by
  classical
  have hex : ∃ g : ℕ, 0 < g ∧ g ≤ n ∧ rot n g S = S := by
    refine ⟨n, hn, le_rfl, ?_⟩
    rw [← rot_mod, Nat.mod_self, rot_zero hS]
  let g := Nat.find hex
  rcases Nat.find_spec hex with ⟨hg_pos, hg_le, hg_rot⟩
  have hg_min : ∀ r, 0 < r → r < g → rot n r S ≠ S := by
    intro r hr0 hrg hfix
    exact Nat.find_min hex hrg ⟨hr0, by omega, hfix⟩
  have hrot_iff : ∀ r < n, rot n r S = S ↔ g ∣ r := by
    intro r hr
    constructor
    · intro hfix
      by_contra hndvd
      have hrem_pos : 0 < r % g := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      have hrem_lt : r % g < g := Nat.mod_lt r hg_pos
      have hq : rot n ((r / g) * g) S = S := rot_iter_eq_self hS hg_rot (r / g)
      have hdiv : r = (r / g) * g + r % g := by rw [mul_comm]; exact (Nat.div_add_mod r g).symm
      have h1 : rot n (r % g) S = S := by
        have hstep := rot_add (n := n) (r1 := r % g) (r2 := (r / g) * g) S
        rw [hq, add_comm, ← hdiv, rot_mod, hfix] at hstep
        exact hstep
      exact hg_min (r % g) hrem_pos hrem_lt h1
    · rintro ⟨q, rfl⟩
      rw [mul_comm]
      exact rot_iter_eq_self hS hg_rot q
  have hg_dvd : g ∣ n := by
    by_contra hndvd
    have hrem_pos : 0 < n % g := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : n % g < g := Nat.mod_lt n hg_pos
    have hq : rot n ((n / g) * g) S = S := rot_iter_eq_self hS hg_rot (n / g)
    have hdiv : n = (n / g) * g + n % g := by rw [mul_comm]; exact (Nat.div_add_mod n g).symm
    have h1 : rot n (n % g) S = S := by
      have hstep := rot_add (n := n) (r1 := n % g) (r2 := (n / g) * g) S
      rw [hq, add_comm, ← hdiv, Nat.mod_self, rot_zero hS] at hstep
      exact hstep
    exact hg_min (n % g) hrem_pos hrem_lt h1
  have hfilt :
      (Finset.range n).filter (fun r => rot n r S = S) =
        (Finset.range (n / g)).image (fun q => q * g) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, hfix⟩
      rcases (hrot_iff r hr).mp hfix with ⟨q, rfl⟩
      refine ⟨q, ?_, mul_comm q g⟩
      have hge : g * (n / g) = n := Nat.mul_div_cancel' hg_dvd
      rw [← hge] at hr
      exact Nat.lt_of_mul_lt_mul_left hr
    · rintro ⟨q, hq, rfl⟩
      have hge : (n / g) * g = n := Nat.div_mul_cancel hg_dvd
      have hlt : q * g < n := by
        rw [← hge]
        exact Nat.mul_lt_mul_of_pos_right hq hg_pos
      exact ⟨hlt, (hrot_iff (q * g) hlt).mpr ⟨q, mul_comm q g⟩⟩
  have hcard : ((Finset.range n).filter (fun r => rot n r S = S)).card = n / g := by
    rw [hfilt, Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    exact Nat.mul_right_cancel hg_pos hab
  refine ⟨g, hg_dvd, hfilt, hcard, hg_rot, fun r hr => ?_⟩
  rcases Finset.mem_Ioo.mp hr with ⟨hr0, hrg⟩
  exact hg_min r hr0 hrg

private lemma refl_periodic_iff {n g : ℕ} (hn : 0 < n) (hg : g ∣ n)
    {S : Finset ℕ} (hS : S ⊆ Finset.range n) (hper : rot n g S = S) :
    (∃ r ∈ Finset.range n, refl n r S = S) ↔
      ∃ r ∈ Finset.range g, refl g r (S.filter (· < g)) = S.filter (· < g) := by
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  have hg_le : g ≤ n := Nat.le_of_dvd hn hg
  have hmod_iff := (rot_dvd_iff_mem_mod hn hg hS).mp hper
  have hcheck : ∀ r < n,
      refl n r S = S ↔ refl g (r % g) (S.filter (· < g)) = S.filter (· < g) := by
    intro r hr
    have hS_refl_iff : refl n r S = S ↔ ∀ i < n, i ∈ S ↔ (r + n - i) % n ∈ S := by
      constructor
      · intro hfix i hi
        constructor
        · intro hmem
          rw [← hfix]
          exact Finset.mem_image.mpr ⟨i, hmem, rfl⟩
        · intro hmem
          rw [← hfix] at hmem
          rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
          have hx_lt : x < n := Finset.mem_range.mp (hS hx)
          have hinv : (r + n - (r + n - x) % n) % n = x := by
            have hlt : (r + n - x) % n < n := Nat.mod_lt _ hn
            have : NeZero n := ⟨Nat.ne_of_gt hn⟩
            have hz : ((r + n - (r + n - x) % n : ℕ) : ZMod n) = (x : ZMod n) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
                ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
                add_zero]
              ring
            have hv := congrArg ZMod.val hz
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt] at hv
          have hinv2 : (r + n - (r + n - i) % n) % n = i := by
            have hlt : (r + n - i) % n < n := Nat.mod_lt _ hn
            have : NeZero n := ⟨Nat.ne_of_gt hn⟩
            have hz : ((r + n - (r + n - i) % n : ℕ) : ZMod n) = (i : ZMod n) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
                ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
                add_zero]
              ring
            have hv := congrArg ZMod.val hz
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at hv
          have : x = i := by rw [← hinv, hxeq, hinv2]
          rwa [← this]
      · intro hiff
        ext x
        simp only [OMA.S_oeis_a032250.refl, Finset.mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (hiff i (Finset.mem_range.mp (hS hi))).mp hi
        · intro hx
          have hx_lt : x < n := Finset.mem_range.mp (hS hx)
          have hinv : (r + n - (r + n - x) % n) % n = x := by
            have hlt : (r + n - x) % n < n := Nat.mod_lt _ hn
            have : NeZero n := ⟨Nat.ne_of_gt hn⟩
            have hz : ((r + n - (r + n - x) % n : ℕ) : ZMod n) = (x : ZMod n) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
                ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
                add_zero]
              ring
            have hv := congrArg ZMod.val hz
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt] at hv
          exact ⟨(r + n - x) % n, (hiff x hx_lt).mp hx, hinv⟩
    have hSg_refl_iff :
        OMA.S_oeis_a032250.refl g (r % g) (S.filter (· < g)) = S.filter (· < g) ↔
          ∀ j < g, j ∈ S ↔ (r % g + g - j) % g ∈ S := by
      constructor
      · intro hfix j hj
        have hlt : (r % g + g - j) % g < g := Nat.mod_lt _ hg_pos
        constructor
        · intro hmem
          have h1 : (r % g + g - j) % g ∈ OMA.S_oeis_a032250.refl g (r % g) (S.filter (· < g)) :=
            Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hmem, hj⟩, rfl⟩
          rw [hfix] at h1
          exact (Finset.mem_filter.mp h1).1
        · intro hmem
          have h1 : (r % g + g - j) % g ∈ OMA.S_oeis_a032250.refl g (r % g) (S.filter (· < g)) := by
            rw [hfix]
            exact Finset.mem_filter.mpr ⟨hmem, hlt⟩
          rcases Finset.mem_image.mp h1 with ⟨x, hx, hxeq⟩
          have hx_lt : x < g := (Finset.mem_filter.mp hx).2
          have : NeZero g := ⟨Nat.ne_of_gt hg_pos⟩
          have hz : ((r % g + g - x : ℕ) : ZMod g) = ((r % g + g - j : ℕ) : ZMod g) := by
            rw [← ZMod.natCast_mod (r % g + g - x) g, ← ZMod.natCast_mod (r % g + g - j) g, hxeq]
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
            Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero] at hz
          have hxjz : (x : ZMod g) = (j : ZMod g) := sub_right_inj.mp hz
          have hv := congrArg ZMod.val hxjz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hj] at hv
          rw [← hv]
          exact (Finset.mem_filter.mp hx).1
      · intro hiff
        ext x
        simp only [OMA.S_oeis_a032250.refl, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨j, ⟨hjS, hjlt⟩, rfl⟩
          exact ⟨(hiff j hjlt).mp hjS, Nat.mod_lt _ hg_pos⟩
        · rintro ⟨hxS, hxlt⟩
          have hlt : (r % g + g - x) % g < g := Nat.mod_lt _ hg_pos
          have hinv : (r % g + g - (r % g + g - x) % g) % g = x := by
            have : NeZero g := ⟨Nat.ne_of_gt hg_pos⟩
            have hz : ((r % g + g - (r % g + g - x) % g : ℕ) : ZMod g) = (x : ZMod g) := by
              have h1 : (((r % g + g - x) % g : ℕ) : ZMod g) = (r % g : ℕ) - (x : ZMod g) := by
                rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
                  add_zero]
              rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero, h1]
              ring
            have hv := congrArg ZMod.val hz
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxlt] at hv
          exact ⟨(r % g + g - x) % g, ⟨(hiff x hxlt).mp hxS, hlt⟩, hinv⟩
    have hmod_eq : ∀ i < n, ((r + n - i) % n) % g = (r % g + g - i % g) % g := by
      intro i hi
      rw [Nat.mod_mod_of_dvd _ hg]
      have : NeZero g := ⟨Nat.ne_of_gt hg_pos⟩
      have hng : (n : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff n g).mpr hg
      have hz : ((r + n - i : ℕ) : ZMod g) = ((r % g + g - i % g : ℕ) : ZMod g) := by
        have h1 : i % g < g := Nat.mod_lt _ hg_pos
        rw [Nat.cast_sub (by omega), Nat.cast_add, hng, add_zero,
          Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.natCast_mod, ZMod.natCast_mod]
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    rw [hS_refl_iff, hSg_refl_iff]
    constructor
    · intro h j hj
      have hj_n : j < n := lt_of_lt_of_le hj hg_le
      have h1 := h j hj_n
      rw [hmod_iff ((r + n - j) % n) (Nat.mod_lt _ hn), hmod_eq j hj_n, Nat.mod_eq_of_lt hj] at h1
      exact h1
    · intro h i hi
      rw [hmod_iff i hi, hmod_iff ((r + n - i) % n) (Nat.mod_lt _ hn), hmod_eq i hi]
      exact h (i % g) (Nat.mod_lt _ hg_pos)
  constructor
  · rintro ⟨r, hr, hfix⟩
    exact ⟨r % g, Finset.mem_range.mpr (Nat.mod_lt _ hg_pos),
      (hcheck r (Finset.mem_range.mp hr)).mp hfix⟩
  · rintro ⟨r, hr, hfix⟩
    have hr_lt : r < g := Finset.mem_range.mp hr
    have hr_n : r < n := lt_of_lt_of_le hr_lt hg_le
    refine ⟨r, Finset.mem_range.mpr hr_n, (hcheck r hr_n).mpr ?_⟩
    rwa [Nat.mod_eq_of_lt hr_lt]

private lemma rot_periodic_iff {n g : ℕ} (hn : 0 < n) (hg : g ∣ n)
    {S : Finset ℕ} (hS : S ⊆ Finset.range n) (hper : rot n g S = S) (r : ℕ) (_hr : r < g) :
    rot n r S = S ↔ rot g r (S.filter (· < g)) = S.filter (· < g) := by
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hn
  have hg_le : g ≤ n := Nat.le_of_dvd hn hg
  have hmod_iff := (rot_dvd_iff_mem_mod hn hg hS).mp hper
  have hsub : S.filter (· < g) ⊆ Finset.range g := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  have hS_rot_iff : ∀ m, 0 < m → ∀ A ⊆ Finset.range m, ∀ t,
      rot m t A = A ↔ ∀ i < m, i ∈ A ↔ (i + t) % m ∈ A := by
    intro m hm A hA t
    constructor
    · intro hfix i hi
      constructor
      · intro hmem
        rw [← hfix]
        exact Finset.mem_image.mpr ⟨i, hmem, rfl⟩
      · intro hmem
        rw [← hfix] at hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hxeq⟩
        have hx_lt : x < m := Finset.mem_range.mp (hA hx)
        have : NeZero m := ⟨Nat.ne_of_gt hm⟩
        have hz : ((x + t : ℕ) : ZMod m) = ((i + t : ℕ) : ZMod m) := by
          rw [← ZMod.natCast_mod (x + t) m, ← ZMod.natCast_mod (i + t) m, hxeq]
        rw [Nat.cast_add, Nat.cast_add] at hz
        have hv := congrArg ZMod.val (add_right_cancel hz)
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hi] at hv
        rwa [← hv]
    · intro hiff
      ext x
      simp only [rot, Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact (hiff i (Finset.mem_range.mp (hA hi))).mp hi
      · intro hx
        have hx_lt : x < m := Finset.mem_range.mp (hA hx)
        let y := (x + m - t % m) % m
        have hy_lt : y < m := Nat.mod_lt _ hm
        have hxy : (y + t) % m = x := by
          dsimp only [y]
          have : NeZero m := ⟨Nat.ne_of_gt hm⟩
          have ht_lt : t % m < m := Nat.mod_lt _ hm
          have hz : (((x + m - t % m) % m + t : ℕ) : ZMod m) = (x : ZMod m) := by
            rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
              ZMod.natCast_self, add_zero, ZMod.natCast_mod]
            ring
          have hv := congrArg ZMod.val hz
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt] at hv
        exact ⟨y, (hiff y hy_lt).mpr (by rwa [hxy]), hxy⟩
  rw [hS_rot_iff n hn S hS r, hS_rot_iff g hg_pos (S.filter (· < g)) hsub r]
  constructor
  · intro h i hi
    have hi_n : i < n := lt_of_lt_of_le hi hg_le
    have hlt : (i + r) % g < g := Nat.mod_lt _ hg_pos
    simp only [Finset.mem_filter, hi, hlt, and_true]
    have h1 := h i hi_n
    rw [hmod_iff ((i + r) % n) (Nat.mod_lt _ hn), Nat.mod_mod_of_dvd _ hg] at h1
    exact h1
  · intro h i hi
    have himod : i % g < g := Nat.mod_lt _ hg_pos
    have hlt : (i % g + r) % g < g := Nat.mod_lt _ hg_pos
    have h1 := h (i % g) himod
    simp only [Finset.mem_filter, himod, hlt, and_true] at h1
    rw [hmod_iff i hi, hmod_iff ((i + r) % n) (Nat.mod_lt _ hn), Nat.mod_mod_of_dvd _ hg,
      ← Nat.mod_add_mod]
    exact h1

private lemma burnside_ff_eq_sum_gg {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    PowerSeries.coeff n (ff k (PowerSeries.X : PowerSeries ℚ)) =
      ∑ d ∈ (Nat.gcd n k).divisors, (gg (k / d) (n / d) : ℚ) := by
  by_cases hkn : k ≤ n
  · have hcoeff := coeff_ff_X_pow (k := k) (d := 1) (n := n) hk Nat.one_pos
    simp only [one_dvd, one_mul, Nat.div_one, pow_one, true_and, if_pos hkn] at hcoeff
    rw [hcoeff]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have h2n0 : (2 : ℚ) * (n : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hn0
    apply mul_left_cancel₀ h2n0
    have hlhs :
        (2 : ℚ) * (n : ℚ) *
          ((1 / 2 : ℚ) *
            ((1 / (n : ℚ)) *
                ∑ e ∈ (Nat.gcd n k).divisors, (Nat.totient e : ℚ) * (Nat.choose (n / e) (k / e) : ℚ) -
              (Nat.choose ((n - k) / 2 + k / 2) (k / 2) : ℚ))) =
        ((∑ r ∈ Finset.range n,
          (((Finset.range n).powersetCard k).filter (fun S => rot n r S = S)).card : ℕ) : ℚ) -
        ((∑ r ∈ Finset.range n,
          (((Finset.range n).powersetCard k).filter (fun S => refl n r S = S)).card : ℕ) : ℚ) := by
      rw [sum_fix_rot hn hk, sum_fix_refl hk hkn]
      push_cast
      field_simp [hn0]
    rw [hlhs]
    set W := (Finset.range n).powersetCard k
    have hswap_rot :
        (∑ r ∈ Finset.range n, (W.filter (fun S => rot n r S = S)).card) =
        ∑ S ∈ W, ((Finset.range n).filter (fun r => rot n r S = S)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hswap_refl :
        (∑ r ∈ Finset.range n, (W.filter (fun S => refl n r S = S)).card) =
        ∑ S ∈ W, ((Finset.range n).filter (fun r => refl n r S = S)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap_rot, hswap_refl]
    push_cast
    rw [← Finset.sum_sub_distrib]
    set Wasym := W.filter (fun S => ∀ r ∈ Finset.range n, refl n r S ≠ S)
    have hsub_asym :
        (∑ S ∈ W, ((((Finset.range n).filter (fun r => rot n r S = S)).card : ℚ) -
          (((Finset.range n).filter (fun r => refl n r S = S)).card : ℚ))) =
        ∑ S ∈ Wasym, (((Finset.range n).filter (fun r => rot n r S = S)).card : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not W (fun S => ∀ r ∈ Finset.range n, refl n r S ≠ S)]
      have hsym_zero :
          (∑ S ∈ W.filter (fun S => ¬ ∀ r ∈ Finset.range n, refl n r S ≠ S),
            ((((Finset.range n).filter (fun r => rot n r S = S)).card : ℚ) -
              (((Finset.range n).filter (fun r => refl n r S = S)).card : ℚ))) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hS_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
        have hnot := (Finset.mem_filter.mp hS).2
        push Not at hnot
        rcases hnot with ⟨r0, hr0, hfix0⟩
        have hr0_lt : r0 < n := Finset.mem_range.mp hr0
        have heq_card :
            ((Finset.range n).filter (fun r => rot n r S = S)).card =
            ((Finset.range n).filter (fun r => refl n r S = S)).card := by
          apply Finset.card_bij (fun r _ => (r + r0) % n)
          · intro r hr
            rw [Finset.mem_filter] at hr ⊢
            refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
            rw [← rot_refl hS_pc.1, hfix0, hr.2]
          · intro a ha b hb hab
            have ha_lt : a < n := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
            have hb_lt : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
            have : NeZero n := ⟨Nat.ne_of_gt hn⟩
            have hz : ((a + r0 : ℕ) : ZMod n) = ((b + r0 : ℕ) : ZMod n) := by
              rw [← ZMod.natCast_mod (a + r0) n, ← ZMod.natCast_mod (b + r0) n, hab]
            rw [Nat.cast_add, Nat.cast_add] at hz
            have hv := congrArg ZMod.val (add_right_cancel hz)
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt,
              Nat.mod_eq_of_lt hb_lt] at hv
          · intro r hr
            rw [Finset.mem_filter] at hr
            have hr_lt : r < n := Finset.mem_range.mp hr.1
            refine ⟨(r + n - r0) % n, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
              have hinv := congrArg (OMA.S_oeis_a032250.refl n r) hfix0
              rw [hr.2, refl_refl hn hS_pc.1, Nat.mod_eq_of_lt hr0_lt] at hinv
              exact hinv
            · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
              have hz : (((r + n - r0) % n + r0 : ℕ) : ZMod n) = (r : ZMod n) := by
                rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
                  ZMod.natCast_self, add_zero]
                ring
              have hv := congrArg ZMod.val hz
              rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt] at hv
        rw [heq_card, sub_self]
      rw [hsym_zero, add_zero]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hasym := (Finset.mem_filter.mp hS).2
      have h0 : ((Finset.range n).filter (fun r => refl n r S = S)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact hasym
      rw [h0, Nat.cast_zero, sub_zero]
    rw [hsub_asym]
    have hstab_dvd : ∀ S ∈ Wasym,
        ((Finset.range n).filter (fun r => rot n r S = S)).card ∈ (Nat.gcd n k).divisors := by
      intro S hS
      have hS_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1
      rcases card_stab_rot_dvd hn hS_pc.1 with ⟨g, hg_dvd, _, hcard, hrot_g, _⟩
      rw [hcard, Nat.mem_divisors]
      refine ⟨Nat.dvd_gcd (Nat.div_dvd_of_dvd hg_dvd) ?_,
        Nat.ne_of_gt (Nat.gcd_pos_of_pos_left k hn)⟩
      have hsub : S.filter (· < g) ⊆ Finset.range g := fun x hx =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hn
      have hge : (n / g) * g = n := Nat.div_mul_cancel hg_dvd
      have hrep : S = repeatSet g (n / g) (S.filter (· < g)) := by
        ext x
        rw [repeatSet_mem hsub, hge, Finset.mem_filter]
        constructor
        · intro hx
          have hx_lt : x < n := Finset.mem_range.mp (hS_pc.1 hx)
          exact ⟨hx_lt, ((rot_dvd_iff_mem_mod hn hg_dvd hS_pc.1).mp hrot_g x hx_lt).mp hx,
            Nat.mod_lt _ hg_pos⟩
        · rintro ⟨hx_lt, hmod, _⟩
          exact ((rot_dvd_iff_mem_mod hn hg_dvd hS_pc.1).mp hrot_g x hx_lt).mpr hmod
      have hkc := congrArg Finset.card hrep
      rw [hS_pc.2, repeatSet_card hg_pos hsub] at hkc
      exact ⟨(S.filter (· < g)).card, hkc⟩
    rw [← Finset.sum_fiberwise_of_maps_to hstab_dvd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_g : d ∣ Nat.gcd n k := Nat.dvd_of_mem_divisors hd
    have hd_n : d ∣ n := dvd_trans hd_g (Nat.gcd_dvd_left n k)
    have hd_k : d ∣ k := dvd_trans hd_g (Nat.gcd_dvd_right n k)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_n hn
    set g := n / d
    have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd hn hd_n) hd_pos
    have hg_dvd : g ∣ n := Nat.div_dvd_of_dvd hd_n
    have hdg : d * g = n := Nat.mul_div_cancel' hd_n
    have hndivg : n / g = d := Nat.div_div_self hd_n (Nat.ne_of_gt hn)
    have hconst :
        (∑ S ∈ Wasym.filter (fun S => ((Finset.range n).filter (fun r => rot n r S = S)).card = d),
          (((Finset.range n).filter (fun r => rot n r S = S)).card : ℚ)) =
        (d : ℚ) * ((Wasym.filter (fun S =>
          ((Finset.range n).filter (fun r => rot n r S = S)).card = d)).card : ℚ) := by
      have h1 :
          (∑ S ∈ Wasym.filter (fun S => ((Finset.range n).filter (fun r => rot n r S = S)).card = d),
            (((Finset.range n).filter (fun r => rot n r S = S)).card : ℚ)) =
          ∑ _ ∈ Wasym.filter (fun S => ((Finset.range n).filter (fun r => rot n r S = S)).card = d),
            (d : ℚ) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_filter.mp hS).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst]
    have hbij_card :
        (Wasym.filter (fun S => ((Finset.range n).filter (fun r => rot n r S = S)).card = d)).card =
        (((Finset.range g).powersetCard (k / d)).filter (AsymAperiodic g)).card := by
      apply Finset.card_bij (fun S _ => S.filter (· < g))
      · intro S hS
        have hSW := (Finset.mem_filter.mp hS).1
        have hS_card_d := (Finset.mem_filter.mp hS).2
        have hS_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hSW).1
        have hS_asym := (Finset.mem_filter.mp hSW).2
        rcases card_stab_rot_dvd hn hS_pc.1 with ⟨g', hg'_dvd, _, hcard_g', hrot_g', hmin_g'⟩
        have hg'_eq : g' = g := by
          have h1 : n / g' = d := hcard_g'.symm.trans hS_card_d
          have h2 := Nat.mul_div_cancel' hg'_dvd
          rw [h1, mul_comm] at h2
          exact Nat.mul_left_cancel hd_pos (h2.trans hdg.symm)
        subst hg'_eq
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hsub : S.filter (· < g) ⊆ Finset.range g := fun x hx =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        have hrep : S = repeatSet g d (S.filter (· < g)) := by
          ext x
          rw [repeatSet_mem hsub, hdg, Finset.mem_filter]
          constructor
          · intro hx
            have hx_lt : x < n := Finset.mem_range.mp (hS_pc.1 hx)
            exact ⟨hx_lt, ((rot_dvd_iff_mem_mod hn hg_dvd hS_pc.1).mp hrot_g' x hx_lt).mp hx,
              Nat.mod_lt _ hg_pos⟩
          · rintro ⟨hx_lt, hmod, _⟩
            exact ((rot_dvd_iff_mem_mod hn hg_dvd hS_pc.1).mp hrot_g' x hx_lt).mpr hmod
        have hkc := congrArg Finset.card hrep
        rw [hS_pc.2, repeatSet_card hg_pos hsub] at hkc
        refine ⟨⟨hsub, ?_⟩, ?_, ?_⟩
        · have hmul : d * (k / d) = d * (S.filter (· < g)).card := by
            rw [Nat.mul_div_cancel' hd_k, hkc]
          exact (Nat.mul_left_cancel hd_pos hmul).symm
        · intro r hr hfix
          have hr_lt : r < g := (Finset.mem_Ioo.mp hr).2
          exact hmin_g' r hr ((rot_periodic_iff hn hg_dvd hS_pc.1 hrot_g' r hr_lt).mpr hfix)
        · intro r hr hfix
          have hex : ∃ r ∈ Finset.range g, refl g r (S.filter (· < g)) = S.filter (· < g) :=
            ⟨r, hr, hfix⟩
          rcases (refl_periodic_iff hn hg_dvd hS_pc.1 hrot_g').mpr hex with ⟨r', hr', hfix'⟩
          exact hS_asym r' hr' hfix'
      · intro S1 hS1 S2 hS2 heq
        have hS1_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS1).1).1
        have hS2_pc := Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS2).1).1
        rcases card_stab_rot_dvd hn hS1_pc.1 with ⟨g1, hg1_dvd, _, hcard1, hrot1, _⟩
        rcases card_stab_rot_dvd hn hS2_pc.1 with ⟨g2, hg2_dvd, _, hcard2, hrot2, _⟩
        have hg1 : g1 = g := by
          have h1 : n / g1 = d := hcard1.symm.trans (Finset.mem_filter.mp hS1).2
          have h2 := Nat.mul_div_cancel' hg1_dvd
          rw [h1, mul_comm] at h2
          exact Nat.mul_left_cancel hd_pos (h2.trans hdg.symm)
        have hg2 : g2 = g := by
          have h1 : n / g2 = d := hcard2.symm.trans (Finset.mem_filter.mp hS2).2
          have h2 := Nat.mul_div_cancel' hg2_dvd
          rw [h1, mul_comm] at h2
          exact Nat.mul_left_cancel hd_pos (h2.trans hdg.symm)
        subst hg1 hg2
        ext x
        by_cases hx : x < n
        · rw [(rot_dvd_iff_mem_mod hn hg_dvd hS1_pc.1).mp hrot1 x hx,
            (rot_dvd_iff_mem_mod hn hg_dvd hS2_pc.1).mp hrot2 x hx]
          have hlt : x % g < g := Nat.mod_lt _ hg_pos
          have h1 : x % g ∈ S1.filter (· < g) ↔ x % g ∈ S2.filter (· < g) := by rw [heq]
          simpa [Finset.mem_filter, hlt] using h1
        · constructor <;> intro hmem <;>
            exact absurd (Finset.mem_range.mp (by first | exact hS1_pc.1 hmem | exact hS2_pc.1 hmem)) hx
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hT
        set S := repeatSet g d T
        have hS_sub : S ⊆ Finset.range n := by
          intro x hx
          rw [repeatSet_mem hT.1.1, hdg] at hx
          exact Finset.mem_range.mpr hx.1
        have hS_card : S.card = k := by
          rw [repeatSet_card hg_pos hT.1.1, hT.1.2, Nat.mul_div_cancel' hd_k]
        have hS_rot_g : rot n g S = S := by
          rw [rot_dvd_iff_mem_mod hn hg_dvd hS_sub]
          intro i hi
          rw [repeatSet_mem hT.1.1, repeatSet_mem hT.1.1, hdg]
          have hlt : i % g < n := lt_of_lt_of_le (Nat.mod_lt _ hg_pos) (Nat.le_of_dvd hn hg_dvd)
          simp [hi, hlt]
        have hS_filt : S.filter (· < g) = T := by
          ext x
          rw [Finset.mem_filter, repeatSet_mem hT.1.1, hdg]
          constructor
          · rintro ⟨⟨_, hmod⟩, hxg⟩
            rwa [Nat.mod_eq_of_lt hxg] at hmod
          · intro hx
            have hxg : x < g := Finset.mem_range.mp (hT.1.1 hx)
            exact ⟨⟨lt_of_lt_of_le hxg (Nat.le_of_dvd hn hg_dvd), by rwa [Nat.mod_eq_of_lt hxg]⟩, hxg⟩
        have hS_asym : ∀ r ∈ Finset.range n, refl n r S ≠ S := by
          intro r hr hfix
          have hex : ∃ r ∈ Finset.range n, refl n r S = S := ⟨r, hr, hfix⟩
          rcases (refl_periodic_iff hn hg_dvd hS_sub hS_rot_g).mp hex with ⟨r', hr', hfix'⟩
          rw [hS_filt] at hfix'
          exact hT.2.2 r' hr' hfix'
        have hS_stab : ((Finset.range n).filter (fun r => rot n r S = S)).card = d := by
          rcases card_stab_rot_dvd hn hS_sub with ⟨g', hg'_dvd, hfilt, hcard, hrot_g', hmin_g'⟩
          have hg'_le : g' ≤ g := by
            by_contra hlt
            push Not at hlt
            have h0 : g ∈ Finset.Ioo 0 g' := Finset.mem_Ioo.mpr ⟨hg_pos, hlt⟩
            exact hmin_g' g h0 hS_rot_g
          have hg'_eq : g' = g := by
            by_contra hne
            have hlt : g' < g := lt_of_le_of_ne hg'_le hne
            have hg'_pos : 0 < g' := Nat.pos_of_dvd_of_pos hg'_dvd hn
            have hfix_T := (rot_periodic_iff hn hg_dvd hS_sub hS_rot_g g' hlt).mp hrot_g'
            rw [hS_filt] at hfix_T
            exact hT.2.1 g' (Finset.mem_Ioo.mpr ⟨hg'_pos, hlt⟩) hfix_T
          rw [hcard, hg'_eq, hndivg]
        refine ⟨S, ?_, hS_filt⟩
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨⟨hS_sub, hS_card⟩, hS_asym⟩, hS_stab⟩
    rw [hbij_card, card_asymAperiodic_eq_two_mul_n_mul_gg hg_pos]
    push_cast
    have hdg_q : (d : ℚ) * (g : ℚ) = (n : ℚ) := by exact_mod_cast hdg
    calc
      (d : ℚ) * (2 * (g : ℚ) * (gg (k / d) g : ℚ))
          = 2 * ((d : ℚ) * (g : ℚ)) * (gg (k / d) g : ℚ) := by ring
      _ = 2 * (n : ℚ) * (gg (k / d) g : ℚ) := by rw [hdg_q]
  · have hcoeff := coeff_ff_X_pow (k := k) (d := 1) (n := n) hk Nat.one_pos
    simp only [one_dvd, one_mul, pow_one, true_and, if_neg hkn] at hcoeff
    rw [hcoeff]
    symm
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd_g : d ∣ Nat.gcd n k := Nat.dvd_of_mem_divisors hd
    have hd_n : d ∣ n := dvd_trans hd_g (Nat.gcd_dvd_left n k)
    have hd_k : d ∣ k := dvd_trans hd_g (Nat.gcd_dvd_right n k)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_n hn
    have hlt : n / d < k / d := by
      have h1 := Nat.mul_div_cancel' hd_n
      have h2 := Nat.mul_div_cancel' hd_k
      by_contra hge
      push Not at hge
      have := Nat.mul_le_mul_left d hge
      omega
    have hgg0 : gg (k / d) (n / d) = 0 := by
      unfold gg
      have hempty : (Finset.range (n / d)).powersetCard (k / d) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_range]; exact hlt)
      simp [hempty]
    rw [hgg0, Nat.cast_zero]

private lemma sum_moebius_divisors {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℚ)) = if m = 1 then 1 else 0 := by
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
  have hsum :
      (∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
      ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hdiv_ne : m / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hm hd_dvd)
      (Nat.pos_of_dvd_of_pos hd_dvd hm))
    simp [ArithmeticFunction.zeta_apply, hdiv_ne]
  rw [hsum] at h1
  have hq : ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℚ) =
      ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℚ) := congrArg Int.cast h1
  push_cast at hq
  by_cases hm1 : m = 1
  · simp [hm1]
  · simp [hm1] at hq ⊢; exact hq

end OMA.OeisA032250

open PowerSeries OMA.S_oeis_a032250 in
theorem OMA.solution : type_of% @OMA.S_oeis_a032250.main := by
  intro k hk
  ext n
  rw [PowerSeries.coeff_mk, map_sum]
  by_cases hn0 : n = 0
  · subst hn0
    have hgg0 : gg k 0 = 0 := by
      unfold gg
      have hempty : (Finset.range 0).powersetCard k = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by rw [Finset.card_range]; exact hk)
      rw [hempty]
      simp
    rw [hgg0, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun d hd => ?_
    have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hk
    have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) hd_pos
    rw [PowerSeries.coeff_C_mul, OMA.OeisA032250.coeff_ff_X_pow hkd_pos hd_pos]
    have hdk : d * (k / d) = k := Nat.mul_div_cancel' hd_dvd
    rw [if_neg (by omega), mul_zero]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hrhs_term : ∀ d ∈ k.divisors,
        PowerSeries.coeff n
          (PowerSeries.C ((ArithmeticFunction.moebius d : ℤ) : ℚ) * ff (k / d) (X ^ d)) =
        if d ∣ n then
          ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
            PowerSeries.coeff (n / d) (ff (k / d) X)
        else 0 := by
      intro d hd
      have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hk
      have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_dvd) hd_pos
      rw [PowerSeries.coeff_C_mul, OMA.OeisA032250.coeff_ff_X_pow hkd_pos hd_pos]
      by_cases hdn : d ∣ n
      · rw [if_pos hdn]
        conv_rhs => rw [← pow_one (X : PowerSeries ℚ), OMA.OeisA032250.coeff_ff_X_pow hkd_pos Nat.one_pos]
        simp only [one_dvd, one_mul, Nat.div_one, true_and]
        have hle_iff : d * (k / d) ≤ n ↔ k / d ≤ n / d := by
          have h1 := Nat.mul_div_cancel' hdn
          constructor
          · intro h
            rw [← h1] at h
            exact Nat.le_of_mul_le_mul_left h hd_pos
          · intro h
            rw [← h1]
            exact Nat.mul_le_mul_left d h
        by_cases hle : d * (k / d) ≤ n
        · rw [if_pos ⟨hdn, hle⟩, if_pos (hle_iff.mp hle)]
        · rw [if_neg (fun h => hle h.2), if_neg (fun h => hle (hle_iff.mpr h)), mul_zero]
      · rw [if_neg hdn, if_neg (fun h => hdn h.1), mul_zero]
    rw [Finset.sum_congr rfl hrhs_term]
    set G := Nat.gcd n k
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left k hn
    have hsub : G.divisors ⊆ k.divisors := fun d hd =>
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_right n k),
        Nat.ne_of_gt hk⟩
    rw [← Finset.sum_subset hsub]
    · have hinner : ∀ d ∈ G.divisors,
          (if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℚ) *
              PowerSeries.coeff (n / d) (ff (k / d) X) else 0) =
          ∑ e ∈ (G / d).divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℚ) * (gg (k / (d * e)) (n / (d * e)) : ℚ) := by
        intro d hd
        have hd_G : d ∣ G := Nat.dvd_of_mem_divisors hd
        have hd_n : d ∣ n := dvd_trans hd_G (Nat.gcd_dvd_left n k)
        have hd_k : d ∣ k := dvd_trans hd_G (Nat.gcd_dvd_right n k)
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_n hn
        have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd_k) hd_pos
        have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_n) hd_pos
        rw [if_pos hd_n, OMA.OeisA032250.burnside_ff_eq_sum_gg hkd_pos hnd_pos, Finset.mul_sum]
        have hgcd_div : Nat.gcd (n / d) (k / d) = G / d := by
          have h1 : d * Nat.gcd (n / d) (k / d) = d * (G / d) := by
            rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hd_n, Nat.mul_div_cancel' hd_k,
              Nat.mul_div_cancel' hd_G]
          exact Nat.mul_left_cancel hd_pos h1
        rw [hgcd_div]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      rw [Finset.sum_congr rfl hinner]
      have hregrp :
          (∑ d ∈ G.divisors, ∑ e ∈ (G / d).divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℚ) * (gg (k / (d * e)) (n / (d * e)) : ℚ)) =
          ∑ m ∈ G.divisors, ∑ d ∈ m.divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℚ) * (gg (k / m) (n / m) : ℚ) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        apply Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.1⟩)
        · rintro ⟨d, e⟩ hp
          rw [Finset.mem_sigma] at hp ⊢
          have hd_G : d ∣ G := Nat.dvd_of_mem_divisors hp.1
          have he_Gd : e ∣ G / d := Nat.dvd_of_mem_divisors hp.2
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_G hG_pos
          have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_Gd
            (Nat.div_pos (Nat.le_of_dvd hG_pos hd_G) hd_pos)
          have hde_G : d * e ∣ G := by
            have := mul_dvd_mul_left d he_Gd
            rwa [Nat.mul_div_cancel' hd_G] at this
          refine ⟨Nat.mem_divisors.mpr ⟨hde_G, Nat.ne_of_gt hG_pos⟩,
            Nat.mem_divisors.mpr ⟨dvd_mul_right d e, Nat.ne_of_gt (Nat.mul_pos hd_pos he_pos)⟩⟩
        · rintro ⟨d1, e1⟩ hp1 ⟨d2, e2⟩ hp2 heq
          have h1 : d1 = d2 := by simpa using congrArg Sigma.snd heq
          subst h1
          have h2 : d1 * e1 = d1 * e2 := by simpa using congrArg Sigma.fst heq
          have hd1_pos : 0 < d1 :=
            Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp1).1) hG_pos
          have he : e1 = e2 := Nat.mul_left_cancel hd1_pos h2
          subst he
          rfl
        · rintro ⟨m, d⟩ hq
          rw [Finset.mem_sigma] at hq
          have hm_G : m ∣ G := Nat.dvd_of_mem_divisors hq.1
          have hd_m : d ∣ m := Nat.dvd_of_mem_divisors hq.2
          have hd_G : d ∣ G := dvd_trans hd_m hm_G
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_G hG_pos
          have hmd_Gd : m / d ∣ G / d := by
            have h1 : d * (m / d) ∣ d * (G / d) := by
              rw [Nat.mul_div_cancel' hd_m, Nat.mul_div_cancel' hd_G]
              exact hm_G
            exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hd_pos)).mp h1
          refine ⟨⟨d, m / d⟩, Finset.mem_sigma.mpr
            ⟨Nat.mem_divisors.mpr ⟨hd_G, Nat.ne_of_gt hG_pos⟩,
              Nat.mem_divisors.mpr ⟨hmd_Gd, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hG_pos hd_G) hd_pos)⟩⟩,
            ?_⟩
          ext
          · exact Nat.mul_div_cancel' hd_m
          · rfl
        · rintro ⟨d, e⟩ _
          rfl
      rw [hregrp]
      have hcollapse :
          (∑ m ∈ G.divisors, ∑ d ∈ m.divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℚ) * (gg (k / m) (n / m) : ℚ)) =
          ∑ m ∈ G.divisors, (if m = 1 then (1 : ℚ) else 0) * (gg (k / m) (n / m) : ℚ) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← Finset.sum_mul,
          OMA.OeisA032250.sum_moebius_divisors
            (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hm) hG_pos)]
      rw [hcollapse, Finset.sum_eq_single 1]
      · simp
      · intro m _ hm1
        simp [hm1]
      · intro hnot
        exact absurd (Nat.mem_divisors.mpr ⟨one_dvd G, Nat.ne_of_gt hG_pos⟩) hnot
    · intro d hd hnot
      have hd_k : d ∣ k := Nat.dvd_of_mem_divisors hd
      have hndvd : ¬ d ∣ n := fun hdn =>
        hnot (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdn hd_k, Nat.ne_of_gt hG_pos⟩)
      rw [if_neg hndvd]
