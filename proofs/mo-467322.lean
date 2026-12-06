import OMAStatements.S_mo_467322

-- Problem: On the conjugation action on the first congruence subgroup of special linear group over p-adic fields
-- Upstream: statements/mo-467322.lean (declaration OMA.S_mo_467322.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Refutation: Take p = 3, L = Q_3[pi]/(pi^3 - 3) with ring of integers R = Z_3[pi] and maximal
-- ideal m = pi R. Let G = gamma * Gamma_1(3) * gamma^(-1) inside SL_2^1(R) where gamma = diag(1, pi).
-- Then G is closed and contains a free group of rank 2 (hence non-solvable). Any finite 3'-subgroup
-- H of GL_2(R) whose conjugate intersection with G is open in G must conjugate g_1 = I + 3^N pi^2 E_01
-- and g_2 = I + 3^N pi E_10 into G, forcing the off-diagonal entries of every h in H into m by
-- comparing pi-adic valuations mod 3. Thus H reduces to diagonal matrices mod m, so its commutator
-- subgroup lies in GL_2^1(R) and has order coprime to 3, hence is trivial; so H is abelian.

namespace MO467322

open OMA.S_mo_467322

universe u

private instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private structure L3.{v} where
  c0 : Padic 3
  c1 : Padic 3
  c2 : Padic 3
  pad : PUnit.{v + 1}

private noncomputable def L3.zero : L3.{u} := ⟨0, 0, 0, ⟨⟩⟩
private noncomputable def L3.one : L3.{u} := ⟨1, 0, 0, ⟨⟩⟩
private noncomputable def L3.pi : L3.{u} := ⟨0, 1, 0, ⟨⟩⟩
private noncomputable def L3.add (x y : L3.{u}) : L3.{u} := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, ⟨⟩⟩
private noncomputable def L3.neg (x : L3.{u}) : L3.{u} := ⟨-x.c0, -x.c1, -x.c2, ⟨⟩⟩
private noncomputable def L3.sub (x y : L3.{u}) : L3.{u} := ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, ⟨⟩⟩
private noncomputable def L3.mul (x y : L3.{u}) : L3.{u} :=
  ⟨x.c0 * y.c0 + 3 * (x.c1 * y.c2 + x.c2 * y.c1),
   x.c0 * y.c1 + x.c1 * y.c0 + 3 * (x.c2 * y.c2),
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0, ⟨⟩⟩
private noncomputable def L3.norm3 (x : L3.{u}) : Padic 3 :=
  x.c0 ^ 3 + 3 * x.c1 ^ 3 + 9 * x.c2 ^ 3 - 9 * x.c0 * x.c1 * x.c2
private noncomputable def L3.adj (x : L3.{u}) : L3.{u} :=
  ⟨x.c0 ^ 2 - 3 * x.c1 * x.c2, 3 * x.c2 ^ 2 - x.c0 * x.c1, x.c1 ^ 2 - x.c0 * x.c2, ⟨⟩⟩

private lemma L3.ext {x y : L3.{u}} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x; cases y; simp_all

private lemma padic_norm_add_eq_max {a b : Padic 3} (h : ‖a‖ ≠ ‖b‖) :
    ‖a + b‖ = max ‖a‖ ‖b‖ := by
  apply le_antisymm (Padic.nonarchimedean a b)
  rcases lt_or_gt_of_ne h with hlt | hlt
  · rw [max_eq_right hlt.le]
    by_contra hlt'
    exact h (Padic.norm_eq_of_norm_add_lt_right (not_le.1 hlt'))
  · rw [max_eq_left hlt.le]
    by_contra hlt'
    exact h (Padic.norm_eq_of_norm_add_lt_left (not_le.1 hlt'))

private lemma padic3_norm_three : ‖(3 : Padic 3)‖ = 1 / 3 := by
  have h := Padic.norm_p (p := 3)
  simpa [one_div] using h

private lemma padic3_norm_nine : ‖(9 : Padic 3)‖ = 1 / 9 := by
  rw [show (9 : Padic 3) = 3 * 3 by norm_num, norm_mul, padic3_norm_three]
  norm_num

private lemma padic3_norm_eq_zpow {a : Padic 3} (ha : a ≠ 0) :
    ‖a‖ = (3 : ℝ) ^ (-a.valuation) := by
  simpa using Padic.norm_eq_zpow_neg_valuation ha

private lemma padic3_pow3_ne_3pow3 {a b : Padic 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a ^ 3‖ ≠ ‖(3 : Padic 3) * b ^ 3‖ := by
  rw [norm_pow, norm_mul, padic3_norm_three, norm_pow,
    padic3_norm_eq_zpow ha, padic3_norm_eq_zpow hb]
  intro heq
  have h1 : ((3 : ℝ) ^ (-a.valuation)) ^ (3 : ℕ) = (3 : ℝ) ^ (-(3 * a.valuation)) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have h2 : (1 / 3 : ℝ) * ((3 : ℝ) ^ (-b.valuation)) ^ (3 : ℕ) =
      (3 : ℝ) ^ (-1 - 3 * b.valuation) := by
    rw [one_div, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  rw [h1, h2] at heq
  have h3 := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective heq
  omega

private lemma padic3_pow3_ne_9pow3 {a c : Padic 3} (ha : a ≠ 0) (hc : c ≠ 0) :
    ‖a ^ 3‖ ≠ ‖(9 : Padic 3) * c ^ 3‖ := by
  rw [norm_pow, norm_mul, padic3_norm_nine, norm_pow,
    padic3_norm_eq_zpow ha, padic3_norm_eq_zpow hc]
  intro heq
  have h1 : ((3 : ℝ) ^ (-a.valuation)) ^ (3 : ℕ) = (3 : ℝ) ^ (-(3 * a.valuation)) := by
    rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
  have h2 : (1 / 9 : ℝ) * ((3 : ℝ) ^ (-c.valuation)) ^ (3 : ℕ) =
      (3 : ℝ) ^ (-2 - 3 * c.valuation) := by
    rw [show (1 / 9 : ℝ) = (3 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  rw [h1, h2] at heq
  have h3 := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective heq
  omega

private lemma padic3_3pow3_ne_9pow3 {b c : Padic 3} (hb : b ≠ 0) (hc : c ≠ 0) :
    ‖(3 : Padic 3) * b ^ 3‖ ≠ ‖(9 : Padic 3) * c ^ 3‖ := by
  rw [norm_mul, padic3_norm_three, norm_mul, padic3_norm_nine, norm_pow, norm_pow,
    padic3_norm_eq_zpow hb, padic3_norm_eq_zpow hc]
  intro heq
  have h1 : (1 / 3 : ℝ) * ((3 : ℝ) ^ (-b.valuation)) ^ (3 : ℕ) =
      (3 : ℝ) ^ (-1 - 3 * b.valuation) := by
    rw [one_div, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  have h2 : (1 / 9 : ℝ) * ((3 : ℝ) ^ (-c.valuation)) ^ (3 : ℕ) =
      (3 : ℝ) ^ (-2 - 3 * c.valuation) := by
    rw [show (1 / 9 : ℝ) = (3 : ℝ) ^ (-2 : ℤ) by norm_num,
      ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1; ring
  rw [h1, h2] at heq
  have h3 := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective heq
  omega

private lemma norm_eq_zero_of_cube_le_zero {a : Padic 3} (h : ‖a‖ ^ 3 ≤ 0) : ‖a‖ = 0 := by
  by_contra hne
  exact not_lt.2 h (pow_pos (lt_of_le_of_ne (norm_nonneg a) (Ne.symm hne)) 3)

private lemma L3.norm_norm3 (x : L3) :
    ‖x.norm3‖ = max (‖x.c0‖ ^ 3) (max (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) := by
  have h12 : ‖(3 : Padic 3) * x.c1 ^ 3 + 9 * x.c2 ^ 3‖ =
      max (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9) := by
    have hn1 : ‖(3 : Padic 3) * x.c1 ^ 3‖ = ‖x.c1‖ ^ 3 / 3 := by
      rw [norm_mul, padic3_norm_three, norm_pow]; ring
    have hn2 : ‖(9 : Padic 3) * x.c2 ^ 3‖ = ‖x.c2‖ ^ 3 / 9 := by
      rw [norm_mul, padic3_norm_nine, norm_pow]; ring
    by_cases hb : x.c1 = 0
    · simp [hb, hn2, max_eq_right (by positivity : (0 : ℝ) ≤ ‖x.c2‖ ^ 3 / 9)]
    · by_cases hc : x.c2 = 0
      · simp [hc, hn1, max_eq_left (by positivity : (0 : ℝ) ≤ ‖x.c1‖ ^ 3 / 3)]
      · rw [padic_norm_add_eq_max (padic3_3pow3_ne_9pow3 hb hc), hn1, hn2]
  have h012 : ‖x.c0 ^ 3 + (3 * x.c1 ^ 3 + 9 * x.c2 ^ 3)‖ =
      max (‖x.c0‖ ^ 3) (max (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) := by
    by_cases ha : x.c0 = 0
    · simp [ha, h12, max_eq_right (le_trans (by positivity : (0 : ℝ) ≤ ‖x.c1‖ ^ 3 / 3) (le_max_left ..))]
    · have hne : ‖x.c0 ^ 3‖ ≠ ‖(3 : Padic 3) * x.c1 ^ 3 + 9 * x.c2 ^ 3‖ := by
        rw [h12]
        intro heq
        rcases max_choice (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9) with hm | hm <;> rw [hm] at heq
        · by_cases hb : x.c1 = 0
          · simp [hb, ha] at heq
          · exact padic3_pow3_ne_3pow3 ha hb (by rw [heq, norm_mul, padic3_norm_three, norm_pow]; ring)
        · by_cases hc : x.c2 = 0
          · simp [hc, ha] at heq
          · exact padic3_pow3_ne_9pow3 ha hc (by rw [heq, norm_mul, padic3_norm_nine, norm_pow]; ring)
      rw [padic_norm_add_eq_max hne, norm_pow, h12]
  set S : Padic 3 := x.c0 ^ 3 + (3 * x.c1 ^ 3 + 9 * x.c2 ^ 3)
  set T : Padic 3 := -(9 * x.c0 * x.c1 * x.c2)
  have hST : x.norm3 = S + T := by unfold L3.norm3; ring
  rw [hST]
  set M : ℝ := max (‖x.c0‖ ^ 3) (max (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9))
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left ..)
  rcases eq_or_lt_of_le hM0 with hMz | hMp
  · have h0 : ‖x.c0‖ = 0 := norm_eq_zero_of_cube_le_zero (by
      linarith [le_max_left (‖x.c0‖ ^ 3) (max (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9))])
    have h1 : ‖x.c1‖ = 0 := norm_eq_zero_of_cube_le_zero (by
      linarith [le_trans (le_max_left (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) (le_max_right (‖x.c0‖ ^ 3) _)])
    have h2 : ‖x.c2‖ = 0 := norm_eq_zero_of_cube_le_zero (by
      linarith [le_trans (le_max_right (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) (le_max_right (‖x.c0‖ ^ 3) _)])
    simp [S, T, norm_eq_zero.1 h0, norm_eq_zero.1 h1, norm_eq_zero.1 h2, ← hMz]
  · have hTlt : ‖T‖ < M := by
      have hT : ‖T‖ = ‖x.c0‖ * ‖x.c1‖ * ‖x.c2‖ / 9 := by
        simp only [T, norm_neg, norm_mul, padic3_norm_nine]; ring
      have hc0 : ‖x.c0‖ ^ 3 ≤ M := le_max_left ..
      have hc1 : ‖x.c1‖ ^ 3 / 3 ≤ M := le_trans (le_max_left ..) (le_max_right ..)
      have hc2 : ‖x.c2‖ ^ 3 / 9 ≤ M := le_trans (le_max_right ..) (le_max_right ..)
      have hcube : ‖T‖ ^ 3 < M ^ 3 := by
        have hmul : (‖x.c0‖ ^ 3) * (‖x.c1‖ ^ 3 / 3) * (‖x.c2‖ ^ 3 / 9) ≤ M * M * M := by
          have h12' : (‖x.c0‖ ^ 3) * (‖x.c1‖ ^ 3 / 3) ≤ M * M :=
            mul_le_mul hc0 hc1 (by positivity) hM0
          exact mul_le_mul h12' hc2 (by positivity) (by positivity)
        have hT3 : ‖T‖ ^ 3 = (1 / 27 : ℝ) * ((‖x.c0‖ ^ 3) * (‖x.c1‖ ^ 3 / 3) * (‖x.c2‖ ^ 3 / 9)) := by
          rw [hT]; ring
        have hM3 : 0 < M ^ 3 := pow_pos hMp 3
        linarith [show M * M * M = M ^ 3 by ring]
      exact lt_of_pow_lt_pow_left₀ 3 hM0 hcube
    have hS : ‖S‖ = M := h012
    rw [padic_norm_add_eq_max (by rw [hS]; exact hTlt.ne'), hS, max_eq_left hTlt.le]

private lemma L3.norm3_ne_zero_raw {x : L3.{u}} (hx : x ≠ L3.zero) : x.norm3 ≠ 0 := by
  intro h
  have hn := x.norm_norm3
  rw [h, norm_zero] at hn
  have h0 : ‖x.c0‖ = 0 := norm_eq_zero_of_cube_le_zero (by
    linarith [le_max_left (‖x.c0‖ ^ 3) (max (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9))])
  have h1 : ‖x.c1‖ = 0 := norm_eq_zero_of_cube_le_zero (by
    linarith [le_trans (le_max_left (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) (le_max_right (‖x.c0‖ ^ 3) _)])
  have h2 : ‖x.c2‖ = 0 := norm_eq_zero_of_cube_le_zero (by
    linarith [le_trans (le_max_right (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) (le_max_right (‖x.c0‖ ^ 3) _)])
  exact hx (L3.ext (norm_eq_zero.1 h0) (norm_eq_zero.1 h1) (norm_eq_zero.1 h2))

private lemma L3.mul_assoc_raw (a b c : L3.{u}) :
    L3.mul (L3.mul a b) c = L3.mul a (L3.mul b c) :=
  L3.ext (by simp only [L3.mul]; ring) (by simp only [L3.mul]; ring) (by simp only [L3.mul]; ring)

private lemma L3.mul_comm_raw (a b : L3.{u}) : L3.mul a b = L3.mul b a :=
  L3.ext (by simp only [L3.mul]; ring) (by simp only [L3.mul]; ring) (by simp only [L3.mul]; ring)

private lemma L3.one_mul_raw (a : L3.{u}) : L3.mul L3.one a = a :=
  L3.ext (by simp only [L3.mul, L3.one]; ring) (by simp only [L3.mul, L3.one]; ring)
    (by simp only [L3.mul, L3.one]; ring)

private lemma L3.left_distrib_raw (a b c : L3.{u}) :
    L3.mul a (L3.add b c) = L3.add (L3.mul a b) (L3.mul a c) :=
  L3.ext (by simp only [L3.mul, L3.add]; ring) (by simp only [L3.mul, L3.add]; ring)
    (by simp only [L3.mul, L3.add]; ring)

private noncomputable instance instFieldL3 : Field L3.{u} where
  toCommRing := @CommRing.ofMinimalAxioms L3.{u}
    ⟨L3.add⟩ ⟨L3.mul⟩ ⟨L3.neg⟩ ⟨L3.zero⟩ ⟨L3.one⟩
    (fun a b c => L3.ext (add_assoc a.c0 b.c0 c.c0) (add_assoc a.c1 b.c1 c.c1) (add_assoc a.c2 b.c2 c.c2))
    (fun a => L3.ext (zero_add a.c0) (zero_add a.c1) (zero_add a.c2))
    (fun a => L3.ext (neg_add_cancel a.c0) (neg_add_cancel a.c1) (neg_add_cancel a.c2))
    L3.mul_assoc_raw L3.mul_comm_raw L3.one_mul_raw L3.left_distrib_raw
  inv x :=
    ⟨x.norm3⁻¹ * (x.c0 ^ 2 - 3 * x.c1 * x.c2),
     x.norm3⁻¹ * (3 * x.c2 ^ 2 - x.c0 * x.c1),
     x.norm3⁻¹ * (x.c1 ^ 2 - x.c0 * x.c2), ⟨⟩⟩
  exists_pair_ne := ⟨L3.zero, L3.one, fun h => zero_ne_one (congrArg L3.c0 h)⟩
  mul_inv_cancel := fun x hx => by
    have hd : x.norm3 ≠ 0 := L3.norm3_ne_zero_raw hx
    apply L3.ext
    · change x.c0 * (x.norm3⁻¹ * (x.c0 ^ 2 - 3 * x.c1 * x.c2)) +
          3 * (x.c1 * (x.norm3⁻¹ * (x.c1 ^ 2 - x.c0 * x.c2)) +
          x.c2 * (x.norm3⁻¹ * (3 * x.c2 ^ 2 - x.c0 * x.c1))) = 1
      have : x.c0 * (x.norm3⁻¹ * (x.c0 ^ 2 - 3 * x.c1 * x.c2)) +
          3 * (x.c1 * (x.norm3⁻¹ * (x.c1 ^ 2 - x.c0 * x.c2)) +
          x.c2 * (x.norm3⁻¹ * (3 * x.c2 ^ 2 - x.c0 * x.c1))) = x.norm3⁻¹ * x.norm3 := by
        unfold L3.norm3; ring
      rw [this, inv_mul_cancel₀ hd]
    · change x.c0 * (x.norm3⁻¹ * (3 * x.c2 ^ 2 - x.c0 * x.c1)) +
          x.c1 * (x.norm3⁻¹ * (x.c0 ^ 2 - 3 * x.c1 * x.c2)) +
          3 * (x.c2 * (x.norm3⁻¹ * (x.c1 ^ 2 - x.c0 * x.c2))) = 0; ring
    · change x.c0 * (x.norm3⁻¹ * (x.c1 ^ 2 - x.c0 * x.c2)) +
          x.c1 * (x.norm3⁻¹ * (3 * x.c2 ^ 2 - x.c0 * x.c1)) +
          x.c2 * (x.norm3⁻¹ * (x.c0 ^ 2 - 3 * x.c1 * x.c2)) = 0; ring
  inv_zero := by
    apply L3.ext
    · change (0 ^ 3 + 3 * 0 ^ 3 + 9 * 0 ^ 3 - 9 * 0 * 0 * 0 : Padic 3)⁻¹ * (0 ^ 2 - 3 * 0 * 0) = 0; simp
    · change (0 ^ 3 + 3 * 0 ^ 3 + 9 * 0 ^ 3 - 9 * 0 * 0 * 0 : Padic 3)⁻¹ * (3 * 0 ^ 2 - 0 * 0) = 0; simp
    · change (0 ^ 3 + 3 * 0 ^ 3 + 9 * 0 ^ 3 - 9 * 0 * 0 * 0 : Padic 3)⁻¹ * (0 ^ 2 - 0 * 0) = 0; simp
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

@[local simp] private lemma L3.zero_c0 : (0 : L3.{u}).c0 = 0 := rfl
@[local simp] private lemma L3.zero_c1 : (0 : L3.{u}).c1 = 0 := rfl
@[local simp] private lemma L3.zero_c2 : (0 : L3.{u}).c2 = 0 := rfl
@[local simp] private lemma L3.one_c0 : (1 : L3.{u}).c0 = 1 := rfl
@[local simp] private lemma L3.one_c1 : (1 : L3.{u}).c1 = 0 := rfl
@[local simp] private lemma L3.one_c2 : (1 : L3.{u}).c2 = 0 := rfl
@[local simp] private lemma L3.add_c0 (x y : L3.{u}) : (x + y).c0 = x.c0 + y.c0 := rfl
@[local simp] private lemma L3.add_c1 (x y : L3.{u}) : (x + y).c1 = x.c1 + y.c1 := rfl
@[local simp] private lemma L3.add_c2 (x y : L3.{u}) : (x + y).c2 = x.c2 + y.c2 := rfl
@[local simp] private lemma L3.neg_c0 (x : L3.{u}) : (-x).c0 = -x.c0 := rfl
@[local simp] private lemma L3.neg_c1 (x : L3.{u}) : (-x).c1 = -x.c1 := rfl
@[local simp] private lemma L3.neg_c2 (x : L3.{u}) : (-x).c2 = -x.c2 := rfl
@[local simp] private lemma L3.sub_c0 (x y : L3.{u}) : (x - y).c0 = x.c0 - y.c0 := by
  rw [sub_eq_add_neg, L3.add_c0, L3.neg_c0, sub_eq_add_neg]
@[local simp] private lemma L3.sub_c1 (x y : L3.{u}) : (x - y).c1 = x.c1 - y.c1 := by
  rw [sub_eq_add_neg, L3.add_c1, L3.neg_c1, sub_eq_add_neg]
@[local simp] private lemma L3.sub_c2 (x y : L3.{u}) : (x - y).c2 = x.c2 - y.c2 := by
  rw [sub_eq_add_neg, L3.add_c2, L3.neg_c2, sub_eq_add_neg]
@[local simp] private lemma L3.mul_c0 (x y : L3.{u}) :
    (x * y).c0 = x.c0 * y.c0 + 3 * (x.c1 * y.c2 + x.c2 * y.c1) := rfl
@[local simp] private lemma L3.mul_c1 (x y : L3.{u}) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + 3 * (x.c2 * y.c2) := rfl
@[local simp] private lemma L3.mul_c2 (x y : L3.{u}) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl

private lemma L3.norm3_mul (x y : L3.{u}) : (x * y).norm3 = x.norm3 * y.norm3 := by
  simp only [L3.norm3, L3.mul_c0, L3.mul_c1, L3.mul_c2]; ring

private lemma L3.norm3_ne_zero {x : L3.{u}} (hx : x ≠ 0) : x.norm3 ≠ 0 :=
  L3.norm3_ne_zero_raw hx

private noncomputable def embQ3 : Padic 3 →+* L3.{u} where
  toFun r := ⟨r, 0, 0, ⟨⟩⟩
  map_one' := L3.ext (by simp) (by simp) (by simp)
  map_mul' _ _ := L3.ext (by simp) (by simp) (by simp)
  map_zero' := L3.ext (by simp) (by simp) (by simp)
  map_add' _ _ := L3.ext (by simp) (by simp) (by simp)

private noncomputable instance instAlgebraQ3L3 : Algebra (Padic 3) L3.{u} := embQ3.toAlgebra

private noncomputable def linEquivL3 : L3.{u} ≃ₗ[Padic 3] (Fin 3 → Padic 3) where
  toFun x := ![x.c0, x.c1, x.c2]
  invFun v := ⟨v 0, v 1, v 2, ⟨⟩⟩
  left_inv x := by cases x; rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by
    ext i
    have hsm : (r • x : L3.{u}) = embQ3 r * x := rfl
    fin_cases i <;> simp [hsm, embQ3]

private instance instFiniteQ3L3 : Module.Finite (Padic 3) L3.{u} :=
  Module.Finite.equiv linEquivL3.symm

private noncomputable abbrev R3 := ↥(ringOfIntegers 3 L3.{u})
private noncomputable abbrev m3 : Ideal R3.{u} := Ring.jacobson R3.{u}
private noncomputable abbrev K3 := firstCongruence m3.{u}

private lemma L3.algebraMap_eq (r : Padic 3) :
    algebraMap (Padic 3) L3.{u} r = ⟨r, 0, 0, ⟨⟩⟩ := rfl

private lemma L3.norm3_algebraMap (r : Padic 3) :
    (algebraMap (Padic 3) L3.{u} r).norm3 = r ^ 3 := by
  simp [L3.algebraMap_eq, L3.norm3]

private lemma L3.norm3_pow (x : L3) (n : ℕ) : (x ^ n).norm3 = x.norm3 ^ n := by
  induction n with
  | zero => simp [L3.norm3]
  | succ n ih => rw [pow_succ, L3.norm3_mul, ih, pow_succ]

private lemma L3.norm3_neg (x : L3) : (-x).norm3 = -x.norm3 := by
  simp only [L3.norm3, L3.neg_c0, L3.neg_c1, L3.neg_c2]; ring

private lemma L3.norm_norm3_add_le (x y : L3) :
    ‖(x + y).norm3‖ ≤ max ‖x.norm3‖ ‖y.norm3‖ := by
  rw [L3.norm_norm3, L3.norm_norm3, L3.norm_norm3]
  have h0 : ‖(x + y).c0‖ ^ 3 ≤ max (‖x.c0‖ ^ 3) (‖y.c0‖ ^ 3) := by
    rw [L3.add_c0]
    calc ‖x.c0 + y.c0‖ ^ 3 ≤ (max ‖x.c0‖ ‖y.c0‖) ^ 3 :=
          pow_le_pow_left₀ (norm_nonneg _) (Padic.nonarchimedean _ _) 3
      _ = max (‖x.c0‖ ^ 3) (‖y.c0‖ ^ 3) := by
          rcases le_total ‖x.c0‖ ‖y.c0‖ with h | h
          · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 3)]
          · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 3)]
  have h1 : ‖(x + y).c1‖ ^ 3 / 3 ≤ max (‖x.c1‖ ^ 3 / 3) (‖y.c1‖ ^ 3 / 3) := by
    rw [L3.add_c1]
    have : ‖x.c1 + y.c1‖ ^ 3 ≤ max (‖x.c1‖ ^ 3) (‖y.c1‖ ^ 3) := by
      calc ‖x.c1 + y.c1‖ ^ 3 ≤ (max ‖x.c1‖ ‖y.c1‖) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) (Padic.nonarchimedean _ _) 3
        _ = max (‖x.c1‖ ^ 3) (‖y.c1‖ ^ 3) := by
            rcases le_total ‖x.c1‖ ‖y.c1‖ with h | h
            · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 3)]
            · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 3)]
    rcases le_total (‖x.c1‖ ^ 3) (‖y.c1‖ ^ 3) with h | h
    · rw [max_eq_right h] at this; exact le_trans (by linarith) (le_max_right ..)
    · rw [max_eq_left h] at this; exact le_trans (by linarith) (le_max_left ..)
  have h2 : ‖(x + y).c2‖ ^ 3 / 9 ≤ max (‖x.c2‖ ^ 3 / 9) (‖y.c2‖ ^ 3 / 9) := by
    rw [L3.add_c2]
    have : ‖x.c2 + y.c2‖ ^ 3 ≤ max (‖x.c2‖ ^ 3) (‖y.c2‖ ^ 3) := by
      calc ‖x.c2 + y.c2‖ ^ 3 ≤ (max ‖x.c2‖ ‖y.c2‖) ^ 3 :=
            pow_le_pow_left₀ (norm_nonneg _) (Padic.nonarchimedean _ _) 3
        _ = max (‖x.c2‖ ^ 3) (‖y.c2‖ ^ 3) := by
            rcases le_total ‖x.c2‖ ‖y.c2‖ with h | h
            · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h 3)]
            · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h 3)]
    rcases le_total (‖x.c2‖ ^ 3) (‖y.c2‖ ^ 3) with h | h
    · rw [max_eq_right h] at this; exact le_trans (by linarith) (le_max_right ..)
    · rw [max_eq_left h] at this; exact le_trans (by linarith) (le_max_left ..)
  simp only [max_le_iff] at h0 h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans h0 (max_le_max (le_max_left ..) (le_max_left ..))
  · exact le_trans h1 (max_le_max (le_trans (le_max_left ..) (le_max_right ..))
      (le_trans (le_max_left ..) (le_max_right ..)))
  · exact le_trans h2 (max_le_max (le_trans (le_max_right ..) (le_max_right ..))
      (le_trans (le_max_right ..) (le_max_right ..)))

private lemma L3.norm_norm3_sum_le {ι : Type*} (s : Finset ι) (f : ι → L3) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖(f i).norm3‖ ≤ B) : ‖(∑ i ∈ s, f i).norm3‖ ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simpa [L3.norm3] using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (L3.norm_norm3_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma L3.norm_norm3_sum_lt {ι : Type*} (s : Finset ι) (f : ι → L3) {B : ℝ} (hB : 0 < B)
    (hf : ∀ i ∈ s, ‖(f i).norm3‖ < B) : ‖(∑ i ∈ s, f i).norm3‖ < B := by
  classical
  induction s using Finset.induction with
  | empty => simpa [L3.norm3] using hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (L3.norm_norm3_add_le _ _)
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma padic3_norm_le_one_of_pow3_le_nine {r : Padic 3} (hr : ‖r‖ ^ 3 ≤ 9) : ‖r‖ ≤ 1 := by
  by_cases h0 : r = 0
  · simp [h0]
  · rw [padic3_norm_eq_zpow h0] at hr ⊢
    have h1 : ((3 : ℝ) ^ (-r.valuation)) ^ (3 : ℕ) = (3 : ℝ) ^ (-(3 * r.valuation)) := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
    have h2 : (9 : ℝ) = (3 : ℝ) ^ (2 : ℤ) := by norm_num
    rw [h1, h2] at hr
    have hle : -(3 * r.valuation) ≤ 2 :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hr
    have hle' : -r.valuation ≤ 0 := by omega
    exact (zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 3)).2 hle'

private lemma L3.pi_pow_three : L3.pi ^ 3 = algebraMap (Padic 3) L3 3 := by
  apply L3.ext <;> simp [L3.pi, L3.algebraMap_eq, pow_succ]

private lemma L3.mem_R3_iff (x : L3.{u}) : x ∈ ringOfIntegers 3 L3.{u} ↔ ‖x.norm3‖ ≤ 1 := by
  let _ : Algebra (PadicInt 3) L3 :=
    ((algebraMap (Padic 3) L3).comp PadicInt.Coe.ringHom).toAlgebra
  change IsIntegral (PadicInt 3) x ↔ ‖x.norm3‖ ≤ 1
  constructor
  · rintro ⟨P, hP, hPx⟩
    by_contra hgt
    push Not at hgt
    set d := P.natDegree
    have hsum : x ^ d + ∑ i ∈ Finset.range d,
        algebraMap (PadicInt 3) L3 (P.coeff i) * x ^ i = 0 := by
      rw [← hPx, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree,
        map_one, one_mul, add_comm]
    have hxd : x ^ d = -∑ i ∈ Finset.range d,
        algebraMap (PadicInt 3) L3 (P.coeff i) * x ^ i := eq_neg_of_add_eq_zero_left hsum
    have hlhs : ‖(x ^ d).norm3‖ = ‖x.norm3‖ ^ d := by rw [L3.norm3_pow, norm_pow]
    have hrhs : ‖(x ^ d).norm3‖ < ‖x.norm3‖ ^ d := by
      rw [hxd, L3.norm3_neg, norm_neg]
      refine L3.norm_norm3_sum_lt _ _ (pow_pos (by linarith) d) fun i hi => ?_
      have hid : i < d := Finset.mem_range.1 hi
      have hcoef : ‖(algebraMap (PadicInt 3) L3 (P.coeff i)).norm3‖ ≤ 1 := by
        change ‖(algebraMap (Padic 3) L3 (P.coeff i : Padic 3)).norm3‖ ≤ 1
        rw [L3.norm3_algebraMap, norm_pow]
        have hle : ‖(P.coeff i : Padic 3)‖ ≤ 1 := PadicInt.norm_le_one _
        exact pow_le_one₀ (norm_nonneg _) hle
      rw [L3.norm3_mul, norm_mul, L3.norm3_pow, norm_pow]
      calc ‖(algebraMap (PadicInt 3) L3 (P.coeff i)).norm3‖ * ‖x.norm3‖ ^ i
          ≤ 1 * ‖x.norm3‖ ^ i := mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = ‖x.norm3‖ ^ i := one_mul _
        _ < ‖x.norm3‖ ^ d := pow_lt_pow_right₀ hgt hid
    linarith
  · intro hle
    rw [L3.norm_norm3] at hle
    have h0 : ‖x.c0‖ ≤ 1 :=
      padic3_norm_le_one_of_pow3_le_nine (by linarith [le_max_left (‖x.c0‖ ^ 3) (max (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9))])
    have h1 : ‖x.c1‖ ≤ 1 :=
      padic3_norm_le_one_of_pow3_le_nine
        (by linarith [le_trans (le_max_left (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) (le_max_right (‖x.c0‖ ^ 3) _)])
    have h2 : ‖x.c2‖ ≤ 1 :=
      padic3_norm_le_one_of_pow3_le_nine
        (by linarith [le_trans (le_max_right (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) (le_max_right (‖x.c0‖ ^ 3) _)])
    have hpi : IsIntegral (PadicInt 3) L3.pi := by
      refine ⟨Polynomial.X ^ 3 - Polynomial.C (3 : PadicInt 3), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C _ (by decide)
      · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Polynomial.eval₂_C, sub_eq_zero]
        exact L3.pi_pow_three
    let a0 : PadicInt 3 := ⟨x.c0, h0⟩
    let a1 : PadicInt 3 := ⟨x.c1, h1⟩
    let a2 : PadicInt 3 := ⟨x.c2, h2⟩
    have halg (a : PadicInt 3) : algebraMap (PadicInt 3) L3.{u} a = ⟨(a : Padic 3), 0, 0, ⟨⟩⟩ := rfl
    have hx : x = algebraMap (PadicInt 3) L3 a0 +
        algebraMap (PadicInt 3) L3 a1 * L3.pi +
        algebraMap (PadicInt 3) L3 a2 * L3.pi ^ 2 := by
      rw [halg, halg, halg]
      have ha0 : (a0 : Padic 3) = x.c0 := rfl
      have ha1 : (a1 : Padic 3) = x.c1 := rfl
      have ha2 : (a2 : Padic 3) = x.c2 := rfl
      apply L3.ext <;> simp [ha0, ha1, ha2, L3.pi, pow_two]
    rw [hx]
    exact (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hpi)).add
      (isIntegral_algebraMap.mul (hpi.pow 2))

private lemma L3.mem_R3_coords {x : L3} :
    x ∈ ringOfIntegers 3 L3 ↔ ‖x.c0‖ ≤ 1 ∧ ‖x.c1‖ ≤ 1 ∧ ‖x.c2‖ ≤ 1 := by
  rw [L3.mem_R3_iff, L3.norm_norm3]
  constructor
  · intro h
    refine ⟨padic3_norm_le_one_of_pow3_le_nine ?_, padic3_norm_le_one_of_pow3_le_nine ?_,
      padic3_norm_le_one_of_pow3_le_nine ?_⟩
    · linarith [le_max_left (‖x.c0‖ ^ 3) (max (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9))]
    · linarith [le_trans (le_max_left (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) (le_max_right (‖x.c0‖ ^ 3) _)]
    · linarith [le_trans (le_max_right (‖x.c1‖ ^ 3 / 3) (‖x.c2‖ ^ 3 / 9)) (le_max_right (‖x.c0‖ ^ 3) _)]
  · rintro ⟨h0, h1, h2⟩
    have p0 : ‖x.c0‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) h0
    have p1 : ‖x.c1‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    have p2 : ‖x.c2‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) h2
    exact max_le p0 (max_le (by linarith) (by linarith))

private lemma L3.norm_norm3_le_one_third_of_lt_one {x : L3} (hx : ‖x.norm3‖ < 1) :
    ‖x.norm3‖ ≤ 1 / 3 := by
  by_cases h0 : x.norm3 = 0
  · simp [h0]
  · rw [padic3_norm_eq_zpow h0] at hx ⊢
    have hlt : -x.norm3.valuation < 0 :=
      (zpow_lt_one_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hx
    have hle : -x.norm3.valuation ≤ -1 := by omega
    calc (3 : ℝ) ^ (-x.norm3.valuation) ≤ (3 : ℝ) ^ (-1 : ℤ) :=
          (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).2 hle
      _ = 1 / 3 := by norm_num

private lemma R3.isUnit_iff (x : R3) : IsUnit x ↔ ‖(x : L3).norm3‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖((u : R3) : L3).norm3‖ ≤ 1 := (L3.mem_R3_iff _).1 u.1.2
    have h2 : ‖((u⁻¹ : R3ˣ) : L3).norm3‖ ≤ 1 := (L3.mem_R3_iff _).1 (u⁻¹ : R3ˣ).1.2
    have hmul : ‖((u : R3) : L3).norm3‖ * ‖((u⁻¹ : R3ˣ) : L3).norm3‖ = 1 := by
      rw [← norm_mul, ← L3.norm3_mul]
      have : (((u : R3) : L3) * ((u⁻¹ : R3ˣ) : L3)) = 1 := by
        exact_mod_cast u.mul_inv
      rw [this]; simp [L3.norm3]
    nlinarith [norm_nonneg ((u : R3) : L3).norm3, norm_nonneg ((u⁻¹ : R3ˣ) : L3).norm3]
  · intro h1
    have hne : (x : L3) ≠ 0 := by
      intro h0; rw [h0] at h1; simp [L3.norm3] at h1
    have hinv_norm : ‖((x : L3)⁻¹).norm3‖ = 1 := by
      have hm : ‖(x : L3).norm3‖ * ‖((x : L3)⁻¹).norm3‖ = 1 := by
        rw [← norm_mul, ← L3.norm3_mul, mul_inv_cancel₀ hne]; simp [L3.norm3]
      rw [h1, one_mul] at hm; exact hm
    let y : R3 := ⟨(x : L3)⁻¹, (L3.mem_R3_iff _).2 hinv_norm.le⟩
    exact ⟨⟨x, y, Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, rfl⟩

private lemma R3.mem_m3_iff (x : R3) : x ∈ m3 ↔ ‖(x : L3).norm3‖ < 1 := by
  change x ∈ Ring.jacobson R3 ↔ ‖(x : L3).norm3‖ < 1
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
  constructor
  · intro h
    by_contra hge
    have heq : ‖(x : L3).norm3‖ = 1 := le_antisymm ((L3.mem_R3_iff _).1 x.2) (not_lt.1 hge)
    obtain ⟨u, hu⟩ := (R3.isUnit_iff x).2 heq
    have h0 := h (-u.inv)
    have hzero : x * (-u.inv) + 1 = 0 := by
      rw [← hu, mul_neg, u.val_inv, neg_add_cancel]
    rw [hzero] at h0
    exact not_isUnit_zero h0
  · intro hlt y
    rw [R3.isUnit_iff]
    have hxy : ‖((x * y : R3) : L3).norm3‖ < 1 := by
      change ‖((x : L3) * (y : L3)).norm3‖ < 1
      rw [L3.norm3_mul, norm_mul]
      have hy : ‖(y : L3).norm3‖ ≤ 1 := (L3.mem_R3_iff _).1 y.2
      nlinarith [norm_nonneg (x : L3).norm3, norm_nonneg (y : L3).norm3]
    have hle : ‖(((x * y + 1 : R3) : L3)).norm3‖ ≤ 1 := (L3.mem_R3_iff _).1 (x * y + 1).2
    have hge : 1 ≤ ‖(((x * y + 1 : R3) : L3)).norm3‖ := by
      by_contra hlt'
      have h1 : ‖(1 : L3).norm3‖ = 1 := by simp [L3.norm3]
      have hadd := L3.norm_norm3_add_le (((x * y + 1 : R3) : L3)) (-((x * y : R3) : L3))
      have heq : (((x * y + 1 : R3) : L3)) + -((x * y : R3) : L3) = 1 := by
        change (x : L3) * (y : L3) + 1 + -((x : L3) * (y : L3)) = 1; ring
      rw [heq, h1, L3.norm3_neg, norm_neg] at hadd
      exact not_lt.2 hadd (max_lt (not_le.1 hlt') hxy)
    exact le_antisymm hle hge

private lemma R3.norm_le_pow_of_mem_m3_pow {k : ℕ} {x : R3} (hx : x ∈ m3 ^ k) :
    ‖(x : L3).norm3‖ ≤ (1 / 3 : ℝ) ^ k := by
  induction k generalizing x with
  | zero =>
    simpa using (L3.mem_R3_iff _).1 x.2
  | succ k ih =>
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have ha' : ‖(a : L3).norm3‖ ≤ 1 / 3 :=
        L3.norm_norm3_le_one_third_of_lt_one ((R3.mem_m3_iff a).1 ha)
      have hb' : ‖(b : L3).norm3‖ ≤ (1 / 3 : ℝ) ^ k := ih hb
      change ‖((a : L3) * (b : L3)).norm3‖ ≤ (1 / 3 : ℝ) ^ (k + 1)
      rw [L3.norm3_mul, norm_mul, pow_succ']
      exact mul_le_mul ha' hb' (norm_nonneg _) (by norm_num)
    · intro u v hu hv
      change ‖((u : L3) + (v : L3)).norm3‖ ≤ (1 / 3 : ℝ) ^ (k + 1)
      exact (L3.norm_norm3_add_le _ _).trans (max_le hu hv)

private noncomputable def piR : R3.{u} :=
  ⟨L3.pi.{u}, (L3.mem_R3_coords).2 ⟨by simp [L3.pi], by simp [L3.pi], by simp [L3.pi]⟩⟩

private lemma piR_mem_m3 : piR.{u} ∈ m3.{u} := by
  rw [R3.mem_m3_iff]
  change ‖L3.pi.{u}.norm3‖ < 1
  rw [L3.norm_norm3]; simp [L3.pi]; norm_num

private lemma piR_pow_three : piR.{u} ^ 3 = (3 : R3.{u}) := by
  apply Subtype.ext
  change L3.pi.{u} ^ 3 = (3 : L3.{u})
  rw [L3.pi_pow_three]
  exact map_ofNat (algebraMap (Padic 3) L3.{u}) 3

private lemma three_pow_mul_piR_mem_m3_pow (N : ℕ) : (3 : R3.{u}) ^ N * piR.{u} ∈ m3.{u} ^ N := by
  rw [← piR_pow_three, ← pow_mul, ← pow_succ]
  exact Ideal.pow_le_pow_right (by omega : N ≤ 3 * N + 1) (Ideal.pow_mem_pow piR_mem_m3 _)

private lemma three_pow_mul_piR_sq_mem_m3_pow (N : ℕ) : (3 : R3.{u}) ^ N * piR.{u} ^ 2 ∈ m3.{u} ^ N := by
  rw [← piR_pow_three, ← pow_mul, ← pow_add]
  exact Ideal.pow_le_pow_right (by omega : N ≤ 3 * N + 2) (Ideal.pow_mem_pow piR_mem_m3 _)

-- Subgroup G of K3 = firstCongruence m3
private def inGMat (M : Matrix (Fin 2) (Fin 2) R3) : Prop :=
  ((M 0 0 : R3) : L3).c1 = 0 ∧ ((M 0 0 : R3) : L3).c2 = 0 ∧
  ((M 1 1 : R3) : L3).c1 = 0 ∧ ((M 1 1 : R3) : L3).c2 = 0 ∧
  ((M 0 1 : R3) : L3).c0 = 0 ∧ ((M 0 1 : R3) : L3).c1 = 0 ∧
  ((M 1 0 : R3) : L3).c0 = 0 ∧ ((M 1 0 : R3) : L3).c2 = 0

private lemma inGMat_one : inGMat 1 := by
  simp [inGMat]

private lemma inGMat_mul {A B : Matrix (Fin 2) (Fin 2) R3} (hA : inGMat A) (hB : inGMat B) :
    inGMat (A * B) := by
  rcases hA with ⟨a001, a002, a111, a112, a010, a011, a100, a102⟩
  rcases hB with ⟨b001, b002, b111, b112, b010, b011, b100, b102⟩
  simp only [inGMat, Matrix.mul_apply, Fin.sum_univ_two, Subring.coe_add, Subring.coe_mul,
    L3.add_c0, L3.add_c1, L3.add_c2, L3.mul_c0, L3.mul_c1, L3.mul_c2,
    a001, a002, a111, a112, a010, a011, a100, a102,
    b001, b002, b111, b112, b010, b011, b100, b102]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma inGMat_inv (A : Matrix.SpecialLinearGroup (Fin 2) R3) (hA : inGMat A.1) :
    inGMat (A⁻¹).1 := by
  rcases hA with ⟨a001, a002, a111, a112, a010, a011, a100, a102⟩
  have hinv : (A⁻¹).1 = Matrix.adjugate A.1 := Matrix.SpecialLinearGroup.coe_inv A
  rw [hinv, Matrix.adjugate_fin_two]
  simp [inGMat, a001, a002, a111, a112, a010, a011, a100, a102]

private noncomputable def G3 : Subgroup K3.{u} where
  carrier := {g : K3 | inGMat g.1.1}
  one_mem' := inGMat_one
  mul_mem' := fun ha hb => inGMat_mul ha hb
  inv_mem' := fun {a} ha => inGMat_inv a.1 ha

-- Closedness of G3 in K3 under the m3-adic topology
private lemma isClosed_coord_zero_c0 :
    @IsClosed R3 m3.adicTopology {x : R3 | (x : L3).c0 = 0} := by
  let _ : TopologicalSpace R3 := m3.adicTopology
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hne : (x : L3).c0 ≠ 0 := hx
  have hpos : 0 < ‖(x : L3).c0‖ ^ 3 := pow_pos (norm_pos_iff.2 hne) 3
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 3 : ℝ) < 1)
  rw [(m3.hasBasis_nhds_adic x).mem_iff]
  refine ⟨N, trivial, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  intro hzero
  have hdnorm : ‖(d : L3).norm3‖ ≤ (1 / 3 : ℝ) ^ N := R3.norm_le_pow_of_mem_m3_pow hd
  have hdc0 : ‖(d : L3).c0‖ ^ 3 ≤ ‖(d : L3).norm3‖ := by
    rw [L3.norm_norm3]; exact le_max_left ..
  have heq : (d : L3).c0 = -(x : L3).c0 := by
    change ((x + d : R3) : L3).c0 = 0 at hzero
    simp only [Subring.coe_add, L3.add_c0] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  rw [heq, norm_neg] at hdc0
  linarith

private lemma isClosed_coord_zero_c1 :
    @IsClosed R3 m3.adicTopology {x : R3 | (x : L3).c1 = 0} := by
  let _ : TopologicalSpace R3 := m3.adicTopology
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hne : (x : L3).c1 ≠ 0 := hx
  have hpos : 0 < ‖(x : L3).c1‖ ^ 3 / 3 := div_pos (pow_pos (norm_pos_iff.2 hne) 3) (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 3 : ℝ) < 1)
  rw [(m3.hasBasis_nhds_adic x).mem_iff]
  refine ⟨N, trivial, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  intro hzero
  have hdnorm : ‖(d : L3).norm3‖ ≤ (1 / 3 : ℝ) ^ N := R3.norm_le_pow_of_mem_m3_pow hd
  have hdc1 : ‖(d : L3).c1‖ ^ 3 / 3 ≤ ‖(d : L3).norm3‖ := by
    rw [L3.norm_norm3]; exact le_trans (le_max_left ..) (le_max_right ..)
  have heq : (d : L3).c1 = -(x : L3).c1 := by
    change ((x + d : R3) : L3).c1 = 0 at hzero
    simp only [Subring.coe_add, L3.add_c1] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  rw [heq, norm_neg] at hdc1
  linarith

private lemma isClosed_coord_zero_c2 :
    @IsClosed R3 m3.adicTopology {x : R3 | (x : L3).c2 = 0} := by
  let _ : TopologicalSpace R3 := m3.adicTopology
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hne : (x : L3).c2 ≠ 0 := hx
  have hpos : 0 < ‖(x : L3).c2‖ ^ 3 / 9 := div_pos (pow_pos (norm_pos_iff.2 hne) 3) (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 3 : ℝ) < 1)
  rw [(m3.hasBasis_nhds_adic x).mem_iff]
  refine ⟨N, trivial, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  intro hzero
  have hdnorm : ‖(d : L3).norm3‖ ≤ (1 / 3 : ℝ) ^ N := R3.norm_le_pow_of_mem_m3_pow hd
  have hdc2 : ‖(d : L3).c2‖ ^ 3 / 9 ≤ ‖(d : L3).norm3‖ := by
    rw [L3.norm_norm3]; exact le_trans (le_max_right ..) (le_max_right ..)
  have heq : (d : L3).c2 = -(x : L3).c2 := by
    change ((x + d : R3) : L3).c2 = 0 at hzero
    simp only [Subring.coe_add, L3.add_c2] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  rw [heq, norm_neg] at hdc2
  linarith

private lemma G3_isClosed :
    let _ : TopologicalSpace R3 := m3.adicTopology
    IsClosed (G3 : Set K3) := by
  let _ : TopologicalSpace R3 := m3.adicTopology
  have hcont (i j : Fin 2) : Continuous (fun g : K3 => g.1.1 i j) := by
    have h1 : Continuous (fun g : K3 => g.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_apply j).comp ((continuous_apply i).comp h1)
  have hset : (G3 : Set K3) =
      ((fun g : K3 => g.1.1 0 0) ⁻¹' {x : R3 | (x : L3).c1 = 0}) ∩
      ((fun g : K3 => g.1.1 0 0) ⁻¹' {x : R3 | (x : L3).c2 = 0}) ∩
      ((fun g : K3 => g.1.1 1 1) ⁻¹' {x : R3 | (x : L3).c1 = 0}) ∩
      ((fun g : K3 => g.1.1 1 1) ⁻¹' {x : R3 | (x : L3).c2 = 0}) ∩
      ((fun g : K3 => g.1.1 0 1) ⁻¹' {x : R3 | (x : L3).c0 = 0}) ∩
      ((fun g : K3 => g.1.1 0 1) ⁻¹' {x : R3 | (x : L3).c1 = 0}) ∩
      ((fun g : K3 => g.1.1 1 0) ⁻¹' {x : R3 | (x : L3).c0 = 0}) ∩
      ((fun g : K3 => g.1.1 1 0) ⁻¹' {x : R3 | (x : L3).c2 = 0}) := by
    ext g
    change inGMat g.1.1 ↔ _
    simp only [inGMat, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  rw [hset]
  exact (((((((isClosed_coord_zero_c1.preimage (hcont 0 0)).inter
    (isClosed_coord_zero_c2.preimage (hcont 0 0))).inter
    (isClosed_coord_zero_c1.preimage (hcont 1 1))).inter
    (isClosed_coord_zero_c2.preimage (hcont 1 1))).inter
    (isClosed_coord_zero_c0.preimage (hcont 0 1))).inter
    (isClosed_coord_zero_c1.preimage (hcont 0 1))).inter
    (isClosed_coord_zero_c0.preimage (hcont 1 0))).inter
    (isClosed_coord_zero_c2.preimage (hcont 1 0))

-- Non-solvability of G3 via Sanov ping-pong (FreeGroup (Fin 2) embeds into G3)
private def matA : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 3; 0, 1], by decide⟩
private def matB : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 3, 1], by decide⟩

private def groupWord : List (Fin 2 × Bool) → List (Fin 2 × ℤ)
  | [] => []
  | (i, b) :: rest =>
    let k : ℤ := if b then 1 else -1
    match groupWord rest with
    | [] => [(i, k)]
    | (j, m) :: t => if i = j then (i, k + m) :: t else (i, k) :: (j, m) :: t

private def evalBlock : List (Fin 2 × ℤ) → Matrix.SpecialLinearGroup (Fin 2) ℤ
  | [] => 1
  | (i, k) :: t => (if i = 0 then matA ^ k else matB ^ k) * evalBlock t

private def AltNonzero : List (Fin 2 × ℤ) → Prop
  | [] => True
  | (_, k) :: [] => k ≠ 0
  | (i, k) :: (j, m) :: t => k ≠ 0 ∧ i ≠ j ∧ AltNonzero ((j, m) :: t)

private lemma matA_zpow (k : ℤ) : (matA ^ k).1 = !![1, 3 * k; 0, 1] := by
  have hnat (n : ℕ) : (matA ^ n).1 = !![1, 3 * (n : ℤ); 0, 1] := by
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [matA, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, Matrix.SpecialLinearGroup.coe_inv, hnat (n + 1), Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> (simp [Int.negSucc_eq]; try ring)

private lemma matB_zpow (k : ℤ) : (matB ^ k).1 = !![1, 0; 3 * k, 1] := by
  have hnat (n : ℕ) : (matB ^ n).1 = !![1, 0; 3 * (n : ℤ), 1] := by
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [matB, Matrix.mul_apply, Fin.sum_univ_two]; try ring)
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, Matrix.SpecialLinearGroup.coe_inv, hnat (n + 1), Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> (simp [Int.negSucc_eq]; try ring)

private lemma evalBlock_groupWord (L : List (Fin 2 × Bool)) :
    evalBlock (groupWord L) = FreeGroup.lift ![matA, matB] (FreeGroup.mk L) := by
  induction L with
  | nil => simp [groupWord, evalBlock]
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    have hstep : FreeGroup.lift ![matA, matB] (FreeGroup.mk ((i, b) :: rest)) =
        (if i = 0 then matA ^ (if b then (1 : ℤ) else -1) else matB ^ (if b then (1 : ℤ) else -1)) *
          FreeGroup.lift ![matA, matB] (FreeGroup.mk rest) := by
      have hmk : FreeGroup.mk ((i, b) :: rest) =
          (if b then FreeGroup.of i else (FreeGroup.of i)⁻¹) * FreeGroup.mk rest := by
        cases b <;> rfl
      rw [hmk, map_mul]
      congr 1
      fin_cases i <;> cases b <;> simp
    rw [hstep, ← ih]
    simp only [groupWord]
    cases hg : groupWord rest with
    | nil =>
      rw [hg] at ih
      simp [evalBlock]
    | cons q t =>
      rcases q with ⟨j, m⟩
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, evalBlock, ← mul_assoc]
        congr 1
        fin_cases i <;> simp [zpow_add]
      · simp [hij, evalBlock]

private lemma groupWord_spec (L : List (Fin 2 × Bool)) (hred : FreeGroup.IsReduced L) :
    match L with
    | [] => groupWord L = []
    | (i, b) :: _ =>
      ∃ k t, groupWord L = (i, k) :: t ∧
        (b = true → 0 < k) ∧ (b = false → k < 0) ∧ AltNonzero ((i, k) :: t) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨i, b⟩
    cases rest with
    | nil =>
      refine ⟨if b then 1 else -1, [], rfl, ?_, ?_, ?_⟩
      · intro hb; simp [hb]
      · intro hb; simp [hb]
      · cases b <;> simp [AltNonzero]
    | cons q rest' =>
      rcases q with ⟨i', b'⟩
      have hrel : i = i' → b = b' := by
        simpa [FreeGroup.IsReduced] using List.IsChain.rel hred
      have hred' : FreeGroup.IsReduced ((i', b') :: rest') := List.IsChain.tail hred
      obtain ⟨m, t, hgw, hmpos, hmneg, halt⟩ := ih hred'
      by_cases hij : i = i'
      · subst hij
        have hbb : b = b' := hrel rfl
        subst hbb
        refine ⟨(if b then 1 else -1) + m, t, ?_, ?_, ?_, ?_⟩
        · rw [groupWord, hgw]; simp
        · intro hb; have := hmpos hb; simp [hb]; omega
        · intro hb; have := hmneg hb; simp [hb]; omega
        · have hkne : (if b then (1 : ℤ) else -1) + m ≠ 0 := by
            cases b
            · have := hmneg rfl; simp; omega
            · have := hmpos rfl; simp; omega
          cases t with
          | nil => exact hkne
          | cons r t' =>
            rcases r with ⟨j, n⟩
            exact ⟨hkne, halt.2.1, halt.2.2⟩
      · refine ⟨if b then 1 else -1, (i', m) :: t, ?_, ?_, ?_, ?_⟩
        · rw [groupWord, hgw]; simp [hij]
        · intro hb; simp [hb]
        · intro hb; simp [hb]
        · exact ⟨by cases b <;> decide, hij, halt⟩

private lemma ping_pong : ∀ (B : List (Fin 2 × ℤ)), AltNonzero B →
    match B with
    | [] => True
    | (i, _) :: _ =>
      let v := (evalBlock B).1.mulVec ![1, 1]
      (i = 0 → |v 1| < |v 0|) ∧ (i = 1 → |v 0| < |v 1|) := by
  intro B
  induction B with
  | nil => intro _; trivial
  | cons p t ih =>
    rcases p with ⟨i, k⟩
    intro halt
    cases t with
    | nil =>
      have hk : k ≠ 0 := halt
      dsimp only
      fin_cases i
      · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        simp [evalBlock, matA_zpow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [lt_abs]; omega
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        simp [evalBlock, matB_zpow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [lt_abs]; omega
    | cons q t' =>
      rcases q with ⟨j, m⟩
      rcases halt with ⟨hk, hij, halt'⟩
      have iht := ih halt'
      dsimp only at iht ⊢
      set w := (evalBlock ((j, m) :: t')).1.mulVec ![1, 1]
      have hvec : (evalBlock ((i, k) :: (j, m) :: t')).1.mulVec ![1, 1] =
          (if i = 0 then matA ^ k else matB ^ k).1.mulVec w := by
        change ((if i = 0 then matA ^ k else matB ^ k).1 *
          (evalBlock ((j, m) :: t')).1).mulVec ![1, 1] = _
        rw [Matrix.mulVec_mulVec]
      rw [hvec]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have hlt : |w 0| < |w 1| := iht.2 rfl
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        simp [matA_zpow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have h3 : 3 * |w 1| ≤ |3 * k * w 1| := by
          rw [abs_mul, abs_mul]
          have h1 : 1 ≤ |k| := Int.one_le_abs hk
          have h2 : |(3 : ℤ)| = 3 := by decide
          rw [h2]; nlinarith [abs_nonneg (w 1)]
        have htri : |3 * k * w 1| - |w 0| ≤ |w 0 + 3 * k * w 1| := by
          have := abs_sub_abs_le_abs_sub (3 * k * w 1) (-w 0)
          simp only [abs_neg, sub_neg_eq_add] at this
          rwa [add_comm (3 * k * w 1) (w 0)] at this
        linarith [abs_nonneg (w 0), abs_nonneg (w 1)]
      · have hlt : |w 1| < |w 0| := iht.1 rfl
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        simp [matB_zpow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have h3 : 3 * |w 0| ≤ |3 * k * w 0| := by
          rw [abs_mul, abs_mul]
          have h1 : 1 ≤ |k| := Int.one_le_abs hk
          have h2 : |(3 : ℤ)| = 3 := by decide
          rw [h2]; nlinarith [abs_nonneg (w 0)]
        have htri : |3 * k * w 0| - |w 1| ≤ |3 * k * w 0 + w 1| := by
          have := abs_sub_abs_le_abs_sub (3 * k * w 0) (-w 1)
          simp only [abs_neg, sub_neg_eq_add] at this
          exact this
        linarith [abs_nonneg (w 0), abs_nonneg (w 1)]
      · exact absurd rfl hij

private lemma freeGroup_lift_matAB_injective :
    Function.Injective (FreeGroup.lift ![matA, matB]) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have hmk : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
  have hred : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  cases hl : w.toWord with
  | nil =>
    rw [← hmk, hl]; rfl
  | cons p rest =>
    rcases p with ⟨i, b⟩
    have hspec := groupWord_spec ((i, b) :: rest) (hl ▸ hred)
    obtain ⟨k, t, hgw, _, _, halt⟩ := hspec
    have hpp := ping_pong ((i, k) :: t) halt
    have heval : evalBlock ((i, k) :: t) = 1 := by
      rw [← hgw, evalBlock_groupWord, ← hl, hmk, hw]
    dsimp only at hpp
    rw [heval] at hpp
    have hv : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ).1.mulVec ![1, 1]) = ![1, 1] := by
      simp
    rw [hv] at hpp
    fin_cases i
    · have := hpp.1 rfl; simp at this
    · have := hpp.2 rfl; simp at this

private lemma not_isSolvable_freeGroup_fin2 : ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  let a : Equiv.Perm (Fin 5) := ⟨![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4], by decide, by decide⟩
  let b : Equiv.Perm (Fin 5) := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩
  let f : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := FreeGroup.lift ![a, b]
  let g0 : FreeGroup (Fin 2) := FreeGroup.of 0
  let g1 : FreeGroup (Fin 2) := FreeGroup.of 1
  let wx : FreeGroup (Fin 2) := g0 * g1 * g0 * g1 ^ 4
  let wy : FreeGroup (Fin 2) := g1 ^ 2 * g0 * g1 * g0 * g1 ^ 4
  let wz : FreeGroup (Fin 2) := g1 * g0 * g1 ^ 2 * g0 * g1 * g0
  let x : Equiv.Perm (Fin 5) := ⟨![1, 2, 0, 3, 4], ![2, 0, 1, 3, 4], by decide, by decide⟩
  let y : Equiv.Perm (Fin 5) := ⟨![3, 4, 2, 0, 1], ![3, 4, 2, 0, 1], by decide, by decide⟩
  let z : Equiv.Perm (Fin 5) := ⟨![0, 3, 2, 1, 4], ![0, 3, 2, 1, 4], by decide, by decide⟩
  have hfx : f wx = x := by
    simp only [f, wx, g0, g1, map_mul, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ext i; fin_cases i <;> rfl
  have hfy : f wy = y := by
    simp only [f, wy, g0, g1, map_mul, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ext i; fin_cases i <;> rfl
  have hfz : f wz = z := by
    simp only [f, wz, g0, g1, map_mul, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ext i; fin_cases i <;> rfl
  open scoped commutatorElement in
  have key : x = z * ⁅x, y * x * y⁻¹⁆ * z⁻¹ := by
    ext i; fin_cases i <;> rfl
  intro hsolv
  have hrange : Group.IsSolvable f.range :=
    Group.isSolvable_of_surjective f.rangeRestrict_surjective
  let x' : f.range := ⟨x, wx, hfx⟩
  let y' : f.range := ⟨y, wy, hfy⟩
  let z' : f.range := ⟨z, wz, hfz⟩
  open scoped commutatorElement in
  have key' : x' = z' * ⁅x', y' * x' * y'⁻¹⁆ * z'⁻¹ := Subtype.ext key
  have hxne : x' ≠ 1 := fun h => by
    have := congrArg (fun p : f.range => p.1 0) h
    simp [x', x] at this
  refine not_isSolvable_of_mem_derivedSeries hxne (fun n => ?_) hrange
  induction n with
  | zero => exact Subgroup.mem_top x'
  | succ n ih =>
    rw [key', (derivedSeries_normal _ _).mem_comm_iff, inv_mul_cancel_left]
    exact Subgroup.commutator_mem_commutator ih ((derivedSeries_normal _ _).conj_mem _ ih _)

private lemma L3.pi_ne_zero : L3.pi.{u} ≠ 0 := by
  intro h
  have := congrArg L3.c1 h
  simp [L3.pi] at this

-- Embed FreeGroup (Fin 2) into G3 via A_G = !![1, pi^2; 0, 1] and B_G = !![1, 0; 3*pi, 1]
private noncomputable def gA_SL : Matrix.SpecialLinearGroup (Fin 2) R3.{u} :=
  ⟨!![1, piR.{u} ^ 2; 0, 1], by simp [Matrix.det_fin_two]⟩

private noncomputable def gB_SL : Matrix.SpecialLinearGroup (Fin 2) R3.{u} :=
  ⟨!![1, 0; (3 : R3.{u}) * piR.{u}, 1], by simp [Matrix.det_fin_two]⟩

private lemma gA_mem_K3 : gA_SL.{u} ∈ K3.{u} := by
  change Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk m3.{u}) gA_SL.{u} = 1
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hpi : Ideal.Quotient.mk m3.{u} piR.{u} = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 piR_mem_m3
  fin_cases i <;> fin_cases j <;> simp [gA_SL, hpi]

private lemma gB_mem_K3 : gB_SL.{u} ∈ K3.{u} := by
  change Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk m3.{u}) gB_SL.{u} = 1
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hpi : Ideal.Quotient.mk m3.{u} piR.{u} = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 piR_mem_m3
  fin_cases i <;> fin_cases j <;> simp [gB_SL, hpi]

private lemma gA_mem_G3 : (⟨gA_SL.{u}, gA_mem_K3⟩ : K3.{u}) ∈ G3.{u} := by
  change inGMat gA_SL.{u}.1
  simp [inGMat, gA_SL, piR, L3.pi, pow_two]

private lemma gB_mem_G3 : (⟨gB_SL.{u}, gB_mem_K3⟩ : K3.{u}) ∈ G3.{u} := by
  change inGMat gB_SL.{u}.1
  have h3 : ((3 : R3.{u}) : L3.{u}) = ⟨3, 0, 0, ⟨⟩⟩ := by
    change (3 : L3.{u}) = _
    rw [← map_ofNat (algebraMap (Padic 3) L3.{u}) 3, L3.algebraMap_eq]
  simp [inGMat, gB_SL, piR, L3.pi, h3]

private noncomputable def gA : G3.{u} := ⟨⟨gA_SL.{u}, gA_mem_K3⟩, gA_mem_G3⟩
private noncomputable def gB : G3.{u} := ⟨⟨gB_SL.{u}, gB_mem_K3⟩, gB_mem_G3⟩

private noncomputable def gammaConj (M : Matrix (Fin 2) (Fin 2) L3.{u}) :
    Matrix (Fin 2) (Fin 2) L3.{u} :=
  !![1, 0; 0, L3.pi.{u}] * M * !![1, 0; 0, (L3.pi.{u})⁻¹]

private lemma gammaConj_mul (M N : Matrix (Fin 2) (Fin 2) L3.{u}) :
    gammaConj (M * N) = gammaConj M * gammaConj N := by
  have hpi : L3.pi.{u} ≠ 0 := L3.pi_ne_zero
  have hid : (!![1, 0; 0, (L3.pi.{u})⁻¹] : Matrix (Fin 2) (Fin 2) L3.{u}) *
      !![1, 0; 0, L3.pi.{u}] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hpi]
  simp only [gammaConj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (!![1, 0; 0, (L3.pi.{u})⁻¹]) (!![1, 0; 0, L3.pi.{u}]), hid, Matrix.one_mul]

private lemma G3_not_isSolvable : ¬ Group.IsSolvable G3.{u} := by
  let ψ : FreeGroup (Fin 2) →* G3.{u} := FreeGroup.lift ![gA.{u}, gB.{u}]
  let φZ : FreeGroup (Fin 2) →* Matrix.SpecialLinearGroup (Fin 2) ℤ := FreeGroup.lift ![matA, matB]
  have hcast : ∀ w : FreeGroup (Fin 2),
      ((ψ w).1.1.1.map (fun r : R3.{u} => (r : L3.{u}))) =
        gammaConj ((φZ w).1.map (Int.cast : ℤ → L3.{u})) := by
    have hpi : L3.pi.{u} ≠ 0 := L3.pi_ne_zero
    have h3 : (3 : L3.{u}) * (L3.pi.{u})⁻¹ = L3.pi.{u} ^ 2 := by
      have : L3.pi.{u} ^ 3 = (3 : L3.{u}) :=
        L3.pi_pow_three.trans (map_ofNat (algebraMap (Padic 3) L3.{u}) 3)
      rw [← this, pow_succ, mul_assoc, mul_inv_cancel₀ hpi, mul_one]
    have hmul_map (A B : Matrix (Fin 2) (Fin 2) R3.{u}) :
        (A * B).map (fun r : R3.{u} => (r : L3.{u})) =
          A.map (fun r : R3.{u} => (r : L3.{u})) * B.map (fun r : R3.{u} => (r : L3.{u})) := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hmul_int (A B : Matrix (Fin 2) (Fin 2) ℤ) :
        (A * B).map (Int.cast : ℤ → L3.{u}) =
          A.map (Int.cast : ℤ → L3.{u}) * B.map (Int.cast : ℤ → L3.{u}) := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hinv_eq (A : Matrix.SpecialLinearGroup (Fin 2) R3.{u}) (B : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (h : A.1.map (fun r : R3.{u} => (r : L3.{u})) = gammaConj (B.1.map (Int.cast : ℤ → L3.{u}))) :
        (A⁻¹).1.map (fun r : R3.{u} => (r : L3.{u})) = gammaConj ((B⁻¹).1.map (Int.cast : ℤ → L3.{u})) := by
      have h1 : (A⁻¹).1.map (fun r : R3.{u} => (r : L3.{u})) * A.1.map (fun r : R3.{u} => (r : L3.{u})) = 1 := by
        rw [← hmul_map, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h2 : gammaConj (B.1.map (Int.cast : ℤ → L3.{u})) *
          gammaConj ((B⁻¹).1.map (Int.cast : ℤ → L3.{u})) = 1 := by
        rw [← gammaConj_mul, ← hmul_int, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [gammaConj, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hpi]
      calc (A⁻¹).1.map (fun r : R3.{u} => (r : L3.{u}))
          = (A⁻¹).1.map (fun r : R3.{u} => (r : L3.{u})) * 1 := (Matrix.mul_one _).symm
        _ = (A⁻¹).1.map (fun r : R3.{u} => (r : L3.{u})) *
            (gammaConj (B.1.map (Int.cast : ℤ → L3.{u})) *
              gammaConj ((B⁻¹).1.map (Int.cast : ℤ → L3.{u}))) := by rw [h2]
        _ = ((A⁻¹).1.map (fun r : R3.{u} => (r : L3.{u})) * A.1.map (fun r : R3.{u} => (r : L3.{u}))) *
            gammaConj ((B⁻¹).1.map (Int.cast : ℤ → L3.{u})) := by rw [← Matrix.mul_assoc, h]
        _ = gammaConj ((B⁻¹).1.map (Int.cast : ℤ → L3.{u})) := by rw [h1, Matrix.one_mul]
    intro w
    induction w using FreeGroup.induction_on with
    | C1 =>
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gammaConj, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hpi]
    | of i =>
      fin_cases i
      · ext r c; fin_cases r <;> fin_cases c <;>
          simp [ψ, φZ, gA, gA_SL, matA, gammaConj, Matrix.mul_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two, piR, h3.symm, mul_inv_cancel₀ hpi]
      · ext r c
        have h3c : ((3 : R3.{u}) : L3.{u}) = (3 : L3.{u}) := rfl
        fin_cases r <;> fin_cases c <;>
          simp [ψ, φZ, gB, gB_SL, matB, gammaConj, Matrix.mul_apply, Matrix.vecMul, dotProduct,
            Fin.sum_univ_two, piR, h3c, mul_inv_cancel₀ hpi, mul_comm (3 : L3.{u}) L3.pi.{u}]
    | inv_of i ih =>
      simpa [map_inv] using hinv_eq (ψ (FreeGroup.of i)).1.1 (φZ (FreeGroup.of i)) ih
    | mul x y ihx ihy =>
      simp only [map_mul, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
      rw [hmul_map, ihx, ihy, ← gammaConj_mul, ← hmul_int]
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro w hw
    apply freeGroup_lift_matAB_injective
    rw [map_one]
    have hpi : L3.pi.{u} ≠ 0 := L3.pi_ne_zero
    have h1 := hcast w
    rw [hw] at h1
    have hmat : ((φZ w).1.map (Int.cast : ℤ → L3.{u})) = 1 := by
      have hid1 : (!![1, 0; 0, (L3.pi.{u})⁻¹] : Matrix (Fin 2) (Fin 2) L3.{u}) *
          !![1, 0; 0, L3.pi.{u}] = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hpi]
      have h1' : (1 : Matrix (Fin 2) (Fin 2) L3.{u}) =
          !![1, 0; 0, L3.pi.{u}] * ((φZ w).1.map (Int.cast : ℤ → L3.{u})) *
            !![1, 0; 0, (L3.pi.{u})⁻¹] := by
        have : ((1 : G3.{u}).1.1.1.map (fun r : R3.{u} => (r : L3.{u}))) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rw [← this]; exact h1
      calc ((φZ w).1.map (Int.cast : ℤ → L3.{u}))
          = !![1, 0; 0, (L3.pi.{u})⁻¹] * (!![1, 0; 0, L3.pi.{u}] * ((φZ w).1.map (Int.cast : ℤ → L3.{u})) *
              !![1, 0; 0, (L3.pi.{u})⁻¹]) * !![1, 0; 0, L3.pi.{u}] := by
            simp only [Matrix.mul_assoc]
            rw [hid1, Matrix.mul_one, ← Matrix.mul_assoc, hid1, Matrix.one_mul]
        _ = !![1, 0; 0, (L3.pi.{u})⁻¹] * 1 * !![1, 0; 0, L3.pi.{u}] := by rw [← h1']
        _ = 1 := by rw [Matrix.mul_one, hid1]
    ext i j
    have hij := congrFun (congrFun hmat i) j
    have hchar : CharZero L3.{u} :=
      ⟨fun m n hmn => Nat.cast_injective (R := Padic 3)
        (RingHom.injective (algebraMap (Padic 3) L3.{u}) (by simpa [map_natCast] using hmn))⟩
    fin_cases i <;> fin_cases j <;>
      exact Int.cast_injective (α := L3.{u}) (by simpa [φZ] using hij)
  intro hsolv
  exact not_isSolvable_freeGroup_fin2 (Group.isSolvable_of_isSolvable_injective hinj)

-- Open subgroup of G3 contains all g in G3 congruent to 1 mod m3^N
private lemma exists_congruence_subset_of_isOpen_G3
    (U : Subgroup G3.{u})
    (hU : let _ : TopologicalSpace R3.{u} := m3.{u}.adicTopology; IsOpen (U : Set G3.{u})) :
    ∃ N : ℕ, ∀ g : G3.{u}, (∀ i j, g.1.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j ∈ m3.{u} ^ N) →
      g ∈ U := by
  let _ : TopologicalSpace R3.{u} := m3.{u}.adicTopology
  have hnhds : (U : Set G3.{u}) ∈ nhds (1 : G3.{u}) := hU.mem_nhds U.one_mem
  have h1 : Topology.IsInducing (Subtype.val : G3.{u} → K3.{u}) := Topology.IsInducing.subtypeVal
  have h2 : Topology.IsInducing (Subtype.val : K3.{u} → Matrix.SpecialLinearGroup (Fin 2) R3.{u}) :=
    Topology.IsInducing.subtypeVal
  have h3 : Topology.IsInducing
      (Subtype.val : Matrix.SpecialLinearGroup (Fin 2) R3.{u} → Matrix (Fin 2) (Fin 2) R3.{u}) :=
    Topology.IsInducing.subtypeVal
  have hcomp : Topology.IsInducing (fun g : G3.{u} => g.1.1.1) := (h3.comp h2).comp h1
  rw [hcomp.nhds_eq_comap, Filter.mem_comap] at hnhds
  obtain ⟨V, hV, hVU⟩ := hnhds
  let V' : Set (Fin 2 → Fin 2 → R3.{u}) := V
  have hV' : V' ∈ nhds (fun i j : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j) := hV
  rw [nhds_pi, Filter.mem_pi] at hV'
  obtain ⟨I, _, t, ht, htV⟩ := hV'
  have hrow (i : Fin 2) : ∃ N : ℕ,
      ∀ row : Fin 2 → R3.{u},
        (∀ j, row j - (1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j ∈ m3.{u} ^ N) → row ∈ t i := by
    have hti : t i ∈ nhds (fun j : Fin 2 => (1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j) := ht i
    rw [nhds_pi, Filter.mem_pi] at hti
    obtain ⟨J, _, s, hs, hsV⟩ := hti
    have hcol (j : Fin 2) : ∃ N : ℕ, ∀ r : R3.{u},
        r - (1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j ∈ m3.{u} ^ N → r ∈ s j := by
      have hsj : s j ∈ nhds ((1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j) := hs j
      rw [(m3.{u}.hasBasis_nhds_adic _).mem_iff] at hsj
      obtain ⟨N, -, hN⟩ := hsj
      refine ⟨N, fun r hr => hN ⟨r - (1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j, hr, by ring⟩⟩
    obtain ⟨N0, hN0⟩ := hcol 0
    obtain ⟨N1, hN1⟩ := hcol 1
    refine ⟨max N0 N1, fun row hrow => hsV (fun j _ => ?_)⟩
    fin_cases j
    · exact hN0 _ (Ideal.pow_le_pow_right (le_max_left N0 N1) (hrow 0))
    · exact hN1 _ (Ideal.pow_le_pow_right (le_max_right N0 N1) (hrow 1))
  obtain ⟨M0, hM0⟩ := hrow 0
  obtain ⟨M1, hM1⟩ := hrow 1
  refine ⟨max M0 M1, fun g hg => hVU (htV (fun i _ => ?_))⟩
  fin_cases i
  · exact hM0 _ (fun j => Ideal.pow_le_pow_right (le_max_left M0 M1) (hg 0 j))
  · exact hM1 _ (fun j => Ideal.pow_le_pow_right (le_max_right M0 M1) (hg 1 j))

-- Valuation mod 3 forces off-diagonal entries of h in H into m3
private noncomputable def g1_SL (N : ℕ) : Matrix.SpecialLinearGroup (Fin 2) R3.{u} :=
  ⟨!![1, (3 : R3.{u}) ^ N * piR.{u} ^ 2; 0, 1], by simp [Matrix.det_fin_two]⟩

private noncomputable def g2_SL (N : ℕ) : Matrix.SpecialLinearGroup (Fin 2) R3.{u} :=
  ⟨!![1, 0; (3 : R3.{u}) ^ N * piR.{u}, 1], by simp [Matrix.det_fin_two]⟩

private lemma g1_mem_K3 (N : ℕ) : g1_SL.{u} N ∈ K3.{u} := by
  change Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk m3.{u}) (g1_SL.{u} N) = 1
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hpi : Ideal.Quotient.mk m3.{u} piR.{u} = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 piR_mem_m3
  fin_cases i <;> fin_cases j <;> simp [g1_SL, hpi]

private lemma g2_mem_K3 (N : ℕ) : g2_SL.{u} N ∈ K3.{u} := by
  change Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk m3.{u}) (g2_SL.{u} N) = 1
  ext i j
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply]
  have hpi : Ideal.Quotient.mk m3.{u} piR.{u} = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 piR_mem_m3
  fin_cases i <;> fin_cases j <;> simp [g2_SL, hpi]

private lemma g1_mem_G3 (N : ℕ) : (⟨g1_SL.{u} N, g1_mem_K3 N⟩ : K3.{u}) ∈ G3.{u} := by
  change inGMat (g1_SL.{u} N).1
  have h3N : (((3 : R3.{u}) ^ N : R3.{u}) : L3.{u}) = ⟨(3 : Padic 3) ^ N, 0, 0, ⟨⟩⟩ := by
    have : (((3 : R3.{u}) ^ N : R3.{u}) : L3.{u}) = algebraMap (Padic 3) L3.{u} ((3 : Padic 3) ^ N) := by
      rw [Subring.coe_pow, map_pow, map_ofNat]; rfl
    rw [this, L3.algebraMap_eq]
  simp [inGMat, g1_SL, h3N, piR, L3.pi, pow_two]

private lemma g2_mem_G3 (N : ℕ) : (⟨g2_SL.{u} N, g2_mem_K3 N⟩ : K3.{u}) ∈ G3.{u} := by
  change inGMat (g2_SL.{u} N).1
  have h3N : (((3 : R3.{u}) ^ N : R3.{u}) : L3.{u}) = ⟨(3 : Padic 3) ^ N, 0, 0, ⟨⟩⟩ := by
    have : (((3 : R3.{u}) ^ N : R3.{u}) : L3.{u}) = algebraMap (Padic 3) L3.{u} ((3 : Padic 3) ^ N) := by
      rw [Subring.coe_pow, map_pow, map_ofNat]; rfl
    rw [this, L3.algebraMap_eq]
  simp [inGMat, g2_SL, h3N, piR, L3.pi]

private lemma gl2_inv_eq_det_inv_smul_adjugate (h : Matrix.GeneralLinearGroup (Fin 2) R3.{u}) :
    (h⁻¹).1 = ((h.det⁻¹ : R3.{u}ˣ) : R3.{u}) • Matrix.adjugate h.1 := by
  have hmul : (((h.det⁻¹ : R3.{u}ˣ) : R3.{u}) • Matrix.adjugate h.1) * h.1 = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    change (((h.det⁻¹ : R3.{u}ˣ) : R3.{u}) * ((h.det : R3.{u}ˣ) : R3.{u})) •
      (1 : Matrix (Fin 2) (Fin 2) R3.{u}) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  calc (h⁻¹).1 = (h⁻¹).1 * 1 := (Matrix.mul_one _).symm
    _ = (h⁻¹).1 * (h.1 * (((h.det⁻¹ : R3.{u}ˣ) : R3.{u}) • Matrix.adjugate h.1)) := by
        have hmul' : h.1 * (((h.det⁻¹ : R3.{u}ˣ) : R3.{u}) • Matrix.adjugate h.1) = 1 := by
          rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
          change (((h.det⁻¹ : R3.{u}ˣ) : R3.{u}) * ((h.det : R3.{u}ˣ) : R3.{u})) •
            (1 : Matrix (Fin 2) (Fin 2) R3.{u}) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        rw [hmul']
    _ = ((h⁻¹).1 * h.1) * (((h.det⁻¹ : R3.{u}ˣ) : R3.{u}) • Matrix.adjugate h.1) :=
        (Matrix.mul_assoc ..).symm
    _ = ((h.det⁻¹ : R3.{u}ˣ) : R3.{u}) • Matrix.adjugate h.1 := by
        have : (h⁻¹).1 * h.1 = 1 := congrArg Units.val (inv_mul_cancel h)
        rw [this, Matrix.one_mul]

private lemma padic3_valuation_neg (a : Padic 3) : (-a).valuation = a.valuation := by
  by_cases ha : a = 0
  · simp [ha]
  · have h := norm_neg a
    rw [padic3_norm_eq_zpow (neg_ne_zero.2 ha), padic3_norm_eq_zpow ha] at h
    have := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective h
    omega

private lemma off_diag_mem_m3 (h : Matrix.GeneralLinearGroup (Fin 2) R3.{u}) (N : ℕ)
    (h1 : inGMat ((h⁻¹).1 * (g1_SL.{u} N).1 * h.1))
    (h2 : inGMat ((h⁻¹).1 * (g2_SL.{u} N).1 * h.1)) :
    h.1 0 1 ∈ m3.{u} ∧ h.1 1 0 ∈ m3.{u} := by
  have hinv := gl2_inv_eq_det_inv_smul_adjugate h
  set Δ : R3.{u} := h.det.1
  set Δi : R3.{u} := (h.det⁻¹).1
  have hΔu : ‖(Δ : L3.{u}).norm3‖ = 1 := (R3.isUnit_iff Δ).1 h.det.isUnit
  have hΔiu : ‖(Δi : L3.{u}).norm3‖ = 1 := (R3.isUnit_iff Δi).1 h.det⁻¹.isUnit
  have hΔval : (Δi : L3.{u}).norm3.valuation = 0 := by
    have hne : (Δi : L3.{u}).norm3 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hΔiu; norm_num at hΔiu
    rw [padic3_norm_eq_zpow hne] at hΔiu
    have := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective
      (hΔiu.trans (zpow_zero 3).symm)
    omega
  have h3val : ((3 : L3.{u})).norm3.valuation = 3 := by
    have h : (3 : L3.{u}).norm3 = (3 : Padic 3) ^ 3 := by
      have : (3 : L3.{u}) = algebraMap (Padic 3) L3.{u} 3 :=
        (map_ofNat (algebraMap (Padic 3) L3.{u}) 3).symm
      rw [this, L3.norm3_algebraMap]
    rw [h, Padic.valuation_pow]
    have hp : (3 : Padic 3).valuation = 1 := Padic.valuation_p (p := 3)
    omega
  have hpival : L3.pi.{u}.norm3.valuation = 1 := by
    have h : L3.pi.{u}.norm3 = (3 : Padic 3) := by simp [L3.pi, L3.norm3]
    rw [h]; exact Padic.valuation_p (p := 3)
  have h3ne : (3 : L3.{u}).norm3 ≠ 0 := by
    intro h0; rw [h0] at h3val; simp at h3val
  have hpine : L3.pi.{u}.norm3 ≠ 0 := by
    intro h0; rw [h0] at hpival; simp at hpival
  have hΔine : (Δi : L3.{u}).norm3 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hΔiu; norm_num at hΔiu
  have h10 : ((h⁻¹).1 * (g1_SL.{u} N).1 * h.1) 1 0 =
      -(Δi * ((3 : R3.{u}) ^ N * piR.{u} ^ 2) * h.1 1 0 * h.1 1 0) := by
    rw [hinv, Matrix.adjugate_fin_two]
    simp only [g1_SL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  have h01 : ((h⁻¹).1 * (g2_SL.{u} N).1 * h.1) 0 1 =
      -(Δi * ((3 : R3.{u}) ^ N * piR.{u}) * h.1 0 1 * h.1 0 1) := by
    rw [hinv, Matrix.adjugate_fin_two]
    simp only [g2_SL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  constructor
  · -- Prove h.1 0 1 ∈ m3 using h2
    set b : R3.{u} := h.1 0 1
    by_cases hb : (b : L3.{u}) = 0
    · rw [R3.mem_m3_iff, hb]; simp [L3.norm3]
    · have hbn : (b : L3.{u}).norm3 ≠ 0 := L3.norm3_ne_zero hb
      have hentry := h2.2.2.2.2.1
      have hentry1 := h2.2.2.2.2.2.1
      rw [h01] at hentry hentry1
      set x : L3.{u} := (((-(Δi * ((3 : R3.{u}) ^ N * piR.{u}) * b * b) : R3.{u}) : L3.{u}))
      have hx : x = ⟨0, 0, x.c2, ⟨⟩⟩ := L3.ext hentry hentry1 rfl
      have h3c : ((3 : R3.{u}) : L3.{u}) = (3 : L3.{u}) := rfl
      have hxval : x = -((Δi : L3.{u}) * ((3 : L3.{u}) ^ N * L3.pi.{u}) * (b : L3.{u}) * (b : L3.{u})) := by
        simp [x, piR, h3c]
      have hne_x : x ≠ 0 := by
        rw [hxval]
        have hpi0 : L3.pi.{u} ≠ 0 := L3.pi_ne_zero
        have h30 : (3 : L3.{u}) ≠ 0 := fun h0 => h3ne (by rw [h0]; simp [L3.norm3])
        have hΔ0 : (Δi : L3.{u}) ≠ 0 := fun h0 => hΔine (by rw [h0]; simp [L3.norm3])
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero hΔ0
          (mul_ne_zero (pow_ne_zero N h30) hpi0)) hb) hb)
      have hxc2 : x.c2 ≠ 0 := by
        intro h0; apply hne_x; rw [hx, h0]; exact L3.ext (by simp) (by simp) (by simp)
      have hval_rhs : x.norm3.valuation = 2 + 3 * x.c2.valuation := by
        have hnx : x.norm3 = 9 * x.c2 ^ 3 := by
          rw [hx]; simp [L3.norm3]
        rw [hnx, Padic.valuation_mul (by norm_num : (9 : Padic 3) ≠ 0) (pow_ne_zero 3 hxc2),
          Padic.valuation_pow]
        have h9 : (9 : Padic 3).valuation = 2 := by
          rw [show (9 : Padic 3) = 3 * 3 by norm_num,
            Padic.valuation_mul (by norm_num) (by norm_num)]
          have hp : (3 : Padic 3).valuation = 1 := Padic.valuation_p (p := 3)
          omega
        omega
      have hval_lhs : x.norm3.valuation = 3 * N + 1 + 2 * (b : L3.{u}).norm3.valuation := by
        rw [hxval, L3.norm3_neg, padic3_valuation_neg, L3.norm3_mul, L3.norm3_mul, L3.norm3_mul,
          L3.norm3_mul, L3.norm3_pow]
        rw [Padic.valuation_mul (mul_ne_zero (mul_ne_zero hΔine (mul_ne_zero (pow_ne_zero N h3ne) hpine)) hbn) hbn,
          Padic.valuation_mul (mul_ne_zero hΔine (mul_ne_zero (pow_ne_zero N h3ne) hpine)) hbn,
          Padic.valuation_mul hΔine (mul_ne_zero (pow_ne_zero N h3ne) hpine),
          Padic.valuation_mul (pow_ne_zero N h3ne) hpine,
          Padic.valuation_pow, hΔval, h3val, hpival]
        omega
      have hb_ge0 : 0 ≤ (b : L3.{u}).norm3.valuation := by
        have hble : ‖(b : L3.{u}).norm3‖ ≤ 1 := (L3.mem_R3_iff _).1 b.2
        rw [padic3_norm_eq_zpow hbn] at hble
        have := (zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hble
        omega
      have hb_pos : 1 ≤ (b : L3.{u}).norm3.valuation := by omega
      rw [R3.mem_m3_iff, padic3_norm_eq_zpow hbn]
      exact (zpow_lt_one_iff_right₀ (by norm_num : (1 : ℝ) < 3)).2 (by omega)
  · -- Prove h.1 1 0 ∈ m3 using h1
    set c : R3.{u} := h.1 1 0
    by_cases hc : (c : L3.{u}) = 0
    · rw [R3.mem_m3_iff, hc]; simp [L3.norm3]
    · have hcn : (c : L3.{u}).norm3 ≠ 0 := L3.norm3_ne_zero hc
      have hentry0 := h1.2.2.2.2.2.2.1
      have hentry2 := h1.2.2.2.2.2.2.2
      rw [h10] at hentry0 hentry2
      set x : L3.{u} := (((-(Δi * ((3 : R3.{u}) ^ N * piR.{u} ^ 2) * c * c) : R3.{u}) : L3.{u}))
      have hx : x = ⟨0, x.c1, 0, ⟨⟩⟩ := L3.ext hentry0 rfl hentry2
      have h3c : ((3 : R3.{u}) : L3.{u}) = (3 : L3.{u}) := rfl
      have hxval : x = -((Δi : L3.{u}) * ((3 : L3.{u}) ^ N * L3.pi.{u} ^ 2) * (c : L3.{u}) * (c : L3.{u})) := by
        simp [x, piR, h3c]
      have hne_x : x ≠ 0 := by
        rw [hxval]
        have hpi0 : L3.pi.{u} ≠ 0 := L3.pi_ne_zero
        have h30 : (3 : L3.{u}) ≠ 0 := fun h0 => h3ne (by rw [h0]; simp [L3.norm3])
        have hΔ0 : (Δi : L3.{u}) ≠ 0 := fun h0 => hΔine (by rw [h0]; simp [L3.norm3])
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero hΔ0
          (mul_ne_zero (pow_ne_zero N h30) (pow_ne_zero 2 hpi0))) hc) hc)
      have hxc1 : x.c1 ≠ 0 := by
        intro h0; apply hne_x; rw [hx, h0]; exact L3.ext (by simp) (by simp) (by simp)
      have hval_rhs : x.norm3.valuation = 1 + 3 * x.c1.valuation := by
        have hnx : x.norm3 = 3 * x.c1 ^ 3 := by
          rw [hx]; simp [L3.norm3]
        rw [hnx, Padic.valuation_mul (by norm_num : (3 : Padic 3) ≠ 0) (pow_ne_zero 3 hxc1),
          Padic.valuation_pow]
        have hp : (3 : Padic 3).valuation = 1 := Padic.valuation_p (p := 3)
        omega
      have hval_lhs : x.norm3.valuation = 3 * N + 2 + 2 * (c : L3.{u}).norm3.valuation := by
        rw [hxval, L3.norm3_neg, padic3_valuation_neg, L3.norm3_mul, L3.norm3_mul, L3.norm3_mul,
          L3.norm3_mul, L3.norm3_pow, L3.norm3_pow]
        rw [Padic.valuation_mul (mul_ne_zero (mul_ne_zero hΔine
              (mul_ne_zero (pow_ne_zero N h3ne) (pow_ne_zero 2 hpine))) hcn) hcn,
          Padic.valuation_mul (mul_ne_zero hΔine
              (mul_ne_zero (pow_ne_zero N h3ne) (pow_ne_zero 2 hpine))) hcn,
          Padic.valuation_mul hΔine (mul_ne_zero (pow_ne_zero N h3ne) (pow_ne_zero 2 hpine)),
          Padic.valuation_mul (pow_ne_zero N h3ne) (pow_ne_zero 2 hpine),
          Padic.valuation_pow, Padic.valuation_pow, hΔval, h3val, hpival]
        omega
      have hc_ge0 : 0 ≤ (c : L3.{u}).norm3.valuation := by
        have hcle : ‖(c : L3.{u}).norm3‖ ≤ 1 := (L3.mem_R3_iff _).1 c.2
        rw [padic3_norm_eq_zpow hcn] at hcle
        have := (zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hcle
        omega
      have hc_pos : 1 ≤ (c : L3.{u}).norm3.valuation := by omega
      rw [R3.mem_m3_iff, padic3_norm_eq_zpow hcn]
      exact (zpow_lt_one_iff_right₀ (by norm_num : (1 : ℝ) < 3)).2 (by omega)

-- No nontrivial element of GL_2^1(R3) has finite order coprime to 3
private lemma mat_pow_norm_le (Y : Matrix (Fin 2) (Fin 2) R3.{u}) {M : ℝ} (hM : 0 ≤ M)
    (hY : ∀ i j, ‖((Y i j : R3.{u}) : L3.{u}).norm3‖ ≤ M) :
    ∀ r : ℕ, 1 ≤ r → ∀ i j, ‖(((Y ^ r) i j : R3.{u}) : L3.{u}).norm3‖ ≤ M ^ r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      intro i j; simpa using hY i j
    | succ r =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      change ‖((((Y ^ (r + 1)) i 0 : R3.{u}) : L3.{u}) * ((Y 0 j : R3.{u}) : L3.{u}) +
        (((Y ^ (r + 1)) i 1 : R3.{u}) : L3.{u}) * ((Y 1 j : R3.{u}) : L3.{u})).norm3‖ ≤ M ^ (r + 2)
      refine (L3.norm_norm3_add_le _ _).trans (max_le ?_ ?_)
      · rw [L3.norm3_mul, norm_mul, pow_succ]
        exact mul_le_mul (ih (by omega) i 0) (hY 0 j) (norm_nonneg _) (pow_nonneg hM _)
      · rw [L3.norm3_mul, norm_mul, pow_succ]
        exact mul_le_mul (ih (by omega) i 1) (hY 1 j) (norm_nonneg _) (pow_nonneg hM _)

private lemma eq_one_of_cong_one_and_pow_eq_one
    (X : Matrix.GeneralLinearGroup (Fin 2) R3.{u}) {n : ℕ}
    (hn : 1 ≤ n) (hcop : Nat.Coprime n 3) (hpow : X ^ n = 1)
    (hcong : ∀ i j, X.1 i j - (1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j ∈ m3.{u}) :
    X = 1 := by
  set Y : Matrix (Fin 2) (Fin 2) R3.{u} := X.1 - 1
  set M : ℝ := max (max ‖((Y 0 0 : R3.{u}) : L3.{u}).norm3‖ ‖((Y 0 1 : R3.{u}) : L3.{u}).norm3‖)
    (max ‖((Y 1 0 : R3.{u}) : L3.{u}).norm3‖ ‖((Y 1 1 : R3.{u}) : L3.{u}).norm3‖)
  have hYle : ∀ i j, ‖((Y i j : R3.{u}) : L3.{u}).norm3‖ ≤ M := by
    intro i j; fin_cases i <;> fin_cases j
    · exact le_trans (le_max_left ..) (le_max_left ..)
    · exact le_trans (le_max_right ..) (le_max_left ..)
    · exact le_trans (le_max_left ..) (le_max_right ..)
    · exact le_trans (le_max_right ..) (le_max_right ..)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hYle 0 0)
  rcases eq_or_lt_of_le hM0 with hMz | hMp
  · apply Units.ext
    ext i j
    have hij : ‖((Y i j : R3.{u}) : L3.{u}).norm3‖ = 0 :=
      le_antisymm (hMz ▸ hYle i j) (norm_nonneg _)
    have hY0 : ((Y i j : R3.{u}) : L3.{u}) = 0 := by
      by_contra hne
      exact (norm_pos_iff.2 (L3.norm3_ne_zero hne)).ne' hij
    have hY0' : Y i j = 0 := Subtype.ext hY0
    change X.1 i j - (1 : Matrix (Fin 2) (Fin 2) R3.{u}) i j = 0 at hY0'
    exact congrArg Subtype.val (sub_eq_zero.1 hY0')
  · exfalso
    have hMlt1 : M < 1 := by
      have hlt (i j : Fin 2) : ‖((Y i j : R3.{u}) : L3.{u}).norm3‖ < 1 := (R3.mem_m3_iff _).1 (hcong i j)
      exact max_lt (max_lt (hlt 0 0) (hlt 0 1)) (max_lt (hlt 1 0) (hlt 1 1))
    have hex : ∃ i j : Fin 2, ‖((Y i j : R3.{u}) : L3.{u}).norm3‖ = M := by
      rcases max_choice (max ‖((Y 0 0 : R3.{u}) : L3.{u}).norm3‖ ‖((Y 0 1 : R3.{u}) : L3.{u}).norm3‖)
        (max ‖((Y 1 0 : R3.{u}) : L3.{u}).norm3‖ ‖((Y 1 1 : R3.{u}) : L3.{u}).norm3‖) with h1 | h1
      · rcases max_choice ‖((Y 0 0 : R3.{u}) : L3.{u}).norm3‖ ‖((Y 0 1 : R3.{u}) : L3.{u}).norm3‖ with h2 | h2
        · exact ⟨0, 0, h2.symm.trans h1.symm⟩
        · exact ⟨0, 1, h2.symm.trans h1.symm⟩
      · rcases max_choice ‖((Y 1 0 : R3.{u}) : L3.{u}).norm3‖ ‖((Y 1 1 : R3.{u}) : L3.{u}).norm3‖ with h2 | h2
        · exact ⟨1, 0, h2.symm.trans h1.symm⟩
        · exact ⟨1, 1, h2.symm.trans h1.symm⟩
    obtain ⟨i0, j0, hij0⟩ := hex
    have hX1 : X.1 = Y + 1 := (sub_add_cancel X.1 1).symm
    have hpowM : (Y + 1) ^ n = 1 := by
      have : (X ^ n).1 = 1 := congrArg Units.val hpow
      simpa [hX1] using this
    have hbin : (Y + 1) ^ n = ∑ r ∈ Finset.range (n + 1), Y ^ r * (n.choose r : Matrix (Fin 2) (Fin 2) R3.{u}) := by
      have := (Commute.one_right Y).add_pow n
      simpa using this
    have hsplit : ∑ r ∈ Finset.range (n + 1), Y ^ r * (n.choose r : Matrix (Fin 2) (Fin 2) R3.{u}) =
        1 + (n : R3.{u}) • Y + ∑ r ∈ Finset.Ico 2 (n + 1), Y ^ r * (n.choose r : Matrix (Fin 2) (Fin 2) R3.{u}) := by
      have h0 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h1 : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), h1, Finset.sum_insert (by simp)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
        Nat.choose_one_right, add_assoc]
      congr 1; congr 1
      ext i j; simp [Matrix.mul_apply, Matrix.natCast_apply]
      fin_cases j <;> simp <;> ring
    have heq : (n : R3.{u}) * Y i0 j0 =
        -∑ r ∈ Finset.Ico 2 (n + 1), (n.choose r : R3.{u}) * (Y ^ r) i0 j0 := by
      have h0 : (n : R3.{u}) • Y + ∑ r ∈ Finset.Ico 2 (n + 1),
          Y ^ r * (n.choose r : Matrix (Fin 2) (Fin 2) R3.{u}) = 0 := by
        have htot : 1 + (n : R3.{u}) • Y + ∑ r ∈ Finset.Ico 2 (n + 1),
            Y ^ r * (n.choose r : Matrix (Fin 2) (Fin 2) R3.{u}) = 1 := by
          rw [← hsplit, ← hbin, hpowM]
        have : 1 + ((n : R3.{u}) • Y + ∑ r ∈ Finset.Ico 2 (n + 1),
            Y ^ r * (n.choose r : Matrix (Fin 2) (Fin 2) R3.{u})) = 1 + 0 := by
          rw [← add_assoc, htot, add_zero]
        exact add_left_cancel this
      have hent := congrFun (congrFun h0 i0) j0
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
        Matrix.zero_apply] at hent
      have hterm : ∀ r ∈ Finset.Ico 2 (n + 1),
          (Y ^ r * (n.choose r : Matrix (Fin 2) (Fin 2) R3.{u})) i0 j0 =
            (n.choose r : R3.{u}) * (Y ^ r) i0 j0 := by
        intro r _
        simp [Matrix.mul_apply, Matrix.natCast_apply]
        fin_cases j0 <;> simp <;> ring
      rw [Finset.sum_congr rfl hterm] at hent
      exact eq_neg_of_add_eq_zero_left hent
    have hlhs : ‖(((n : R3.{u}) * Y i0 j0 : R3.{u}) : L3.{u}).norm3‖ = M := by
      have hn_norm : ‖((n : L3.{u})).norm3‖ = 1 := by
        have hn_eq : (n : L3.{u}) = algebraMap (Padic 3) L3.{u} (n : Padic 3) := by
          simp [map_natCast]
        rw [hn_eq, L3.norm3_algebraMap, norm_pow]
        have hne : (n : Padic 3) ≠ 0 := by
          exact Nat.cast_ne_zero.2 (by omega)
        have hv : (n : Padic 3).valuation = 0 := by
          rw [Padic.valuation_natCast]
          have hndiv : ¬ 3 ∣ n := fun hdiv => by
            have := Nat.dvd_gcd hdiv (dvd_refl 3)
            rw [hcop.gcd_eq_one] at this
            omega
          simp [padicValNat.eq_zero_of_not_dvd hndiv]
        rw [padic3_norm_eq_zpow hne, hv]; simp
      change ‖((n : L3.{u}) * (Y i0 j0 : L3.{u})).norm3‖ = M
      rw [L3.norm3_mul, norm_mul, hn_norm, one_mul, hij0]
    have hrhs : ‖(((n : R3.{u}) * Y i0 j0 : R3.{u}) : L3.{u}).norm3‖ ≤ M ^ 2 := by
      rw [heq]
      have hcoe : (((-∑ r ∈ Finset.Ico 2 (n + 1), (n.choose r : R3.{u}) * (Y ^ r) i0 j0 : R3.{u}) : L3.{u})) =
          -(∑ r ∈ Finset.Ico 2 (n + 1), (((n.choose r : R3.{u}) * (Y ^ r) i0 j0 : R3.{u}) : L3.{u})) := by
        rw [Subring.coe_neg, AddSubmonoidClass.coe_finsetSum]
      rw [hcoe, L3.norm3_neg, norm_neg]
      refine L3.norm_norm3_sum_le _ _ (sq_nonneg M) fun r hr => ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.1 hr).1
      change ‖(((n.choose r : R3.{u}) : L3.{u}) * (((Y ^ r) i0 j0 : R3.{u}) : L3.{u})).norm3‖ ≤ M ^ 2
      rw [L3.norm3_mul, norm_mul]
      have hc : ‖(((n.choose r : R3.{u}) : L3.{u})).norm3‖ ≤ 1 := (L3.mem_R3_iff _).1 (n.choose r : R3.{u}).2
      have hyr : ‖(((Y ^ r) i0 j0 : R3.{u}) : L3.{u}).norm3‖ ≤ M ^ r :=
        mat_pow_norm_le Y hM0 hYle r (by omega) i0 j0
      have hMr : M ^ r ≤ M ^ 2 := pow_le_pow_of_le_one hM0 hMlt1.le hr2
      calc ‖(((n.choose r : R3.{u}) : L3.{u})).norm3‖ * ‖(((Y ^ r) i0 j0 : R3.{u}) : L3.{u}).norm3‖
          ≤ 1 * M ^ r := mul_le_mul hc hyr (norm_nonneg _) zero_le_one
        _ = M ^ r := one_mul _
        _ ≤ M ^ 2 := hMr
    nlinarith

end MO467322

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467322.main) := by
  open MO467322 OMA.S_mo_467322 in
  intro H
  obtain ⟨Hsub, hfin, hcop, hnoncomm, hopen⟩ :=
    H 3 ⟨1, rfl⟩ L3 G3 G3_isClosed G3_not_isSolvable
  let embed : K3 →* Matrix.GeneralLinearGroup (Fin 2) R3 :=
    Matrix.SpecialLinearGroup.toGL.comp K3.subtype
  set U : Subgroup G3 := (conjugateIntersection (G3.map embed) Hsub).comap (embed.comp G3.subtype)
  obtain ⟨N, hN⟩ := exists_congruence_subset_of_isOpen_G3 U hopen
  let g1 : G3 := ⟨⟨g1_SL N, g1_mem_K3 N⟩, g1_mem_G3 N⟩
  let g2 : G3 := ⟨⟨g2_SL N, g2_mem_K3 N⟩, g2_mem_G3 N⟩
  have hg1U : g1 ∈ U := by
    apply hN
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g1, g1_SL, three_pow_mul_piR_sq_mem_m3_pow]
  have hg2U : g2 ∈ U := by
    apply hN
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [g2, g2_SL, three_pow_mul_piR_mem_m3_pow]
  have hoff : ∀ h : Hsub, h.1.1 0 1 ∈ m3 ∧ h.1.1 1 0 ∈ m3 := by
    intro h
    have hconj (g : G3) (hg : g ∈ U) : inGMat ((h.1⁻¹).1 * g.1.1.1 * h.1.1) := by
      have hmem : embed g.1 ∈ (G3.map embed).map (MulAut.conj h.1).toMonoidHom :=
        (Subgroup.mem_iInf.1 hg) h
      obtain ⟨x, hx, hxe⟩ := hmem
      obtain ⟨g', hg', rfl⟩ := hx
      have heq : h.1⁻¹ * embed g.1 * h.1 = embed g' := by
        have hxe' : h.1 * embed g' * h.1⁻¹ = embed g.1 := hxe
        rw [← hxe']; group
      have hmat : (h.1⁻¹).1 * g.1.1.1 * h.1.1 = g'.1.1 := by
        have := congrArg Units.val heq
        simpa [embed, Matrix.SpecialLinearGroup.toGL] using this
      rw [hmat]
      exact hg'
    exact off_diag_mem_m3 h.1 N (hconj g1 hg1U) (hconj g2 hg2U)
  apply hnoncomm
  refine ⟨⟨fun a b => ?_⟩⟩
  have hcomm : a * b * a⁻¹ * b⁻¹ = 1 := by
    set c : Hsub := a * b * a⁻¹ * b⁻¹
    have hcard_pos : 1 ≤ Nat.card Hsub := Nat.card_pos
    have hc_pow : c.1 ^ Nat.card Hsub = 1 := by
      have : Fintype Hsub := Fintype.ofFinite Hsub
      have h1 : c ^ Fintype.card Hsub = 1 := pow_card_eq_one
      rw [Nat.card_eq_fintype_card]
      exact congrArg Subtype.val h1
    have hred (h : Hsub) :
        Ideal.Quotient.mk m3 (h.1.1 0 1) = 0 ∧ Ideal.Quotient.mk m3 (h.1.1 1 0) = 0 :=
      ⟨Ideal.Quotient.eq_zero_iff_mem.2 (hoff h).1, Ideal.Quotient.eq_zero_iff_mem.2 (hoff h).2⟩
    let red : Matrix.GeneralLinearGroup (Fin 2) R3 →* Matrix.GeneralLinearGroup (Fin 2) (R3 ⧸ m3) :=
      Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk m3)
    have hred_comm : red a.1 * red b.1 = red b.1 * red a.1 := by
      apply Units.ext
      ext i j
      have ha := hred a
      have hb := hred b
      fin_cases i <;> fin_cases j <;>
        simp [red, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2, mul_comm]
    have hred_c : red c.1 = 1 := by
      have : red c.1 = red a.1 * red b.1 * (red a.1)⁻¹ * (red b.1)⁻¹ := by
        simp [c, map_mul, map_inv]
      rw [this, hred_comm]; group
    have hcong : ∀ i j, c.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) R3) i j ∈ m3 := by
      intro i j
      have hij : (red c.1).1 i j = (1 : Matrix (Fin 2) (Fin 2) (R3 ⧸ m3)) i j := by
        rw [hred_c]; rfl
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      have h1 : Ideal.Quotient.mk m3 ((1 : Matrix (Fin 2) (Fin 2) R3) i j) =
          (1 : Matrix (Fin 2) (Fin 2) (R3 ⧸ m3)) i j := by
        fin_cases i <;> fin_cases j <;> simp
      rw [h1, ← hij]
      exact sub_self _
    have hc1 : c.1 = 1 := eq_one_of_cong_one_and_pow_eq_one c.1 hcard_pos hcop hc_pow hcong
    exact Subtype.ext hc1
  calc a * b = (a * b * a⁻¹ * b⁻¹) * b * a := by group
    _ = 1 * b * a := by rw [hcomm]
    _ = b * a := by group


