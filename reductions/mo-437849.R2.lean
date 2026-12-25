import OMAStatements.S_mo_437849

-- Reduction mo-437849.R2 of Divisor of given order in short intervals
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Using the optimal-bandwidth trigonometric minorant T_{M,delta}(theta) =
-- (cos(2*pi*theta) - cos(2*pi*delta)) * |sum_{j=0}^{M-1} sin((j+1)*pi/(M+1)) e(j*theta)|^2
-- built from the first Dirichlet eigenfunction of the path graph P_M (with M = ceil(1/delta)
-- and delta = (log x)^2 / (4 * x^(1/3))), this reduction proves the exact closed-form cosine
-- expansion of T_{M,delta} and reduces the short-interval divisor problem to two orthogonal
-- exponential-sum bounds on d in [ceil(x^(1/3)), floor(2 * x^(1/3))]:
--   H1: low-frequency unsigned cancellation for 1 <= h <= floor(x^(1/30)) (Van der Corput range),
--   H2: high-frequency signed Dirichlet-weighted double exponential sum lower bound.

namespace OMA.R_mo_437849_R2

/-- Low-frequency unsigned exponential-sum cancellation over d in [x^(1/3), 2*x^(1/3)] for
frequencies 1 <= h <= floor((x^(1/3))^(1/10)). -/
def H1 : Prop :=
  ∀ᶠ x : ℝ in Filter.atTop,
    ∑ h ∈ Finset.Icc 1 (Nat.floor ((x ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 10))),
      |∑ d ∈ Finset.Icc (Nat.ceil (x ^ ((1 : ℝ) / 3))) (Nat.floor (2 * x ^ ((1 : ℝ) / 3))),
        Real.cos (2 * Real.pi * (h : ℝ) * (x + Real.log x ^ 2 / 2) / (d : ℝ))| ≤
    (x ^ ((1 : ℝ) / 3)) / 16

/-- High-frequency signed lower bound for the Dirichlet-eigenfunction weighted double
exponential sum over floor((x^(1/3))^(1/10)) < h <= ceil(4 * x^(1/3) / (log x)^2). -/
def H2 : Prop :=
  ∀ᶠ x : ℝ in Filter.atTop,
    let y : ℝ := x ^ ((1 : ℝ) / 3);
    let δ : ℝ := Real.log x ^ 2 / (4 * y);
    let M : ℕ := Nat.ceil (1 / δ);
    let H₀ : ℕ := Nat.floor (y ^ ((1 : ℝ) / 10));
    let α : ℝ := Real.pi / ((M : ℝ) + 1);
    let c₀ : ℝ := Real.cos α - Real.cos (2 * Real.pi * δ);
    (-((M : ℝ) + 1) * c₀ * y / 8) ≤
      ∑ h ∈ Finset.Icc (H₀ + 1) M,
        (Real.sin ((h : ℝ) * α) * Real.sin α +
          c₀ * (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
            Real.sin (((h : ℝ) + 1) * α) / Real.sin α)) *
        ∑ d ∈ Finset.Icc (Nat.ceil y) (Nat.floor (2 * y)),
          Real.cos (2 * Real.pi * (h : ℝ) * (x + Real.log x ^ 2 / 2) / (d : ℝ))

section

private lemma q_expand (f : ℕ → ℝ) (M : ℕ) (θ : ℝ) :
    (∑ j ∈ Finset.range M, f j * Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
    (∑ j ∈ Finset.range M, f j * Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
    (∑ j ∈ Finset.range M, f j ^ 2) +
      2 * ∑ h ∈ Finset.Icc 1 (M - 1),
        (∑ j ∈ Finset.range (M - h), f j * f (j + h)) *
          Real.cos (2 * Real.pi * (h : ℝ) * θ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    cases M with
    | zero =>
      simp [Real.cos_zero, Real.sin_zero]
    | succ m =>
      let N : ℕ := m + 1
      have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le m)
      have hsum1 : ∑ j ∈ Finset.range (N + 1), f j * Real.cos (2 * Real.pi * (j : ℝ) * θ) =
          (∑ j ∈ Finset.range N, f j * Real.cos (2 * Real.pi * (j : ℝ) * θ)) +
            f N * Real.cos (2 * Real.pi * (N : ℝ) * θ) := Finset.sum_range_succ _ N
      have hsum2 : ∑ j ∈ Finset.range (N + 1), f j * Real.sin (2 * Real.pi * (j : ℝ) * θ) =
          (∑ j ∈ Finset.range N, f j * Real.sin (2 * Real.pi * (j : ℝ) * θ)) +
            f N * Real.sin (2 * Real.pi * (N : ℝ) * θ) := Finset.sum_range_succ _ N
      have hsum3 : ∑ j ∈ Finset.range (N + 1), f j ^ 2 =
          (∑ j ∈ Finset.range N, f j ^ 2) + f N ^ 2 := Finset.sum_range_succ _ N
      change (∑ j ∈ Finset.range (N + 1), f j * Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
        (∑ j ∈ Finset.range (N + 1), f j * Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
        (∑ j ∈ Finset.range (N + 1), f j ^ 2) +
          2 * ∑ h ∈ Finset.Icc 1 (N + 1 - 1),
            (∑ j ∈ Finset.range (N + 1 - h), f j * f (j + h)) *
              Real.cos (2 * Real.pi * (h : ℝ) * θ)
      rw [hsum1, hsum2, hsum3]
      set A : ℝ := ∑ j ∈ Finset.range N, f j * Real.cos (2 * Real.pi * (j : ℝ) * θ)
      set B : ℝ := ∑ j ∈ Finset.range N, f j * Real.sin (2 * Real.pi * (j : ℝ) * θ)
      have hsq :
          (A + f N * Real.cos (2 * Real.pi * (N : ℝ) * θ)) ^ 2 +
          (B + f N * Real.sin (2 * Real.pi * (N : ℝ) * θ)) ^ 2 =
          (A ^ 2 + B ^ 2) + f N ^ 2 +
            2 * (A * (f N * Real.cos (2 * Real.pi * (N : ℝ) * θ)) +
                 B * (f N * Real.sin (2 * Real.pi * (N : ℝ) * θ))) := by
        have hcs : Real.cos (2 * Real.pi * (N : ℝ) * θ) ^ 2 +
            Real.sin (2 * Real.pi * (N : ℝ) * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
        nlinarith
      rw [hsq, ih]
      have hcross :
          A * (f N * Real.cos (2 * Real.pi * (N : ℝ) * θ)) +
          B * (f N * Real.sin (2 * Real.pi * (N : ℝ) * θ)) =
          ∑ h ∈ Finset.Icc 1 N,
            f (N - h) * f N * Real.cos (2 * Real.pi * (h : ℝ) * θ) := by
        have h1 : A * (f N * Real.cos (2 * Real.pi * (N : ℝ) * θ)) +
            B * (f N * Real.sin (2 * Real.pi * (N : ℝ) * θ)) =
            ∑ j ∈ Finset.range N,
              f j * f N * Real.cos (2 * Real.pi * ((N - j : ℕ) : ℝ) * θ) := by
          simp only [A, B, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjN : j ≤ N := le_of_lt (Finset.mem_range.mp hj)
          have hsub : 2 * Real.pi * ((N - j : ℕ) : ℝ) * θ =
              2 * Real.pi * (N : ℝ) * θ - 2 * Real.pi * (j : ℝ) * θ := by
            rw [Nat.cast_sub hjN]
            ring
          rw [hsub, Real.cos_sub]
          ring
        rw [h1]
        refine Finset.sum_nbij (fun j => N - j) ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_range.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1' := Finset.mem_range.mp hj₁
          have h2' := Finset.mem_range.mp hj₂
          dsimp only at heq
          omega
        · intro h hh
          have hh' := Finset.mem_Icc.mp hh
          refine ⟨N - h, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
        · intro j hj
          have := Finset.mem_range.mp hj
          rw [show N - (N - j) = j by omega]
      rw [hcross]
      have htop :
          ∑ h ∈ Finset.Icc 1 (N + 1 - 1),
            (∑ j ∈ Finset.range (N + 1 - h), f j * f (j + h)) *
              Real.cos (2 * Real.pi * (h : ℝ) * θ) =
          (∑ h ∈ Finset.Icc 1 (N - 1),
            (∑ j ∈ Finset.range (N - h), f j * f (j + h)) *
              Real.cos (2 * Real.pi * (h : ℝ) * θ)) +
          ∑ h ∈ Finset.Icc 1 N,
            f (N - h) * f N * Real.cos (2 * Real.pi * (h : ℝ) * θ) := by
        have hIcc1 : N + 1 - 1 = N := by omega
        rw [hIcc1]
        have hsplit1 : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
          ext h
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hNnot : N ∉ Finset.Icc 1 (N - 1) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hsplit1, Finset.sum_insert hNnot, Finset.sum_insert hNnot]
        have hmid :
            ∑ h ∈ Finset.Icc 1 (N - 1),
              (∑ j ∈ Finset.range (N + 1 - h), f j * f (j + h)) *
                Real.cos (2 * Real.pi * (h : ℝ) * θ) =
            (∑ h ∈ Finset.Icc 1 (N - 1),
              (∑ j ∈ Finset.range (N - h), f j * f (j + h)) *
                Real.cos (2 * Real.pi * (h : ℝ) * θ)) +
            ∑ h ∈ Finset.Icc 1 (N - 1),
              f (N - h) * f N * Real.cos (2 * Real.pi * (h : ℝ) * θ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun h hh => ?_
          have hh' := Finset.mem_Icc.mp hh
          have hsub1 : N + 1 - h = (N - h) + 1 := by omega
          rw [hsub1, Finset.sum_range_succ, show N - h + h = N by omega]
          ring
        rw [hmid]
        have hlast :
            (∑ j ∈ Finset.range (N + 1 - N), f j * f (j + N)) *
              Real.cos (2 * Real.pi * (N : ℝ) * θ) =
            f (N - N) * f N * Real.cos (2 * Real.pi * (N : ℝ) * θ) := by
          rw [show N + 1 - N = 1 by omega, show N - N = 0 by omega, Finset.sum_range_one, zero_add]
        rw [hlast]
        ring
      rw [htop]
      ring

private lemma u_closed_form (M h : ℕ) (hM : 1 ≤ M) (hh : h ≤ M + 1) :
    ∑ j ∈ Finset.range (M - h),
      Real.sin (((j : ℝ) + 1) * (Real.pi / ((M : ℝ) + 1))) *
      Real.sin (((j : ℝ) + 1 + (h : ℝ)) * (Real.pi / ((M : ℝ) + 1))) =
    ((((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * (Real.pi / ((M : ℝ) + 1))) +
      Real.sin (((h : ℝ) + 1) * (Real.pi / ((M : ℝ) + 1))) /
        Real.sin (Real.pi / ((M : ℝ) + 1))) / 2) := by
  set α : ℝ := Real.pi / ((M : ℝ) + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := div_pos Real.pi_pos hMpos
  have hα_lt : α < Real.pi := by
    rw [div_lt_iff₀ hMpos]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hsin_ne : Real.sin α ≠ 0 := ne_of_gt hsin_pos
  by_cases hhM : h ≤ M
  · have hmul :
        2 * Real.sin α *
          ∑ j ∈ Finset.range (M - h),
            Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 1 + (h : ℝ)) * α) =
        ((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) * Real.sin α +
          Real.sin (((h : ℝ) + 1) * α) := by
      have hterm : ∀ j : ℕ,
          2 * Real.sin α *
            (Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 1 + (h : ℝ)) * α)) =
          Real.cos ((h : ℝ) * α) * Real.sin α -
            (Real.sin (((2 * ((j + 1 : ℕ) : ℝ) + 1 + (h : ℝ)) * α)) -
             Real.sin (((2 * (j : ℝ) + 1 + (h : ℝ)) * α))) / 2 := by
        intro j
        have hprod : 2 * (Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 1 + (h : ℝ)) * α)) =
            Real.cos ((h : ℝ) * α) - Real.cos ((2 * (j : ℝ) + 2 + (h : ℝ)) * α) := by
          have hc1 := Real.cos_sub (((j : ℝ) + 1 + (h : ℝ)) * α) (((j : ℝ) + 1) * α)
          have hc2 := Real.cos_add (((j : ℝ) + 1 + (h : ℝ)) * α) (((j : ℝ) + 1) * α)
          have he1 : ((j : ℝ) + 1 + (h : ℝ)) * α - ((j : ℝ) + 1) * α = (h : ℝ) * α := by ring
          have he2 : ((j : ℝ) + 1 + (h : ℝ)) * α + ((j : ℝ) + 1) * α =
              (2 * (j : ℝ) + 2 + (h : ℝ)) * α := by ring
          rw [he1] at hc1
          rw [he2] at hc2
          linarith
        have htele : 2 * (Real.cos ((2 * (j : ℝ) + 2 + (h : ℝ)) * α) * Real.sin α) =
            Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1 + (h : ℝ)) * α) -
              Real.sin ((2 * (j : ℝ) + 1 + (h : ℝ)) * α) := by
          have hs1 := Real.sin_add ((2 * (j : ℝ) + 2 + (h : ℝ)) * α) α
          have hs2 := Real.sin_sub ((2 * (j : ℝ) + 2 + (h : ℝ)) * α) α
          have he1 : (2 * (j : ℝ) + 2 + (h : ℝ)) * α + α =
              (2 * ((j + 1 : ℕ) : ℝ) + 1 + (h : ℝ)) * α := by push_cast; ring
          have he2 : (2 * (j : ℝ) + 2 + (h : ℝ)) * α - α =
              (2 * (j : ℝ) + 1 + (h : ℝ)) * α := by ring
          rw [he1] at hs1
          rw [he2] at hs2
          linarith
        calc 2 * Real.sin α *
              (Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 1 + (h : ℝ)) * α))
            = (2 * (Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 1 + (h : ℝ)) * α))) *
                Real.sin α := by ring
          _ = (Real.cos ((h : ℝ) * α) - Real.cos ((2 * (j : ℝ) + 2 + (h : ℝ)) * α)) *
                Real.sin α := by rw [hprod]
          _ = Real.cos ((h : ℝ) * α) * Real.sin α -
                (2 * (Real.cos ((2 * (j : ℝ) + 2 + (h : ℝ)) * α) * Real.sin α)) / 2 := by ring
          _ = Real.cos ((h : ℝ) * α) * Real.sin α -
                (Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1 + (h : ℝ)) * α) -
                 Real.sin ((2 * (j : ℝ) + 1 + (h : ℝ)) * α)) / 2 := by rw [htele]
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range (M - h),
            2 * Real.sin α *
              (Real.sin (((j : ℝ) + 1) * α) * Real.sin (((j : ℝ) + 1 + (h : ℝ)) * α))
          = ∑ j ∈ Finset.range (M - h),
              (Real.cos ((h : ℝ) * α) * Real.sin α -
                (Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1 + (h : ℝ)) * α) -
                 Real.sin ((2 * (j : ℝ) + 1 + (h : ℝ)) * α)) / 2) :=
            Finset.sum_congr rfl fun j _ => hterm j
        _ = (∑ _j ∈ Finset.range (M - h), Real.cos ((h : ℝ) * α) * Real.sin α) -
            (∑ j ∈ Finset.range (M - h),
              (Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1 + (h : ℝ)) * α) -
               Real.sin ((2 * (j : ℝ) + 1 + (h : ℝ)) * α))) / 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        _ = ((M - h : ℕ) : ℝ) * (Real.cos ((h : ℝ) * α) * Real.sin α) -
            (Real.sin ((2 * ((M - h : ℕ) : ℝ) + 1 + (h : ℝ)) * α) -
             Real.sin ((2 * (0 : ℝ) + 1 + (h : ℝ)) * α)) / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            congr 2
            simpa using Finset.sum_range_sub
              (fun j : ℕ => Real.sin ((2 * (j : ℝ) + 1 + (h : ℝ)) * α)) (M - h)
        _ = ((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) * Real.sin α +
            Real.sin (((h : ℝ) + 1) * α) := by
            rw [Nat.cast_sub hhM]
            have htop_ang : (2 * ((M : ℝ) - (h : ℝ)) + 1 + (h : ℝ)) * α =
                2 * Real.pi - ((h : ℝ) + 1) * α := by
              have hMα : ((M : ℝ) + 1) * α = Real.pi := mul_div_cancel₀ Real.pi (ne_of_gt hMpos)
              linarith
            have hsin_top : Real.sin ((2 * ((M : ℝ) - (h : ℝ)) + 1 + (h : ℝ)) * α) =
                -Real.sin (((h : ℝ) + 1) * α) := by
              rw [htop_ang, Real.sin_two_pi_sub]
            have hbot_ang : (2 * (0 : ℝ) + 1 + (h : ℝ)) * α = ((h : ℝ) + 1) * α := by ring
            rw [hsin_top, hbot_ang]
            ring
    have h2sin : 2 * Real.sin α ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
    apply mul_left_cancel₀ h2sin
    rw [hmul]
    field_simp [hsin_ne]
  · have hh_eq : h = M + 1 := by omega
    subst hh_eq
    rw [show M - (M + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty]
    have hMα : ((M : ℝ) + 1) * α = Real.pi := mul_div_cancel₀ Real.pi (ne_of_gt hMpos)
    have h1 : (((M + 1 : ℕ) : ℝ)) * α = Real.pi := by push_cast; exact hMα
    have h2 : ((((M + 1 : ℕ) : ℝ)) + 1) * α = Real.pi + α := by push_cast; linarith
    rw [h1, h2, Real.cos_pi, Real.sin_add, Real.sin_pi, Real.cos_pi]
    push_cast
    field_simp [hsin_ne]
    ring

private lemma mul_cos_fourier (u : ℕ → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (huM : u M = 0) (huM1 : u (M + 1) = 0) (θ δ : ℝ) :
    (Real.cos (2 * Real.pi * θ) - Real.cos (2 * Real.pi * δ)) *
      (u 0 + 2 * ∑ h ∈ Finset.Icc 1 (M - 1), u h * Real.cos (2 * Real.pi * (h : ℝ) * θ)) =
    (u 1 - Real.cos (2 * Real.pi * δ) * u 0) +
      ∑ k ∈ Finset.Icc 1 M,
        (u (k - 1) + u (k + 1) - 2 * Real.cos (2 * Real.pi * δ) * u k) *
          Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
  have hsum_eq :
      ∑ h ∈ Finset.Icc 1 (M - 1), u h * Real.cos (2 * Real.pi * (h : ℝ) * θ) =
      ∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * (h : ℝ) * θ) := by
    have hsplit : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M ∉ Finset.Icc 1 (M - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot, huM, zero_mul, zero_add]
  rw [hsum_eq]
  have hprod :
      Real.cos (2 * Real.pi * θ) *
        (2 * ∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * (h : ℝ) * θ)) =
      (∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * ((h - 1 : ℕ) : ℝ) * θ)) +
      (∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * ((h + 1 : ℕ) : ℝ) * θ)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hc1 := Real.cos_add (2 * Real.pi * (h : ℝ) * θ) (2 * Real.pi * θ)
    have hc2 := Real.cos_sub (2 * Real.pi * (h : ℝ) * θ) (2 * Real.pi * θ)
    have he1 : 2 * Real.pi * (h : ℝ) * θ + 2 * Real.pi * θ =
        2 * Real.pi * ((h + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    have he2 : 2 * Real.pi * (h : ℝ) * θ - 2 * Real.pi * θ =
        2 * Real.pi * ((h - 1 : ℕ) : ℝ) * θ := by rw [Nat.cast_sub hh1]; push_cast; ring
    rw [he1] at hc1
    rw [he2] at hc2
    rw [hc1, hc2]
    ring
  have hshift_down :
      ∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * ((h - 1 : ℕ) : ℝ) * θ) =
      u 1 + ∑ k ∈ Finset.Icc 1 M, u (k + 1) * Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
    have hsplit1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : 1 ∉ Finset.Icc 2 M := by
      simp only [Finset.mem_Icc]
      omega
    have hsplitM : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotM : M ∉ Finset.Icc 1 (M - 1) := by
      simp only [Finset.mem_Icc]
      omega
    conv_lhs => rw [hsplit1, Finset.sum_insert hnot1]
    conv_rhs => rw [hsplitM, Finset.sum_insert hnotM, huM1, zero_mul, zero_add]
    have hzero : u 1 * Real.cos (2 * Real.pi * ((1 - 1 : ℕ) : ℝ) * θ) = u 1 := by
      simp [Real.cos_zero]
    rw [hzero]
    congr 1
    refine Finset.sum_nbij (fun h => h - 1) ?_ ?_ ?_ ?_
    · intro h hh
      have := Finset.mem_Icc.mp hh
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h₁ hh₁ h₂ hh₂ heq
      have := Finset.mem_Icc.mp hh₁
      have := Finset.mem_Icc.mp hh₂
      dsimp only at heq
      omega
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro h hh
      have := Finset.mem_Icc.mp hh
      rw [show h - 1 + 1 = h by omega]
  have hshift_up :
      u 0 * Real.cos (2 * Real.pi * θ) +
        ∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * ((h + 1 : ℕ) : ℝ) * θ) =
      ∑ k ∈ Finset.Icc 1 M, u (k - 1) * Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
    have hsplitM : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotM : M ∉ Finset.Icc 1 (M - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hsplit1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : 1 ∉ Finset.Icc 2 M := by
      simp only [Finset.mem_Icc]
      omega
    conv_lhs => rw [hsplitM, Finset.sum_insert hnotM, huM, zero_mul, zero_add]
    conv_rhs => rw [hsplit1, Finset.sum_insert hnot1]
    have hone : u (1 - 1) * Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) * θ) =
        u 0 * Real.cos (2 * Real.pi * θ) := by simp
    rw [hone]
    congr 1
    refine Finset.sum_nbij (fun h => h + 1) ?_ ?_ ?_ ?_
    · intro h hh
      have := Finset.mem_Icc.mp hh
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h₁ _ h₂ _ heq
      dsimp only at heq
      omega
    · intro k hk
      have := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro h _
      rw [show h + 1 - 1 = h by omega]
  have hcombine :
      ∑ k ∈ Finset.Icc 1 M,
        (u (k - 1) + u (k + 1) - 2 * Real.cos (2 * Real.pi * δ) * u k) *
          Real.cos (2 * Real.pi * (k : ℝ) * θ) =
      (∑ k ∈ Finset.Icc 1 M, u (k - 1) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) +
      (∑ k ∈ Finset.Icc 1 M, u (k + 1) * Real.cos (2 * Real.pi * (k : ℝ) * θ)) -
      2 * Real.cos (2 * Real.pi * δ) *
        ∑ k ∈ Finset.Icc 1 M, u k * Real.cos (2 * Real.pi * (k : ℝ) * θ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hcombine, ← hshift_up]
  have hstep :
      (Real.cos (2 * Real.pi * θ) - Real.cos (2 * Real.pi * δ)) *
        (u 0 + 2 * ∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * (h : ℝ) * θ)) =
      u 0 * Real.cos (2 * Real.pi * θ) +
      Real.cos (2 * Real.pi * θ) *
        (2 * ∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * (h : ℝ) * θ)) -
      Real.cos (2 * Real.pi * δ) * u 0 -
      2 * Real.cos (2 * Real.pi * δ) *
        ∑ h ∈ Finset.Icc 1 M, u h * Real.cos (2 * Real.pi * (h : ℝ) * θ) := by ring
  rw [hstep, hprod, hshift_down]
  ring

private lemma u_second_diff (M k : ℕ) (hM : 1 ≤ M) (hk : 1 ≤ k) (δ : ℝ) :
    let α : ℝ := Real.pi / ((M : ℝ) + 1)
    let c₀ : ℝ := Real.cos α - Real.cos (2 * Real.pi * δ)
    let uf : ℕ → ℝ := fun h =>
      (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
        Real.sin (((h : ℝ) + 1) * α) / Real.sin α) / 2
    uf (k - 1) + uf (k + 1) - 2 * Real.cos (2 * Real.pi * δ) * uf k =
      Real.sin ((k : ℝ) * α) * Real.sin α +
        c₀ * (((M : ℝ) - (k : ℝ)) * Real.cos ((k : ℝ) * α) +
          Real.sin (((k : ℝ) + 1) * α) / Real.sin α) := by
  intro α c₀ uf
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := div_pos Real.pi_pos hMpos
  have hα_lt : α < Real.pi := by
    rw [div_lt_iff₀ hMpos]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin α ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt)
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; push_cast; rfl
  have hkp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  have hc_sub : Real.cos (((k - 1 : ℕ) : ℝ) * α) =
      Real.cos ((k : ℝ) * α) * Real.cos α + Real.sin ((k : ℝ) * α) * Real.sin α := by
    rw [hkm1, sub_mul, one_mul, Real.cos_sub]
  have hc_add : Real.cos (((k + 1 : ℕ) : ℝ) * α) =
      Real.cos ((k : ℝ) * α) * Real.cos α - Real.sin ((k : ℝ) * α) * Real.sin α := by
    rw [hkp1, add_mul, one_mul, Real.cos_add]
  have hs_sub : Real.sin ((((k - 1 : ℕ) : ℝ) + 1) * α) =
      Real.sin (((k : ℝ) + 1) * α) * Real.cos α - Real.cos (((k : ℝ) + 1) * α) * Real.sin α := by
    have he : (((k - 1 : ℕ) : ℝ) + 1) * α = ((k : ℝ) + 1) * α - α := by rw [hkm1]; ring
    rw [he, Real.sin_sub]
  have hs_add : Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * α) =
      Real.sin (((k : ℝ) + 1) * α) * Real.cos α + Real.cos (((k : ℝ) + 1) * α) * Real.sin α := by
    have he : (((k + 1 : ℕ) : ℝ) + 1) * α = ((k : ℝ) + 1) * α + α := by rw [hkp1]; ring
    rw [he, Real.sin_add]
  dsimp only [uf, c₀]
  rw [hc_sub, hc_add, hs_sub, hs_add, hkm1, hkp1]
  field_simp [hsin_ne]
  ring

private lemma u_abs_le (M h : ℕ) (hM : 1 ≤ M) (hh : h ≤ M) :
    |((((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * (Real.pi / ((M : ℝ) + 1))) +
      Real.sin (((h : ℝ) + 1) * (Real.pi / ((M : ℝ) + 1))) /
        Real.sin (Real.pi / ((M : ℝ) + 1))) / 2)| ≤ ((M : ℝ) + 1) / 2 := by
  set α : ℝ := Real.pi / ((M : ℝ) + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := div_pos Real.pi_pos hMpos
  have hα_lt : α < Real.pi := by
    rw [div_lt_iff₀ hMpos]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin α ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt)
  let a : ℕ → ℝ := fun j => Real.sin (((j : ℝ) + 1) * α)
  have hu : ∑ j ∈ Finset.range (M - h), a j * a (j + h) =
      ((((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
        Real.sin (((h : ℝ) + 1) * α) / Real.sin α) / 2) := by
    have h0 := u_closed_form M h hM (by omega)
    simpa [a, α, add_assoc, add_comm, add_left_comm] using h0
  have hu0 : ∑ j ∈ Finset.range M, a j ^ 2 = ((M : ℝ) + 1) / 2 := by
    have h0 := u_closed_form M 0 hM (by omega)
    have hsin_ne' : Real.sin (Real.pi / ((M : ℝ) + 1)) ≠ 0 := hsin_ne
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero, sub_zero, zero_mul, Real.cos_zero,
      mul_one, zero_add, one_mul, div_self hsin_ne'] at h0
    simpa [a, α, sq] using h0
  rw [← hu]
  have h1 : |∑ j ∈ Finset.range (M - h), a j * a (j + h)| ≤
      ∑ j ∈ Finset.range (M - h), (a j ^ 2 + a (j + h) ^ 2) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hsq := sq_nonneg (|a j| - |a (j + h)|)
    rw [abs_mul]
    nlinarith [sq_abs (a j), sq_abs (a (j + h))]
  have h2 : ∑ j ∈ Finset.range (M - h), a j ^ 2 ≤ ∑ j ∈ Finset.range M, a j ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro j hj
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  have h3 : ∑ j ∈ Finset.range (M - h), a (j + h) ^ 2 ≤ ∑ j ∈ Finset.range M, a j ^ 2 := by
    have hmap : ∑ j ∈ Finset.range (M - h), a (j + h) ^ 2 =
        ∑ k ∈ (Finset.range (M - h)).image (fun j => j + h), a k ^ 2 := by
      rw [Finset.sum_image]
      intro x _ y _ hxy
      dsimp only at hxy
      omega
    rw [hmap]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h1
  linarith

private lemma minorant_fourier_eq (M : ℕ) (hM : 1 ≤ M) (δ θ : ℝ) :
    let α : ℝ := Real.pi / ((M : ℝ) + 1)
    let c₀ : ℝ := Real.cos α - Real.cos (2 * Real.pi * δ)
    (Real.cos (2 * Real.pi * θ) - Real.cos (2 * Real.pi * δ)) *
      ((∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1) * α) * Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
       (∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1) * α) * Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2) =
    ((M : ℝ) + 1) * c₀ / 2 +
      ∑ h ∈ Finset.Icc 1 M,
        (Real.sin ((h : ℝ) * α) * Real.sin α +
          c₀ * (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
            Real.sin (((h : ℝ) + 1) * α) / Real.sin α)) *
          Real.cos (2 * Real.pi * (h : ℝ) * θ) := by
  intro α c₀
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hα_pos : 0 < α := div_pos Real.pi_pos hMpos
  have hα_lt : α < Real.pi := by
    rw [div_lt_iff₀ hMpos]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith [Real.pi_pos]
  have hsin_ne : Real.sin α ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt)
  let a : ℕ → ℝ := fun j => Real.sin (((j : ℝ) + 1) * α)
  let uf : ℕ → ℝ := fun h =>
    (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
      Real.sin (((h : ℝ) + 1) * α) / Real.sin α) / 2
  have hq := q_expand a M θ
  have hu0 : ∑ j ∈ Finset.range M, a j ^ 2 = uf 0 := by
    have h0 := u_closed_form M 0 hM (by omega)
    simpa [a, uf, α, sq] using h0
  have huh : ∀ h ∈ Finset.Icc 1 (M - 1), ∑ j ∈ Finset.range (M - h), a j * a (j + h) = uf h := by
    intro h hh
    have hh' := Finset.mem_Icc.mp hh
    simpa [a, uf, α, add_assoc, add_comm, add_left_comm] using u_closed_form M h hM (by omega)
  have hq' :
      (∑ j ∈ Finset.range M, a j * Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
      (∑ j ∈ Finset.range M, a j * Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2 =
      uf 0 + 2 * ∑ h ∈ Finset.Icc 1 (M - 1), uf h * Real.cos (2 * Real.pi * (h : ℝ) * θ) := by
    rw [hq, hu0]
    congr 2
    refine Finset.sum_congr rfl fun h hh => by rw [huh h hh]
  have huM : uf M = 0 := by
    have h0 := u_closed_form M M hM (by omega)
    rw [Nat.sub_self, Finset.range_zero, Finset.sum_empty] at h0
    exact h0.symm
  have huM1 : uf (M + 1) = 0 := by
    have h0 := u_closed_form M (M + 1) hM le_rfl
    rw [show M - (M + 1) = 0 by omega, Finset.range_zero, Finset.sum_empty] at h0
    exact h0.symm
  change (Real.cos (2 * Real.pi * θ) - Real.cos (2 * Real.pi * δ)) *
    ((∑ j ∈ Finset.range M, a j * Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
     (∑ j ∈ Finset.range M, a j * Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2) = _
  rw [hq', mul_cos_fourier uf M hM huM huM1 θ δ]
  have hconst : uf 1 - Real.cos (2 * Real.pi * δ) * uf 0 = ((M : ℝ) + 1) * c₀ / 2 := by
    have huf0 : uf 0 = ((M : ℝ) + 1) / 2 := by
      simp only [uf, Nat.cast_zero, sub_zero, zero_mul, Real.cos_zero, mul_one, zero_add,
        one_mul, div_self hsin_ne]
    have huf1 : uf 1 = ((M : ℝ) + 1) * Real.cos α / 2 := by
      simp only [uf, Nat.cast_one, one_mul]
      have hsin2 : Real.sin ((1 + 1) * α) = 2 * Real.sin α * Real.cos α := by
        rw [show (1 + 1 : ℝ) * α = 2 * α by ring, Real.sin_two_mul]
      rw [hsin2]
      field_simp [hsin_ne]
      ring
    rw [huf0, huf1]
    dsimp only [c₀]
    ring
  rw [hconst]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [u_second_diff M k hM hk1 δ]

private lemma coeff_bound {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 10) :
    let M : ℕ := Nat.ceil (1 / δ)
    let α : ℝ := Real.pi / ((M : ℝ) + 1)
    let c₀ : ℝ := Real.cos α - Real.cos (2 * Real.pi * δ)
    0 < c₀ ∧ ∀ h : ℕ, 1 ≤ h → h ≤ M →
      |Real.sin ((h : ℝ) * α) * Real.sin α +
        c₀ * (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
          Real.sin (((h : ℝ) + 1) * α) / Real.sin α)| ≤
      2 * ((M : ℝ) + 1) * c₀ := by
  intro M α c₀
  have hM_ge : 1 / δ ≤ (M : ℝ) := Nat.le_ceil (1 / δ)
  have hM1_gt : 1 / δ < (M : ℝ) + 1 := by linarith
  have hM_pos : 1 ≤ M := by
    have h10 : (10 : ℝ) ≤ 1 / δ := by
      rw [le_div_iff₀ hδ_pos]
      linarith
    have hM10 : (10 : ℝ) ≤ (M : ℝ) := le_trans h10 hM_ge
    have hM10' : 10 ≤ M := by exact_mod_cast hM10
    omega
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hα_lt_πδ : α < Real.pi * δ := by
    rw [div_lt_iff₀ hM1_pos]
    have h1 : 1 < ((M : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hM1_gt
    nlinarith [Real.pi_pos]
  have hπδ_pos : 0 < Real.pi * δ := mul_pos Real.pi_pos hδ_pos
  have h2πδ_le : 2 * Real.pi * δ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos_gt : Real.cos (Real.pi * δ) < Real.cos α := by
    refine Real.strictAntiOn_cos ?_ ?_ hα_lt_πδ
    · exact ⟨le_of_lt (div_pos Real.pi_pos hM1_pos), by linarith [Real.pi_pos]⟩
    · exact ⟨le_of_lt hπδ_pos, by linarith [Real.pi_pos]⟩
  have hcos_diff : 6 * δ ^ 2 ≤ Real.cos (Real.pi * δ) - Real.cos (2 * Real.pi * δ) := by
    have hsub := Real.cos_sub_cos (Real.pi * δ) (2 * Real.pi * δ)
    have h1 : (Real.pi * δ + 2 * Real.pi * δ) / 2 = 3 * Real.pi * δ / 2 := by ring
    have h2 : (Real.pi * δ - 2 * Real.pi * δ) / 2 = -(Real.pi * δ / 2) := by ring
    rw [h1, h2, Real.sin_neg] at hsub
    have hs1 : 3 * δ ≤ Real.sin (3 * Real.pi * δ / 2) := by
      have hm := Real.mul_le_sin (x := 3 * Real.pi * δ / 2) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have heq : 2 / Real.pi * (3 * Real.pi * δ / 2) = 3 * δ := by
        field_simp [ne_of_gt Real.pi_pos]
      linarith
    have hs2 : δ ≤ Real.sin (Real.pi * δ / 2) := by
      have hm := Real.mul_le_sin (x := Real.pi * δ / 2) (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
      have heq : 2 / Real.pi * (Real.pi * δ / 2) = δ := by
        field_simp [ne_of_gt Real.pi_pos]
      linarith
    have hsin_prod : 3 * δ ^ 2 ≤ Real.sin (3 * Real.pi * δ / 2) * Real.sin (Real.pi * δ / 2) := by
      nlinarith
    linarith
  have hc0_ge : 6 * δ ^ 2 < c₀ := by
    dsimp only [c₀]
    linarith
  have hc0_pos : 0 < c₀ := lt_trans (by positivity) hc0_ge
  refine ⟨hc0_pos, fun h _ hhM => ?_⟩
  have hu_le := u_abs_le M h hM_pos hhM
  have hterm2 :
      |c₀ * (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
        Real.sin (((h : ℝ) + 1) * α) / Real.sin α)| ≤ ((M : ℝ) + 1) * c₀ := by
    rw [abs_mul, abs_of_pos hc0_pos]
    have h2 : |(((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
        Real.sin (((h : ℝ) + 1) * α) / Real.sin α)| ≤ (M : ℝ) + 1 := by
      have hdiv : |((((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
          Real.sin (((h : ℝ) + 1) * α) / Real.sin α) / 2)| =
          |(((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
            Real.sin (((h : ℝ) + 1) * α) / Real.sin α)| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    nlinarith
  have hterm1 : |Real.sin ((h : ℝ) * α) * Real.sin α| ≤ ((M : ℝ) + 1) * c₀ := by
    have hα_pos : 0 < α := div_pos Real.pi_pos hM1_pos
    have hs1 : |Real.sin ((h : ℝ) * α)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin α| ≤ α := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hα_pos) (by linarith [Real.pi_pos]))]
      exact Real.sin_le (le_of_lt hα_pos)
    have hmul1 : |Real.sin ((h : ℝ) * α) * Real.sin α| ≤ α := by
      rw [abs_mul]
      calc |Real.sin ((h : ℝ) * α)| * |Real.sin α|
          ≤ 1 * α := mul_le_mul hs1 hs2 (abs_nonneg _) zero_le_one
        _ = α := one_mul α
    have hα_le : α ≤ ((M : ℝ) + 1) * c₀ := by
      rw [div_le_iff₀ hM1_pos]
      have h1 : 1 < ((M : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp hM1_gt
      have hsq : 1 < δ ^ 2 * ((M : ℝ) + 1) ^ 2 := by nlinarith
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    exact le_trans hmul1 hα_le
  calc |Real.sin ((h : ℝ) * α) * Real.sin α +
        c₀ * (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
          Real.sin (((h : ℝ) + 1) * α) / Real.sin α)|
      ≤ |Real.sin ((h : ℝ) * α) * Real.sin α| +
        |c₀ * (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
          Real.sin (((h : ℝ) + 1) * α) / Real.sin α)| := abs_add_le _ _
    _ ≤ ((M : ℝ) + 1) * c₀ + ((M : ℝ) + 1) * c₀ := add_le_add hterm1 hterm2
    _ = 2 * ((M : ℝ) + 1) * c₀ := by ring

private lemma cos_gt_implies_near_int {δ θ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hcos : Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * θ)) :
    ∃ m : ℤ, |θ - (m : ℝ)| < δ := by
  let m : ℤ := round θ
  refine ⟨m, ?_⟩
  have hhalf : |θ - (m : ℝ)| ≤ 1 / 2 := abs_sub_round θ
  have hcos_eq : Real.cos (2 * Real.pi * |θ - (m : ℝ)|) = Real.cos (2 * Real.pi * θ) := by
    have h1 : Real.cos (2 * Real.pi * |θ - (m : ℝ)|) = Real.cos (2 * Real.pi * (θ - (m : ℝ))) := by
      rcases le_or_gt 0 (θ - (m : ℝ)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, mul_neg, Real.cos_neg]
    rw [h1]
    have h2 : 2 * Real.pi * (θ - (m : ℝ)) = 2 * Real.pi * θ + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h2, Real.cos_add_int_mul_two_pi]
  by_contra hnot
  push Not at hnot
  have hle : Real.cos (2 * Real.pi * |θ - (m : ℝ)|) ≤ Real.cos (2 * Real.pi * δ) := by
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ (by nlinarith [Real.pi_pos])
    · exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · exact ⟨by nlinarith [Real.pi_pos, abs_nonneg (θ - (m : ℝ))], by nlinarith [Real.pi_pos]⟩
  linarith

private lemma large_x_params {x : ℝ} (hx : (10 : ℝ) ^ 27 ≤ x) :
    let y : ℝ := x ^ ((1 : ℝ) / 3)
    let δ : ℝ := Real.log x ^ 2 / (4 * y)
    let M : ℕ := Nat.ceil (1 / δ)
    let H₀ : ℕ := Nat.floor (y ^ ((1 : ℝ) / 10))
    0 < y ∧ 100 ≤ y ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ 1 ≤ M ∧ H₀ < M ∧
      (3 / 4 : ℝ) * y ≤ ((Finset.Icc (Nat.ceil y) (Nat.floor (2 * y))).card : ℝ) := by
  intro y δ M H₀
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set r : ℝ := x ^ ((1 : ℝ) / 9)
  have hr_ge : (1000 : ℝ) ≤ r := by
    have h1 : ((10 : ℝ) ^ 27) ^ ((1 : ℝ) / 9) ≤ r :=
      Real.rpow_le_rpow (by positivity) hx (by norm_num)
    have h2 : ((10 : ℝ) ^ 27) ^ ((1 : ℝ) / 9) = (1000 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    linarith
  have hr_pos : 0 < r := by linarith
  have hy_eq : y = r ^ 3 := by
    dsimp only [y, r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]
    norm_num
  have hx_eq : x = r ^ 9 := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]
    norm_num
  have hy_ge_109 : (10 : ℝ) ^ 9 ≤ y := by
    rw [hy_eq]
    calc (10 : ℝ) ^ 9 = (1000 : ℝ) ^ 3 := by norm_num
      _ ≤ r ^ 3 := by gcongr
  have hy_pos : 0 < y := by linarith
  have hy_100 : 100 ≤ y := by linarith
  have hlogr_ge1 : 1 ≤ Real.log r := by
    have hexp : Real.exp 1 ≤ r := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) hr_ge
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log r := Real.log_le_log (Real.exp_pos 1) hexp
  have hlogr_le : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr_pos
    linarith
  have hlogx_eq : Real.log x = 9 * Real.log r := by
    rw [hx_eq, Real.log_pow]
    push_cast
    ring
  have hlogx_ge9 : 9 ≤ Real.log x := by linarith
  have hlogx_le : Real.log x ≤ 9 * r := by linarith
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδ_upper : δ ≤ 81 / (4 * r) := by
    dsimp only [δ]
    rw [hy_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.log x ^ 2 ≤ (9 * r) ^ 2 := by nlinarith
    nlinarith
  have hδ_le : δ ≤ 1 / 10 := by
    have h81 : 81 / (4 * r) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans hδ_upper h81
  have hM_ge : 4 * r / 81 ≤ (M : ℝ) := by
    have h1 : 4 * r / 81 ≤ 1 / δ := by
      rw [div_le_div_iff₀ (by norm_num) hδ_pos]
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * r)).mp hδ_upper
      linarith
    exact le_trans h1 (Nat.le_ceil (1 / δ))
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h1
  have hH0_lt_M : H₀ < M := by
    have hpow7 : (100 : ℝ) ≤ r ^ ((7 : ℝ) / 10) := by
      have h1 : (1000 : ℝ) ^ ((7 : ℝ) / 10) ≤ r ^ ((7 : ℝ) / 10) :=
        Real.rpow_le_rpow (by norm_num) hr_ge (by norm_num)
      have h2 : (100 : ℝ) ≤ (1000 : ℝ) ^ ((7 : ℝ) / 10) := by
        have h1000 : (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h1000, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        calc (100 : ℝ) = (10 : ℝ) ^ (2 : ℝ) := by norm_num
          _ ≤ (10 : ℝ) ^ ((3 : ℝ) * (7 / 10)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact le_trans h2 h1
    have hy10_eq : y ^ ((1 : ℝ) / 10) = r ^ ((3 : ℝ) / 10) := by
      rw [hy_eq, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]
      norm_num
    have hprod : r ^ ((3 : ℝ) / 10) * r ^ ((7 : ℝ) / 10) = r := by
      rw [← Real.rpow_add hr_pos]
      norm_num
    have hH0_le : (H₀ : ℝ) ≤ r ^ ((3 : ℝ) / 10) := by
      rw [← hy10_eq]
      exact Nat.floor_le (by positivity)
    have hr3_pos : 0 < r ^ ((3 : ℝ) / 10) := Real.rpow_pos_of_pos hr_pos _
    have hlt_real : (H₀ : ℝ) < (M : ℝ) := by nlinarith
    exact_mod_cast hlt_real
  have hcard : (3 / 4 : ℝ) * y ≤ ((Finset.Icc (Nat.ceil y) (Nat.floor (2 * y))).card : ℝ) := by
    have hceil_lt : (Nat.ceil y : ℝ) < y + 1 := Nat.ceil_lt_add_one (le_of_lt hy_pos)
    have hfloor_gt : 2 * y - 1 < (Nat.floor (2 * y) : ℝ) := Nat.sub_one_lt_floor (2 * y)
    have hle_cf : Nat.ceil y ≤ Nat.floor (2 * y) := by
      have : (Nat.ceil y : ℝ) ≤ (Nat.floor (2 * y) : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.card_Icc]
    have hsub : (Nat.floor (2 * y) + 1 - Nat.ceil y : ℕ) = Nat.floor (2 * y) + 1 - Nat.ceil y := rfl
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  exact ⟨hy_pos, hy_100, hδ_pos, hδ_le, hM_pos, hH0_lt_M, hcard⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_437849.main := by
  intro h1 h2
  have hbig : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ^ 27 ≤ x :=
    Filter.eventually_atTop.mpr ⟨(10 : ℝ) ^ 27, fun _ hx => hx⟩
  filter_upwards [h1, h2, hbig] with x hx1 hx2 hxbig
  set y : ℝ := x ^ ((1 : ℝ) / 3)
  set L : ℝ := Real.log x ^ 2
  set c : ℝ := x + L / 2
  set δ : ℝ := L / (4 * y)
  set M : ℕ := Nat.ceil (1 / δ)
  set H₀ : ℕ := Nat.floor (y ^ ((1 : ℝ) / 10))
  set α : ℝ := Real.pi / ((M : ℝ) + 1)
  set c₀ : ℝ := Real.cos α - Real.cos (2 * Real.pi * δ)
  set D : Finset ℕ := Finset.Icc (Nat.ceil y) (Nat.floor (2 * y))
  obtain ⟨hy_pos, hy_100, hδ_pos, hδ_le, hM_pos, hH0_lt_M, hcard⟩ := large_x_params hxbig
  change 0 < y at hy_pos
  change 100 ≤ y at hy_100
  change 0 < δ at hδ_pos
  change δ ≤ 1 / 10 at hδ_le
  change 1 ≤ M at hM_pos
  change H₀ < M at hH0_lt_M
  change (3 / 4 : ℝ) * y ≤ (D.card : ℝ) at hcard
  obtain ⟨hc0_pos, hcoeff⟩ := coeff_bound hδ_pos hδ_le
  change 0 < c₀ at hc0_pos
  let b : ℕ → ℝ := fun h =>
    Real.sin ((h : ℝ) * α) * Real.sin α +
      c₀ * (((M : ℝ) - (h : ℝ)) * Real.cos ((h : ℝ) * α) +
        Real.sin (((h : ℝ) + 1) * α) / Real.sin α)
  change ∀ h : ℕ, 1 ≤ h → h ≤ M → |b h| ≤ 2 * ((M : ℝ) + 1) * c₀ at hcoeff
  let T : ℝ → ℝ := fun θ =>
    (Real.cos (2 * Real.pi * θ) - Real.cos (2 * Real.pi * δ)) *
      ((∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1) * α) * Real.cos (2 * Real.pi * (j : ℝ) * θ)) ^ 2 +
       (∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1) * α) * Real.sin (2 * Real.pi * (j : ℝ) * θ)) ^ 2)
  have hsum_T :
      ∑ d ∈ D, T (c / (d : ℝ)) =
      (D.card : ℝ) * (((M : ℝ) + 1) * c₀ / 2) +
        (∑ h ∈ Finset.Icc 1 H₀,
          b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ))) +
        (∑ h ∈ Finset.Icc (H₀ + 1) M,
          b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ))) := by
    have h1' : ∑ d ∈ D, T (c / (d : ℝ)) =
        (D.card : ℝ) * (((M : ℝ) + 1) * c₀ / 2) +
        ∑ h ∈ Finset.Icc 1 M,
          b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ)) := by
      have heach : ∀ d ∈ D, T (c / (d : ℝ)) =
          ((M : ℝ) + 1) * c₀ / 2 +
          ∑ h ∈ Finset.Icc 1 M, b h * Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ)) := by
        intro d _
        have hm := minorant_fourier_eq M hM_pos δ (c / (d : ℝ))
        simpa [T, b, α, c₀, mul_div_assoc] using hm
      rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.mul_sum]
    rw [h1', add_assoc]
    congr 1
    have hdisj : Disjoint (Finset.Icc 1 H₀) (Finset.Icc (H₀ + 1) M) := by
      rw [Finset.disjoint_left]
      intro h hh1 hh2
      have := (Finset.mem_Icc.mp hh1).2
      have := (Finset.mem_Icc.mp hh2).1
      omega
    have hunion : Finset.Icc 1 M = Finset.Icc 1 H₀ ∪ Finset.Icc (H₀ + 1) M := by
      ext h
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hlow_abs :
      |∑ h ∈ Finset.Icc 1 H₀,
        b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ))| ≤
      ((M : ℝ) + 1) * c₀ * y / 8 := by
    have hstep1 := Finset.abs_sum_le_sum_abs
      (fun h => b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ)))
      (Finset.Icc 1 H₀)
    have hstep2 :
        ∑ h ∈ Finset.Icc 1 H₀,
          |b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ))| ≤
        ∑ h ∈ Finset.Icc 1 H₀,
          (2 * ((M : ℝ) + 1) * c₀) *
            |∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ))| := by
      refine Finset.sum_le_sum fun h hh => ?_
      have hh' := Finset.mem_Icc.mp hh
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcoeff h hh'.1 (by omega)) (abs_nonneg _)
    rw [← Finset.mul_sum] at hstep2
    have hstep3 :
        (2 * ((M : ℝ) + 1) * c₀) *
          ∑ h ∈ Finset.Icc 1 H₀,
            |∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ))| ≤
        (2 * ((M : ℝ) + 1) * c₀) * (y / 16) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [y, c, L, H₀, D] using hx1
    calc |∑ h ∈ Finset.Icc 1 H₀,
            b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ))|
        ≤ (2 * ((M : ℝ) + 1) * c₀) * (y / 16) := le_trans (le_trans hstep1 hstep2) hstep3
      _ = ((M : ℝ) + 1) * c₀ * y / 8 := by ring
  have hlow_ge : -(((M : ℝ) + 1) * c₀ * y / 8) ≤
      ∑ h ∈ Finset.Icc 1 H₀,
        b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ)) :=
    (abs_le.mp hlow_abs).1
  have hhigh_ge : -((M : ℝ) + 1) * c₀ * y / 8 ≤
      ∑ h ∈ Finset.Icc (H₀ + 1) M,
        b h * ∑ d ∈ D, Real.cos (2 * Real.pi * (h : ℝ) * c / (d : ℝ)) := by
    simpa [y, L, c, δ, M, H₀, α, c₀, D, b] using hx2
  have hconst_ge : (3 / 8 : ℝ) * (((M : ℝ) + 1) * c₀ * y) ≤
      (D.card : ℝ) * (((M : ℝ) + 1) * c₀ / 2) := by
    have hpos : 0 ≤ ((M : ℝ) + 1) * c₀ / 2 := by positivity
    calc (3 / 8 : ℝ) * (((M : ℝ) + 1) * c₀ * y)
        = ((3 / 4 : ℝ) * y) * (((M : ℝ) + 1) * c₀ / 2) := by ring
      _ ≤ (D.card : ℝ) * (((M : ℝ) + 1) * c₀ / 2) := mul_le_mul_of_nonneg_right hcard hpos
  have hsum_pos : 0 < ∑ d ∈ D, T (c / (d : ℝ)) := by
    have hpos : 0 < ((M : ℝ) + 1) * c₀ * y := by positivity
    linarith only [hsum_T, hlow_ge, hhigh_ge, hconst_ge, hpos]
  have hex_d : ∃ d ∈ D, 0 < T (c / (d : ℝ)) := by
    by_contra hno
    push Not at hno
    have hle : ∑ d ∈ D, T (c / (d : ℝ)) ≤ 0 := Finset.sum_nonpos fun d hd => hno d hd
    linarith only [hsum_pos, hle]
  obtain ⟨d, hdD, hTd⟩ := hex_d
  have hd_mem := Finset.mem_Icc.mp hdD
  have hy_le_d : y ≤ (d : ℝ) := Nat.ceil_le.mp hd_mem.1
  have hd_le_2y : (d : ℝ) ≤ 2 * y := (Nat.le_floor_iff (by positivity)).mp hd_mem.2
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le hy_pos hy_le_d
  have hcos_gt : Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (c / (d : ℝ))) := by
    by_contra hle
    push Not at hle
    have hsq_nn : 0 ≤
        (∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1) * α) * Real.cos (2 * Real.pi * (j : ℝ) * (c / (d : ℝ)))) ^ 2 +
        (∑ j ∈ Finset.range M, Real.sin (((j : ℝ) + 1) * α) * Real.sin (2 * Real.pi * (j : ℝ) * (c / (d : ℝ)))) ^ 2 := by
      positivity
    have hTle : T (c / (d : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hsq_nn
    linarith only [hTd, hTle]
  obtain ⟨m, hm⟩ := cos_gt_implies_near_int hδ_pos (by linarith only [hδ_le]) hcos_gt
  have hdist : |c - (m : ℝ) * (d : ℝ)| ≤ L / 2 := by
    have heq : c - (m : ℝ) * (d : ℝ) = (c / (d : ℝ) - (m : ℝ)) * (d : ℝ) := by
      field_simp [ne_of_gt hd_pos]
    rw [heq, abs_mul, abs_of_pos hd_pos]
    have h1 : |c / (d : ℝ) - (m : ℝ)| * (d : ℝ) ≤ δ * (2 * y) :=
      mul_le_mul (le_of_lt hm) hd_le_2y (le_of_lt hd_pos) (le_of_lt hδ_pos)
    have h2 : δ * (2 * y) = L / 2 := by
      dsimp only [δ]
      rw [show L / (4 * y) * (2 * y) = (L / 2) * (y / y) by ring,
        div_self (ne_of_gt hy_pos), mul_one]
    linarith only [h1, h2]
  have hmd_lo : x ≤ (m : ℝ) * (d : ℝ) := by
    have h1 := (abs_le.mp hdist).2
    have hc : c = x + L / 2 := rfl
    linarith only [h1, hc]
  have hmd_hi : (m : ℝ) * (d : ℝ) ≤ x + L := by
    have h1 := (abs_le.mp hdist).1
    have hc : c = x + L / 2 := rfl
    linarith only [h1, hc]
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hxbig
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by nlinarith only [hx_pos, hd_pos, hmd_lo]
  have hm_pos_int : (0 : ℤ) < m := by exact_mod_cast hm_pos_real
  let k : ℕ := m.toNat
  have hk_cast : (k : ℝ) = (m : ℝ) := by
    have : (k : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm_pos_int)
    exact_mod_cast this
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := by linarith only [hm_pos_real, hk_cast]
    exact_mod_cast this
  have hd_pos_nat : 0 < d := by exact_mod_cast hd_pos
  refine ⟨k * d, d, Nat.mul_pos hk_pos hd_pos_nat, ?_, ?_, dvd_mul_left d k, hy_le_d, hd_le_2y⟩
  · rw [Nat.cast_mul, hk_cast]
    exact hmd_lo
  · rw [Nat.cast_mul, hk_cast]
    exact hmd_hi

end OMA.R_mo_437849_R2
