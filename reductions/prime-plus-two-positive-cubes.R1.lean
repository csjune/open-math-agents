import OMAStatements.S_prime_plus_two_positive_cubes

-- Reduction prime-plus-two-positive-cubes.R1 of Is every integer greater than 308 an odd prime plus two positive cubes?
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
# Hardy–Littlewood Circle-Method Reduction of Applegate–Pratt Conjecture 1.5

Proves unconditionally:
1. Exact Fourier orthogonality on `(0, 1]` for integer frequencies:
   `∫ θ in Set.Ioc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * θ) = if k = 0 then 1 else 0`.
2. Exact circle-method representation identity for every `n : ℕ`:
   `∫ θ in Set.Ioc (0 : ℝ) 1, P_n(θ) * C_n(θ)^2 * e(-n θ)` equals the integer count of triples
   `(p, x, y)` with `3 ≤ p ≤ n` prime, `1 ≤ x, y`, `x^3, y^3 ≤ n`, and `p + x^3 + y^3 = n`.
3. Measurability and exact major/minor arc integral splitting on `(0, 1]` for the Siegel–Walfisz
   major arcs `M_n` of denominator bound `Q(n) = ⌊(log n)^4⌋` and half-width `(log n)^2 / n`
   (which are strictly pairwise disjoint for every `n ≥ 10^16`, since `2 (log n)^10 < n`).

This splits `OMA.S_prime_plus_two_positive_cubes.main` into three orthogonal components:
- `H1`: Finite verification for `308 < n < 10^16` (Applegate–Pratt, arXiv:2609.20505, Cor. 3.5).
- `H2`: Unconditional Siegel–Walfisz major-arc lower bound for `n ≥ 10^16`
  (actual main term `~ Γ(4/3)^2 * S(n) * n^(2/3) / log n >= 1.1 * n^(2/3) / (log n * log log n)`).
- `H3`: Minor-arc cancellation bound on `(0, 1] \ M_n` for `n ≥ 10^16` (the open analytic core).
-/

namespace OMA.R_prime_plus_two_positive_cubes_R1

open MeasureTheory
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 308 < n → n < 10 ^ 16 →
    ∃ p x y : ℕ, p.Prime ∧ Odd p ∧ 0 < x ∧ 0 < y ∧ n = p + x ^ 3 + y ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 16 ≤ n →
    let P (θ : ℝ) : ℂ :=
      ∑ p ∈ (Finset.Icc 3 n).filter Nat.Prime,
        Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (θ : ℂ))
    let C (θ : ℝ) : ℂ :=
      ∑ x ∈ (Finset.Icc 1 n).filter (fun x => x ^ 3 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((x ^ 3 : ℕ) : ℂ) * (θ : ℂ))
    let M : Set ℝ :=
      {θ ∈ Set.Ioc (0 : ℝ) 1 |
        ∃ q ∈ Finset.Icc 1 (Nat.floor ((Real.log (n : ℝ)) ^ 4)),
        ∃ a ∈ Finset.Icc 0 q, Nat.Coprime a q ∧
          |θ - (a : ℝ) / (q : ℝ)| ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)}
    (1 / 10 : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
      (∫ θ in M,
        P θ * C θ ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)))).re

def H3 : Prop :=
  ∀ n : ℕ, 10 ^ 16 ≤ n →
    let P (θ : ℝ) : ℂ :=
      ∑ p ∈ (Finset.Icc 3 n).filter Nat.Prime,
        Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (θ : ℂ));
    let C (θ : ℝ) : ℂ :=
      ∑ x ∈ (Finset.Icc 1 n).filter (fun x => x ^ 3 ≤ n),
        Complex.exp (2 * Real.pi * Complex.I * ((x ^ 3 : ℕ) : ℂ) * (θ : ℂ));
    let M : Set ℝ :=
      {θ ∈ Set.Ioc (0 : ℝ) 1 |
        ∃ q ∈ Finset.Icc 1 (Nat.floor ((Real.log (n : ℝ)) ^ 4)),
        ∃ a ∈ Finset.Icc 0 q, Nat.Coprime a q ∧
          |θ - (a : ℝ) / (q : ℝ)| ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)};
    -((1 / 10 : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))) <
      (∫ θ in Set.Ioc (0 : ℝ) 1 \ M,
        P θ * C θ ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)))).re

section Helpers

private lemma integral_exp_int_eq (k : ℤ) :
    ∫ θ in Set.Ioc (0 : ℝ) 1,
      Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (θ : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  split_ifs with hk
  · subst hk
    simp
  · have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      · exact Int.cast_ne_zero.2 hk
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
      have heq : (2 * Real.pi * Complex.I * (k : ℂ)) * ((1 : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [heq]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have h0 : Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [h1, h0, sub_self, zero_div]

private lemma measurableSet_majorArcs (Q : ℕ) (r : ℝ) :
    MeasurableSet
      {θ ∈ Set.Ioc (0 : ℝ) 1 |
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.Icc 0 q, Nat.Coprime a q ∧
          |θ - (a : ℝ) / (q : ℝ)| ≤ r} := by
  have heq :
      {θ ∈ Set.Ioc (0 : ℝ) 1 |
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.Icc 0 q, Nat.Coprime a q ∧
          |θ - (a : ℝ) / (q : ℝ)| ≤ r} =
      Set.Ioc (0 : ℝ) 1 ∩
        (⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ Finset.Icc 0 q, ⋃ (_ : Nat.Coprime a q),
          {θ : ℝ | |θ - (a : ℝ) / (q : ℝ)| ≤ r}) := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  rw [heq]
  refine measurableSet_Ioc.inter ?_
  refine Finset.measurableSet_biUnion _ (fun q _ => ?_)
  refine Finset.measurableSet_biUnion _ (fun a _ => ?_)
  refine MeasurableSet.iUnion (fun _ => ?_)
  exact (isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

private lemma continuous_exp_linear (c : ℂ) :
    Continuous (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma circle_method_integral_eq (n : ℕ) :
    let Ps : Finset ℕ := (Finset.Icc 3 n).filter Nat.Prime
    let Cs : Finset ℕ := (Finset.Icc 1 n).filter (fun x => x ^ 3 ≤ n)
    let P (θ : ℝ) : ℂ :=
      ∑ p ∈ Ps, Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (θ : ℂ))
    let C (θ : ℝ) : ℂ :=
      ∑ x ∈ Cs, Complex.exp (2 * Real.pi * Complex.I * ((x ^ 3 : ℕ) : ℂ) * (θ : ℂ))
    ∫ θ in Set.Ioc (0 : ℝ) 1,
      P θ * C θ ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) =
      ∑ p ∈ Ps, ∑ x ∈ Cs, ∑ y ∈ Cs,
        if (p + x ^ 3 + y ^ 3 : ℕ) = n then (1 : ℂ) else 0 := by
  intro Ps Cs P C
  have hexpand : ∀ θ : ℝ,
      P θ * C θ ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) =
        ∑ p ∈ Ps, ∑ x ∈ Cs, ∑ y ∈ Cs,
          Complex.exp ((2 * Real.pi * Complex.I * ((((p + x ^ 3 + y ^ 3 : ℕ) : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (θ : ℂ)) := by
    intro θ
    have hC2 : C θ ^ 2 =
        ∑ x ∈ Cs, ∑ y ∈ Cs,
          Complex.exp (2 * Real.pi * Complex.I * ((x ^ 3 : ℕ) : ℂ) * (θ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((y ^ 3 : ℕ) : ℂ) * (θ : ℂ)) := by
      dsimp only [C]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => Finset.mul_sum _ _ _)
    rw [hC2]
    dsimp only [P]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hexpand]
  have hint_exp : ∀ c : ℂ, IntegrableOn (fun θ : ℝ => Complex.exp (c * (θ : ℂ))) (Set.Ioc (0 : ℝ) 1) :=
    fun c => (continuous_exp_linear c).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_finsetSum _ (fun p _ =>
    integrable_finsetSum _ (fun x _ =>
      integrable_finsetSum _ (fun y _ => hint_exp _)))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [integral_finsetSum _ (fun x _ =>
    integrable_finsetSum _ (fun y _ => hint_exp _))]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [integral_finsetSum _ (fun y _ => hint_exp _)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [integral_exp_int_eq (((p + x ^ 3 + y ^ 3 : ℕ) : ℤ) - (n : ℤ))]
  have hiff : ((((p + x ^ 3 + y ^ 3 : ℕ) : ℤ) - (n : ℤ)) = 0) ↔ (p + x ^ 3 + y ^ 3 = n) := by
    omega
  simp only [hiff]

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_prime_plus_two_positive_cubes.main := by
  intro h1 h2 h3 n hn
  by_cases hsmall : n < 10 ^ 16
  · exact h1 n hn hsmall
  · have hlarge : 10 ^ 16 ≤ n := by omega
    let Ps : Finset ℕ := (Finset.Icc 3 n).filter Nat.Prime
    let Cs : Finset ℕ := (Finset.Icc 1 n).filter (fun x => x ^ 3 ≤ n)
    let P (θ : ℝ) : ℂ :=
      ∑ p ∈ Ps, Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (θ : ℂ))
    let C (θ : ℝ) : ℂ :=
      ∑ x ∈ Cs, Complex.exp (2 * Real.pi * Complex.I * ((x ^ 3 : ℕ) : ℂ) * (θ : ℂ))
    let f (θ : ℝ) : ℂ :=
      P θ * C θ ^ 2 * Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)))
    let M : Set ℝ :=
      {θ ∈ Set.Ioc (0 : ℝ) 1 |
        ∃ q ∈ Finset.Icc 1 (Nat.floor ((Real.log (n : ℝ)) ^ 4)),
        ∃ a ∈ Finset.Icc 0 q, Nat.Coprime a q ∧
          |θ - (a : ℝ) / (q : ℝ)| ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)}
    have hMsub : M ⊆ Set.Ioc (0 : ℝ) 1 := fun _ h => h.1
    have hMmeas : MeasurableSet M := measurableSet_majorArcs _ _
    have hf_cont : Continuous f := by
      have hP : Continuous P := continuous_finsetSum _ (fun p _ => continuous_exp_linear _)
      have hC : Continuous C := continuous_finsetSum _ (fun x _ => continuous_exp_linear _)
      have hE : Continuous (fun θ : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)))) := by
        simpa [neg_mul] using continuous_exp_linear (-(2 * Real.pi * Complex.I * (n : ℂ)))
      exact (hP.mul (hC.pow 2)).mul hE
    have hf_int : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
      hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hsplit : ∫ θ in Set.Ioc (0 : ℝ) 1, f θ =
        (∫ θ in M, f θ) + (∫ θ in Set.Ioc (0 : ℝ) 1 \ M, f θ) := by
      have hunion : M ∪ (Set.Ioc (0 : ℝ) 1 \ M) = Set.Ioc (0 : ℝ) 1 := Set.union_sdiff_cancel hMsub
      conv_lhs => rw [← hunion]
      exact setIntegral_union disjoint_sdiff_self_right (measurableSet_Ioc.diff hMmeas)
        (hf_int.mono_set hMsub) (hf_int.mono_set Set.sdiff_subset)
    have hmaj := h2 n hlarge
    have hmin := h3 n hlarge
    change (1 / 10 : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
      (∫ θ in M, f θ).re at hmaj
    change -((1 / 10 : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))) <
      (∫ θ in Set.Ioc (0 : ℝ) 1 \ M, f θ).re at hmin
    have hpos : (0 : ℝ) < (∫ θ in Set.Ioc (0 : ℝ) 1, f θ).re := by
      rw [hsplit, Complex.add_re]
      linarith
    have hcount := circle_method_integral_eq n
    change ∫ θ in Set.Ioc (0 : ℝ) 1, f θ =
      ∑ p ∈ Ps, ∑ x ∈ Cs, ∑ y ∈ Cs, if p + x ^ 3 + y ^ 3 = n then (1 : ℂ) else 0 at hcount
    rw [hcount] at hpos
    by_contra hno
    push Not at hno
    have hzero : ∑ p ∈ Ps, ∑ x ∈ Cs, ∑ y ∈ Cs,
        (if p + x ^ 3 + y ^ 3 = n then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun p hp => Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (fun y hy => ?_)))
      have hpI := Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1
      have hpP : p.Prime := (Finset.mem_filter.1 hp).2
      have hpOdd : Odd p := hpP.odd_of_ne_two (by omega)
      have hxI := Finset.mem_Icc.1 (Finset.mem_filter.1 hx).1
      have hyI := Finset.mem_Icc.1 (Finset.mem_filter.1 hy).1
      have hne : p + x ^ 3 + y ^ 3 ≠ n := fun heq =>
        hno p x y hpP hpOdd (by omega) (by omega) heq.symm
      rw [if_neg hne]
    rw [hzero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

end OMA.R_prime_plus_two_positive_cubes_R1
