import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2
import Mathlib

-- Step Erdos233.erdos_233.variants.upper_bound_unconditional.R2.H1: hypothesis H1 of reduction Erdos233.erdos_233.variants.upper_bound_unconditional.R2
-- Credit: @csjune

/-!
Bridge from the binary logarithm bound `∑_{n < N} d_n² ≤ C · N · ⌊log₂ N⌋⁴` to `O(N log⁴ N)`.
-/

theorem OMA.solution : OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  rintro ⟨C, N₀, hC⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound ((C : ℝ) / Real.log 2 ^ 4) ?_
  filter_upwards [Filter.eventually_ge_atTop (max N₀ 2)] with N hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpowR
  have hnat_le : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog_le
  have hpow4 : ((Nat.log 2 N : ℝ)) ^ 4 ≤ (Real.log (N : ℝ) / Real.log 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hnat_le 4
  have hCN : ((∑ n ∈ Finset.range N, ((primeGap n : ℝ)) ^ 2)) ≤
      (C : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℝ)) ^ 4 := by
    have hnat : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
        ((C * N * (Nat.log 2 N) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hC N hN0
    push_cast at hnat
    exact hnat
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    (∑ n ∈ Finset.range N, ((primeGap n : ℝ)) ^ 2)
        ≤ (C : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℝ)) ^ 4 := hCN
    _ ≤ (C : ℝ) * (N : ℝ) * (Real.log (N : ℝ) / Real.log 2) ^ 4 :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ = ((C : ℝ) / Real.log 2 ^ 4) * ((N : ℝ) * Real.log (N : ℝ) ^ 4) := by
        rw [div_pow]; ring
