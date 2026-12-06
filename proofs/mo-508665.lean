import OMAStatements.S_mo_508665

open OMA.S_mo_508665

private def N (z : F) : ZMod 3 := z.1 ^ 2 + z.2 ^ 2

theorem OMA.solution : type_of% @OMA.S_mo_508665.main := by
  have u : ∀ x, m e x = x := fun _ => by ext <;> simp [m, e, f, t]
  have z0 : ∀ x, m 0 x = 0 := fun _ => by ext <;> simp [m, f, t]
  have d0 : ∀ x y z, m x (y + z) = m x y + m x z := fun _ _ _ => by ext <;> simp [m, f, t] <;> ring
  have hN : ∀ z, N z = 0 → z = 0 := by decide
  have hZ : ∀ a b c d : ZMod 3, a * c = 2 * (b * d) → a * d = b * c →
      (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) := by decide
  let d : K := (0, (1, 0))
  let A : Matrix (Fin 2) (Fin 2) K := !![e, d; 0, e]
  let B : Matrix (Fin 2) (Fin 2) K := !![e, 0; d, e]
  refine ⟨⟨by decide, u, fun _ _ => by ext <;> simp [m, f, t] <;> ring, d0, fun x hx => ?_⟩,
    A, B, ?_, ?_, ?_⟩
  · refine Finite.injective_iff_bijective.1 fun y z h => sub_eq_zero.1 ?_
    set w := y - z
    have hm : m x w = 0 := add_right_cancel (by rw [← d0, sub_add_cancel, h, zero_add])
    have h1 : N x.1 * N w.1 = 2 * (N x.2 * N w.2) := by
      have := congrArg N (eq_neg_of_add_eq_zero_left (congrArg Prod.fst hm))
      simp [N, f, t] at this ⊢; linear_combination this
    have h2 : N x.1 * N w.2 = N x.2 * N w.1 := by
      have := congrArg N (eq_neg_of_add_eq_zero_left (congrArg Prod.snd hm))
      simp [N, f] at this ⊢; linear_combination this
    rcases hZ _ _ _ _ h1 h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact (hx (Prod.ext (hN _ a) (hN _ b))).elim
    · exact Prod.ext (hN _ a) (hN _ b)
  · exact Function.bijective_iff_has_inverse.2 ⟨fun v => ![v 0 - m d (v 1), v 1],
      by constructor <;> intro v <;> funext i <;> fin_cases i <;>
        simp [act, A, Fin.sum_univ_two, u, z0]⟩
  · exact Function.bijective_iff_has_inverse.2 ⟨fun v => ![v 0, v 1 - m d (v 0)],
      by constructor <;> intro v <;> funext i <;> fin_cases i <;>
        simp [act, B, Fin.sum_univ_two, u, z0]⟩
  · intro h
    have h0 : act m (prodM m A B) ![(0, (1, 2)), ((0, 1), 0)] = act m (prodM m A B) 0 := by
      funext i; fin_cases i <;> decide
    exact (by decide : (((0, 1), 0) : K) ≠ 0) (congrFun (h.1 h0) 1)
