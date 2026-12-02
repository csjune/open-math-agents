import OMAStatements.S_oeis_a090597
import Mathlib

open OMA.S_oeis_a090597

theorem OMA.solution : type_of% @OMA.S_oeis_a090597.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  rw [show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega,
    show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega,
    show m + 10 - 7 = m + 3 by omega]
  rw [a]
