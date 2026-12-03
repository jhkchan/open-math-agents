import OMAReductions.R_oeis_a253647_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

theorem OMA.solution : OMA.R_oeis_a253647_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ := hn
  have h1 : (5 * m) ^ 4 = 625 * m ^ 4 := by ring
  have h2 : m ^ 4 % 16 = 0 ∨ m ^ 4 % 16 = 1 := by
    rw [Nat.pow_mod]
    have hlt := Nat.mod_lt m (show 16 > 0 by norm_num)
    generalize m % 16 = r at *
    interval_cases r <;> norm_num
  rw [h1]
  generalize m ^ 4 = t at *
  omega
