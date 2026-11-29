import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @jhkchan
-- H1 := ∀ p i r j : ℕ, 2 * i < p → (p ^ (j + 1) ≤ 2 * (p * r + i) ↔ p ^ j ≤ 2 * r)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
-- Multiply through by p: if p ^ j ≤ 2 * r then p ^ (j + 1) ≤ 2 * p * r; if 2 * r + 1 ≤ p ^ j then
-- p ^ (j + 1) ≥ 2 * p * r + p > 2 * p * r + 2 * i.
  intro p i r j hi
  rw [pow_succ]
  constructor
  · intro h
    by_contra hc
    have hc' : 2 * r + 1 ≤ p ^ j := by omega
    have := Nat.mul_le_mul_right p hc'
    nlinarith
  · intro h
    have := Nat.mul_le_mul_right p h
    nlinarith

