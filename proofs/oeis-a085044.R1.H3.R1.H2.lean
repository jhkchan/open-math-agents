import OMAReductions.R_oeis_a085044_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a085044_R1_H3_R1.H2 := by
  intro d c m hd hc hdc h
  rw [← add_mul, Nat.Coprime.card_divisors_mul hd, Nat.Coprime.card_divisors_mul hc,
    Nat.Coprime.card_divisors_mul hdc, ← add_mul, h]
