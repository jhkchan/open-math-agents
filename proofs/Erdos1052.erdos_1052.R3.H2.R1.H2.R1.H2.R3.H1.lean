import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R3
-- Credit: @jhkchan
-- H1 := ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

-- gcd (1 + x) x = gcd 1 x = 1 with x = p ^ e.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3.H1 :=
  fun _ _ => Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)

