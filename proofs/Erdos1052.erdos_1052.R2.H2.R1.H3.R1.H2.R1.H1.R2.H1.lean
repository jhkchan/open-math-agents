import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R1_H1_R2.H1 := by
  intro p e
  apply Nat.coprime_add_self_left.mpr
  first
    | exact Nat.coprime_one_left _
    | simp [Nat.Coprime]
