import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro V _ _ G _ v
  have h : G.neighborSet v = (((Finset.univ : Finset V).filter (G.Adj v)) : Set V) := by
    ext u
    simp [SimpleGraph.mem_neighborSet]
  rw [h, Set.ncard_coe_finset]
