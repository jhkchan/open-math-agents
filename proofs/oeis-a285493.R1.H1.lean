import OMAReductions.R_oeis_a285493_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a285493_R1.H1 := by
  intro a ha
  refine ⟨fun n hn => (ha n (Nat.succ_le_of_lt hn)).1, ?_⟩
  intro n hn m hm h
  simp only [Set.mem_setOf_eq] at hn hm
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt hn
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt hm
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact absurd h ((ha m hm1).2.1 n hn1 hlt)
  · exact heq
  · exact absurd h.symm ((ha n hn1).2.1 m hm1 hgt)
