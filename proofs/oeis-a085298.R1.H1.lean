import OMAReductions.R_oeis_a085298_R1

theorem OMA.solution : OMA.R_oeis_a085298_R1.H1 := by
  intro p hp hle
  interval_cases p
  all_goals
    first
    | (exfalso
       revert hp
       norm_num
       done)
    | (refine ⟨1, le_rfl, ?_⟩
       norm_num [OMA.S_oeis_a085298.rev10, Nat.ofDigits_cons, List.reverse_cons]
       done)
    | (refine ⟨2, le_of_lt one_lt_two, ?_⟩
       norm_num [OMA.S_oeis_a085298.rev10, Nat.ofDigits_cons, List.reverse_cons]
       done)
    | (refine ⟨1, le_rfl, ?_⟩
       simp [OMA.S_oeis_a085298.rev10, Nat.ofDigits_cons, List.reverse_cons]
       norm_num
       done)
    | (refine ⟨2, le_of_lt one_lt_two, ?_⟩
       simp [OMA.S_oeis_a085298.rev10, Nat.ofDigits_cons, List.reverse_cons]
       norm_num
       done)
