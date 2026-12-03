import OMAReductions.R_Bugeaud07_problem_10_7_R1

theorem OMA.solution : OMA.R_Bugeaud07_problem_10_7_R1.H2 := by
  intro h ε hε M
  obtain ⟨α, hαM, hαnp, c, hc⟩ := h (ε / 2) (by linarith) (max M 1)
  refine ⟨α, ?_, hαnp, c, ?_⟩
  · exact lt_of_le_of_lt (le_max_left M 1) hαM
  · intro n hn
    have hlo := (hc n hn).1
    have hhi := (hc n hn).2
    refine ⟨hlo, ?_⟩
    have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right M 1) (le_of_lt hαM))
    have hdiv : (ε / 2) / (2 * α) ≤ ε / α := by
      rw [show (ε / 2) / (2 * α) = (ε / α) / 4 by ring]
      have hnonneg : 0 ≤ ε / α := div_nonneg (le_of_lt hε) (le_of_lt hαpos)
      linarith
    linarith
