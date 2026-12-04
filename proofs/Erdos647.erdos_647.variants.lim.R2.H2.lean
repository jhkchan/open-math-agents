import OMAReductions.R_Erdos647_erdos_647_variants_lim_R2

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_lim_R2.H2 := by
  unfold OMA.R_Erdos647_erdos_647_variants_lim_R2.H2
  intro h
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := h M
  exact Filter.eventually_atTop.2 ⟨N, fun n hn => hN n hn⟩
