import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1.H1 := by
  rintro ⟨m, X, hm, h⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), one_div_pos.mpr hmpos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop X] with x hx
  have key : (1 / (m : ℝ)) * Real.log (x : ℝ) = Real.log (x : ℝ) / (m : ℝ) := by ring
  have hx' := h x hx
  dsimp only at hx' ⊢
  rw [key]
  exact hx'
