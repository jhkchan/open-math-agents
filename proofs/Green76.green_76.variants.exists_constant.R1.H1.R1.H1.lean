import OMAReductions.R_Green76_green_76_variants_exists_constant_R1_H1_R1

open scoped Finset

theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R1.H1 := by
  rintro ⟨m, k, h⟩
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨(m : ℝ) / ((m : ℝ) + 1), ?_, k, fun A => ?_⟩
  · rw [div_lt_one hpos]
    linarith
  · obtain ⟨A', hA', hH⟩ := h A
    refine ⟨A', ?_, hH⟩
    have h1 : ((m : ℝ) + 1) * (#A' : ℝ) ≤ (m : ℝ) * (#A : ℝ) := by
      exact_mod_cast hA'
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith [h1]
