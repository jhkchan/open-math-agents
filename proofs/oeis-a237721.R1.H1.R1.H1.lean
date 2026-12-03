import OMAReductions.R_oeis_a237721_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a237721_R1_H1_R1.H1 := by
  intro h z hz
  have hz0 : (0 : ℝ) ≤ z := by norm_num at hz; linarith
  have h1 := h z hz
  have hpi := Real.pi_pos
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have e1 : (|Chebyshev.psi z - z| * (8 * Real.pi)) ^ 2
      = 64 * Real.pi ^ 2 * (Chebyshev.psi z - z) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  have e2 : (Real.sqrt z * (Real.log z) ^ 2) ^ 2 = z * (Real.log z) ^ 4 := by
    rw [mul_pow, Real.sq_sqrt hz0]; ring
  rw [e1, e2]
  exact h1
