import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro q t h
  have h1 := h t 2
  have h2 : t ^ 2 ≤ 4 * (q : ℤ) := by nlinarith
  have h3 : (t : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast h2
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have h4 : (2 * Real.sqrt (q : ℝ)) ^ 2 = 4 * (q : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hq]
    norm_num
  apply abs_le_of_sq_le_sq
  · rw [h4]
    exact h3
  · positivity
