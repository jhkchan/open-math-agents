import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R1

open Filter Topology

theorem OMA_goldfeld_two_le_density_aux (f : ℕ → ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → k * f H ≤ H) :
    Tendsto (fun H : ℕ => (f H : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨H₀, hH₀⟩ := h (k + 1) (by omega)
  refine ⟨max H₀ 1, fun H hH => ?_⟩
  have hH0 : H₀ ≤ H := le_trans (le_max_left _ _) hH
  have hH1 : 1 ≤ H := le_trans (le_max_right _ _) hH
  have hb : ((k : ℝ) + 1) * (f H : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH₀ H hH0
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  show dist ((f H : ℝ) / (H : ℝ)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hHpos]
  have hle : (f H : ℝ) ≤ (H : ℝ) * (1 / ((k : ℝ) + 1)) := by
    rw [mul_one_div, le_div_iff₀ hk1]
    linarith
  calc (f H : ℝ) ≤ (H : ℝ) * (1 / ((k : ℝ) + 1)) := hle
    _ < (H : ℝ) * ε := mul_lt_mul_of_pos_left hk hHpos
    _ = ε * (H : ℝ) := mul_comm _ _

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H2_R1.H1 := by
  intro h E
  exact OMA_goldfeld_two_le_density_aux
    (fun H => {d : ℤ | -(H : ℤ) ≤ d ∧ d < 0 ∧ 2 ≤ E.twistRank d}.ncard) (h E)
