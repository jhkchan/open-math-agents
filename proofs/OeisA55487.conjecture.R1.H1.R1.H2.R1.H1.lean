import OMAReductions.R_OeisA55487_conjecture_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA55487_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h n hn hnp
  have hnp' : ¬ (n.factorial + 1).Prime := hnp
  obtain ⟨a, _, hdvd, _, hx, hy⟩ := h n (by omega) hnp'
  exact ⟨2 * a, n.factorial / (2 * a), (Nat.mul_div_cancel' hdvd).symm, hx, hy⟩
