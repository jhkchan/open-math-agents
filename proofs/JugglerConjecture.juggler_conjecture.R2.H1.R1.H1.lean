import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R1

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1.H1 := by
  unfold OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1.H1
  intro h n hn ht
  obtain ⟨B, hB⟩ := h n hn
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 ht (B + 1))
  obtain ⟨k, hk, hkB⟩ := hB K
  have hk2 := hK k hk
  omega
