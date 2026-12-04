import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1.H1
  intro h q hq hS
  exfalso
  unfold SternPrime.IsSternPrime SternPrime.HasPrimePlusTwiceSquare at hS
  obtain ⟨hqp, hns⟩ := hS
  obtain ⟨b, hb1, hb2, hp⟩ := h q hq hqp
  exact hns ⟨q - 2 * b ^ 2, b, hp, hb1, by omega⟩
