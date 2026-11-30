import OMAReductions.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1

theorem OMA.secondKindTerm_six_closed (m i : ℕ) :
    CunninghamChain.secondKindTerm (6 * m + 1) i = 6 * 2 ^ i * m + 1 := by
  induction i with
  | zero => simp [CunninghamChain.secondKindTerm]
  | succ i ih =>
    show 2 * CunninghamChain.secondKindTerm (6 * m + 1) i - 1 = 6 * 2 ^ (i + 1) * m + 1
    rw [ih]
    have h : 2 * (6 * 2 ^ i * m + 1) = 6 * 2 ^ (i + 1) * m + 2 := by ring
    omega

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_secondKind_chains_R1_H2_R1.H1 := by
  intro h k hk
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m, hm, hp, hn⟩ := h k hk a
  refine ⟨6 * m + 1, ?_, by omega⟩
  show CunninghamChain.IsSecondKindChainOfLength (6 * m + 1) k
  refine ⟨by omega, fun i hi => ?_, ?_⟩
  · rw [OMA.secondKindTerm_six_closed]
    exact hp i hi
  · rw [OMA.secondKindTerm_six_closed]
    exact hn
