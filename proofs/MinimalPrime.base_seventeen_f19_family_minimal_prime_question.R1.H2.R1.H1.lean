import OMAReductions.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1

theorem OMA.solution :
    OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1.H1 := by
  unfold OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1.H1
  rintro ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have key : ∀ m : ℕ, 16 * (∑ i ∈ Finset.range m, 17 ^ i) + 1 = 17 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have h := key (6 * t + 3)
  have e : (4105 * 17 ^ (6 * t + 3) - 9) / 16
      = 256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i := by
    omega
  rw [e]
  exact ht
