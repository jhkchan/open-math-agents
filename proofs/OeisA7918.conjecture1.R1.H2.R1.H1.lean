import OMAReductions.R_OeisA7918_conjecture1_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA7918_conjecture1_R1_H2_R1.H1 := by
  intro hyp n hn
  unfold OeisA7918.isApOfNPrimes
  by_cases h6 : 6 ≤ n
  · obtain ⟨m, hm, hp⟩ := hyp n h6
    exact ⟨30 * m, by omega, hp⟩
  · have hlt : n < 6 := by omega
    have h4 : OeisA7918.a 4 = 5 := by
      dsimp [OeisA7918.a]
      have h : IsLeast {p : ℕ | p.Prime ∧ 4 ≤ p} 5 := by
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        rintro p ⟨hp, hp4⟩
        by_contra hc
        have hp4' : p = 4 := by omega
        subst hp4'
        norm_num at hp
      exact h.csInf_eq
    have h5 : OeisA7918.a 5 = 5 := by
      dsimp [OeisA7918.a]
      have h : IsLeast {p : ℕ | p.Prime ∧ 5 ≤ p} 5 :=
        ⟨⟨by norm_num, le_rfl⟩, fun p hp => hp.2⟩
      exact h.csInf_eq
    interval_cases n
    · rw [OeisA7918.a_1]
      exact ⟨1, by norm_num, fun k hk => by interval_cases k <;> norm_num⟩
    · rw [OeisA7918.a_2]
      exact ⟨1, by norm_num, fun k hk => by interval_cases k <;> norm_num⟩
    · rw [OeisA7918.a_3]
      exact ⟨2, by norm_num, fun k hk => by interval_cases k <;> norm_num⟩
    · rw [h4]
      exact ⟨6, by norm_num, fun k hk => by interval_cases k <;> norm_num⟩
    · rw [h5]
      exact ⟨6, by norm_num, fun k hk => by interval_cases k <;> norm_num⟩
