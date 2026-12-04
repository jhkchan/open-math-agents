import OMAReductions.R_oeis_a158361_R1

theorem OMA.solution : OMA.R_oeis_a158361_R1.H2 := by
  intro q hq
  by_cases h17 : q = 17
  · subst h17
    refine ⟨2, ?_, ?_⟩
    · norm_num
    · norm_num
  · refine ⟨1, ?_, ?_⟩
    · intro h
      have h1 : q ∣ 1 := by exact_mod_cast h
      exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
    · intro h
      have h' : (q : ℤ) ∣ ((17 : ℕ) : ℤ) := by
        have e : ((1 : ℕ) : ℤ) ^ 4 + 16 = ((17 : ℕ) : ℤ) := by norm_num
        rw [e] at h
        exact h
      have h2 : q ∣ 17 := Int.natCast_dvd_natCast.mp h'
      exact h17 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2)
