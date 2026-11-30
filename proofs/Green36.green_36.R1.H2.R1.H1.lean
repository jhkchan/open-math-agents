import OMAReductions.R_Green36_green_36_R1_H2_R1

lemma green36_r1h2r1_aux_pow (y e : ℝ) (hy : 0 ≤ y) (d m : ℕ)
    (he : e * (d : ℝ) = (m : ℝ)) : (y ^ e) ^ d = y ^ m := by
  rw [← Real.rpow_natCast (y ^ e) d, ← Real.rpow_mul hy, he, Real.rpow_natCast]

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro h d N hd
  obtain ⟨n, hN, hn, H, i1, i2, A, B, h1, h2, hP⟩ := h d N hd
  have hdpos : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    exact ne_of_gt this
  have hd0 : d ≠ 0 := by omega
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨n, hN, hn, H, i1, i2, A, B, ?_, ?_, hP⟩
  · have e1 : (2 + (1 : ℝ) / (d : ℝ)) * (d : ℝ) = ((2 * d + 1 : ℕ) : ℝ) := by
      rw [add_mul, one_div_mul_cancel hdpos]
      push_cast
      all_goals ring
    have key : ((n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ (2 * d + 1) :=
      green36_r1h2r1_aux_pow (n : ℝ) (2 + (1 : ℝ) / (d : ℝ)) hn0 d (2 * d + 1) e1
    have h1' : ((Nat.card H : ℕ) : ℝ) ^ d ≤ (n : ℝ) ^ (2 * d + 1) := by exact_mod_cast h1
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg hn0 _) hd0).mp
      (h1'.trans_eq key.symm)
  · intro i
    have e2 : (2 - (1 : ℝ) / (d : ℝ)) * (d : ℝ) = ((2 * d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), sub_mul, one_div_mul_cancel hdpos]
      push_cast
      all_goals ring
    have key : ((n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ))) ^ d = (n : ℝ) ^ (2 * d - 1) :=
      green36_r1h2r1_aux_pow (n : ℝ) (2 - (1 : ℝ) / (d : ℝ)) hn0 d (2 * d - 1) e2
    have h2' : (n : ℝ) ^ (2 * d - 1) ≤ (((A i).card : ℝ) * ((B i).card : ℝ)) ^ d := by
      exact_mod_cast h2 i
    have hab : (0 : ℝ) ≤ ((A i).card : ℝ) * ((B i).card : ℝ) := by positivity
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hn0 _) hab hd0).mp
      (key.trans_le h2')
