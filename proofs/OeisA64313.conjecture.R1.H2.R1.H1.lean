import OMAReductions.R_OeisA64313_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA64313_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hn25 : (25 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith
  set x : ℝ := (n : ℝ) ^ 2 / (4 * Real.pi) - Real.pi / 12 with hxdef
  have hc : (n : ℝ) ^ 2 / (4 * Real.pi) * (4 * Real.pi) = (n : ℝ) ^ 2 :=
    div_mul_cancel₀ _ (by positivity)
  have e : 12 * Real.pi * x = 3 * (n : ℝ) ^ 2 - Real.pi ^ 2 := by
    rw [hxdef]
    linear_combination 3 * hc
  have h12 : (0 : ℝ) < 12 * Real.pi := by linarith
  have hx0 : 0 ≤ x := by
    by_contra hneg
    push_neg at hneg
    have h1 : 12 * Real.pi * x < 0 := mul_neg_of_pos_of_neg h12 hneg
    nlinarith
  have hfl : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = ⌊x⌋ := ⟨⌊x⌋.toNat, Int.toNat_of_nonneg hfl⟩
  have hkx : (k : ℝ) ≤ x := by
    have h1 := Int.floor_le x
    rw [← hk] at h1
    exact_mod_cast h1
  have hfr : Int.fract x = x - k := by
    rw [← Int.self_sub_floor, ← hk, Int.cast_natCast]
  have hk2 : 12 * Real.pi * (k : ℝ) + Real.pi ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
    have h1 : 12 * Real.pi * (k : ℝ) ≤ 12 * Real.pi * x :=
      mul_le_mul_of_nonneg_left hkx h12.le
    linarith
  have key := h n k hn hk2
  rw [hfr, div_le_iff₀ hn2]
  have e2 : 12 * Real.pi * ((x - k) * (n : ℝ) ^ 2) =
      (3 * (n : ℝ) ^ 2 - Real.pi ^ 2 - 12 * Real.pi * k) * (n : ℝ) ^ 2 := by
    have h1 : 12 * Real.pi * ((x - k) * (n : ℝ) ^ 2) =
        (12 * Real.pi * x - 12 * Real.pi * k) * (n : ℝ) ^ 2 := by ring
    rw [h1, e]
  have h3 : 12 * Real.pi * (181 / 1000) ≤ 12 * Real.pi * ((x - k) * (n : ℝ) ^ 2) := by
    rw [e2]
    nlinarith [key]
  exact le_of_mul_le_mul_left h3 h12
