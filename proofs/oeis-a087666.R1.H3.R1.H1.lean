import OMAReductions.R_oeis_a087666_R1_H3_R1

open OMA.S_oeis_a087666

theorem OMA.solution : OMA.R_oeis_a087666_R1_H3_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt (C : ℝ) + 1, by positivity, fun n hn => ?_⟩
  have h := hC n hn
  have h' := (Int.cast_le (R := ℝ)).mpr h
  push_cast at h'
  have habs : |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)|
      ≤ Real.sqrt (C : ℝ) * Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h'
  have hs : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  calc |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)|
      ≤ Real.sqrt (C : ℝ) * Real.sqrt (n : ℝ) := habs
    _ ≤ (Real.sqrt (C : ℝ) + 1) * Real.sqrt (n : ℝ) := by nlinarith
