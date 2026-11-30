import OMAReductions.R_Green21_green_21_R1_H2_R1

open Green21

theorem OMA.solution : OMA.R_Green21_green_21_R1_H2_R1.H1 := by
  unfold OMA.R_Green21_green_21_R1_H2_R1.H1
  intro hBex
  obtain ⟨B, hB⟩ := hBex
  refine ⟨fun k => max (B k) 1, fun k a hk ha => ?_⟩
  have hsub : ∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, a i ≠ 0 :=
    fun I hI hs => ha ⟨I, hI, hs⟩
  have hU : ∑ i, a i ≠ 0 := hsub Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_cases hmix : (∃ i, 0 < a i) ∧ (∃ j, a j < 0)
  · obtain ⟨col, hcol⟩ := hB k a hk hsub hmix.1 hmix.2
    have hmem : B k ∈ {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
        (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0} := ⟨col, hcol⟩
    unfold minColours
    exact le_trans (Nat.sInf_le hmem) (le_max_left _ _)
  · have hmem : 1 ∈ {r | ∃ col : ℕ → Fin r, ∀ x : Fin k → ℕ, (∀ i, 0 < x i) →
        (∀ i j, col (x i) = col (x j)) → ∑ i, a i * (x i : ℤ) ≠ 0} := by
      refine ⟨fun _ => 0, fun x hx _ => ?_⟩
      rcases not_and_or.mp hmix with h | h
      · push_neg at h
        have hneg : ∑ i, a i < 0 := lt_of_le_of_ne (Finset.sum_nonpos fun i _ => h i) hU
        have hle : ∑ i, a i * (x i : ℤ) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => by
          have hxi := hx i
          have h1 : (1 : ℤ) ≤ (x i : ℤ) := by omega
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr (h i))]
        intro h0
        linarith
      · push_neg at h
        have hpos : 0 < ∑ i, a i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => h i) hU.symm
        have hle : ∑ i, a i ≤ ∑ i, a i * (x i : ℤ) := Finset.sum_le_sum fun i _ => by
          have hxi := hx i
          have h1 : (1 : ℤ) ≤ (x i : ℤ) := by omega
          nlinarith [mul_nonneg (sub_nonneg.mpr h1) (h i)]
        intro h0
        linarith
    unfold minColours
    exact le_trans (Nat.sInf_le hmem) (le_max_right _ _)
