import OMAReductions.R_OeisA2_density_one_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, hB⟩ := h (n + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max B 1, fun b hb => ?_⟩
  have hbB : B ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : 1 ≤ b := le_trans (le_max_right _ _) hb
  have key := hB b hbB
  have e1 : ({x : ℕ | OeisA2.a x = 1} ∩ Set.univ ∩ Set.Iio b : Set ℕ) =
      ↑((Finset.range b).filter (fun x => OeisA2.a x = 1)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_univ, Set.mem_Iio,
      Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] <;> tauto
  have e2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
    ext x
    simp
  simp only [Set.partialDensity]
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range]
  set c := ((Finset.range b).filter (fun x => OeisA2.a x = 1)).card with hc
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  have keyR : 2 * ((n : ℝ) + 1) * (c : ℝ) ≤ ((n : ℝ) + 1 + 2) * (b : ℝ) := by
    exact_mod_cast key
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε' : 1 < ε * ((n : ℝ) + 1) := by
    rwa [div_lt_iff₀ hpos] at hn
  have h4 : (b : ℝ) ≤ ε * ((n : ℝ) + 1) * (b : ℝ) :=
    le_mul_of_one_le_left hbpos.le hε'.le
  rw [div_le_iff₀ hbpos]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 * ((n : ℝ) + 1) by positivity)
  nlinarith [keyR, h4]
