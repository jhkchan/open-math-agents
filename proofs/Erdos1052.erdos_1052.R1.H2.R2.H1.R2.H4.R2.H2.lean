import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R2
-- Credit: @jhkchan
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)     let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)     1 ≤ padicValNat 2 n →     ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *       (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *       (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →     (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧     (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 ∧     ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p

-- Only algebra is needed: with x = (2 ^ a)⁻¹ > 0, A = ∏ over R ≥ 1 and B = ∏ over S > 0,
-- (1 + x) * A * B = 2 forces A * B < 2, then B ≤ A * B < 2, and B = ∏ (1 + p) / ∏ p.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2.H2 := by
  intro n _ S R _ h
  have hS : ∀ p ∈ S, 0 < p := fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hx : 0 < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hA1 : 1 ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) := by
    calc (1 : ℚ) = ∏ q ∈ R, (1 : ℚ) := Finset.prod_const_one.symm
      _ ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun q _ => by
          have : 0 ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
          linarith)
  have hB : 0 < ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := Finset.prod_pos (fun p _ => by positivity)
  have hAB : 0 < (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) :=
    mul_pos (lt_of_lt_of_le zero_lt_one hA1) hB
  have h1 : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    nlinarith [mul_pos hx hAB]
  have h2 : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 :=
    lt_of_le_of_lt (le_mul_of_one_le_left hB.le hA1) h1
  refine ⟨h1, h2, ?_⟩
  have hBeq : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have : (p : ℚ) ≠ 0 := by exact_mod_cast (hS p hp).ne'
    push_cast
    field_simp
    ring
  have hP : 0 < ∏ p ∈ S, (p : ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast hS p hp)
  rw [hBeq, div_lt_iff₀ hP] at h2
  have h3 : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    push_cast at h2 ⊢
    linarith
  exact Nat.cast_lt.mp h3
