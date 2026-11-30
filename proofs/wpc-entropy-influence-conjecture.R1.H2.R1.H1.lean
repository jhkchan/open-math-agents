import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

open OMA.S_wpc_entropy_influence_conjecture

lemma wpcEI_level_singleton {n : ℕ} (S : Finset (Fin n)) (hS : ¬ (1 ≤ S.card ∧ S.card < n)) :
    Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S} := by
  have hle : S.card ≤ n := by
    have h := Finset.card_le_univ S
    rwa [Fintype.card_fin] at h
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hT
      exact (Finset.card_eq_zero.mp (hT.trans h0)).trans (Finset.card_eq_zero.mp h0).symm
    · intro hT
      rw [hT]
  · have hn : S.card = n := by
      by_contra hne
      exact hS ⟨hpos, lt_of_le_of_ne hle hne⟩
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hT
      have h1 : T = Finset.univ :=
        (Finset.card_eq_iff_eq_univ T).mp (by rw [Fintype.card_fin]; omega)
      have h2 : S = Finset.univ :=
        (Finset.card_eq_iff_eq_univ S).mp (by rw [Fintype.card_fin]; omega)
      rw [h1, h2]
    · intro hT
      rw [hT]

lemma wpcEI_term_zero {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n))
    (h : Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card) = {S}) :
    fourier f S ^ 2 *
      Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2) = 0 := by
  rw [h, Finset.sum_singleton]
  by_cases hx : fourier f S ^ 2 = 0
  · rw [hx, zero_mul]
  · rw [div_self hx, Real.log_one, mul_zero]

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨K / Real.log 2, fun n f => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hI : 0 ≤ totalInfluence f := by
    unfold totalInfluence
    exact Finset.sum_nonneg fun S _ => by positivity
  have step1 : ∑ S : Finset (Fin n), fourier f S ^ 2 *
      Real.logb 2 ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
        fourier f T ^ 2) / fourier f S ^ 2)
      = (∑ S : Finset (Fin n), fourier f S ^ 2 *
          Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
            fourier f T ^ 2) / fourier f S ^ 2)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Real.logb, mul_div_assoc]
  have step2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
        fourier f S ^ 2 *
          Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
            fourier f T ^ 2) / fourier f S ^ 2)
      = ∑ S : Finset (Fin n), fourier f S ^ 2 *
          Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
            fourier f T ^ 2) / fourier f S ^ 2) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro S _ hS
    refine wpcEI_term_zero f S (wpcEI_level_singleton S ?_)
    intro h
    exact hS (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
  have step3 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
        fourier f S ^ 2 *
          Real.log ((∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => T.card = S.card),
            fourier f T ^ 2) / fourier f S ^ 2)
      ≤ (K : ℝ) * totalInfluence f := by
    by_cases hn : 2 ≤ n
    · exact hK n hn f
    · have hempty : Finset.univ.filter
          (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S _ h
        obtain ⟨h1, h2⟩ := h
        omega
      rw [hempty, Finset.sum_empty]
      exact mul_nonneg (Nat.cast_nonneg K) hI
  rw [step1, ← step2, div_le_iff₀ hlog2]
  calc _ ≤ (K : ℝ) * totalInfluence f := step3
    _ = (K : ℝ) / Real.log 2 * totalInfluence f * Real.log 2 := by
      rw [mul_right_comm, div_mul_cancel₀ _ hlog2.ne']
