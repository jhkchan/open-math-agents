import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1.H1 := by
  unfold OMA.R_Green64_green_64_variants_p_sub_one_R1_H1_R1.H1
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  rcases h (a + 1) with ⟨q, hN, h3, hq, h2q⟩ | ⟨q, r, hN, h3, hqr, hq, hr, h2⟩
  · refine ⟨q, ?_, by omega⟩
    rw [Set.mem_setOf_eq]
    have e : Ω q = 1 := cardFactors_apply_prime hq
    refine ⟨hq.odd_of_ne_two (by omega), h2q, ?_⟩
    omega
  · refine ⟨q * r, ?_, by omega⟩
    rw [Set.mem_setOf_eq]
    have e : Ω (q * r) = Ω q + Ω r := cardFactors_mul hq.ne_zero hr.ne_zero
    have e1 : Ω q = 1 := cardFactors_apply_prime hq
    have e2 : Ω r = 1 := cardFactors_apply_prime hr
    refine ⟨(hq.odd_of_ne_two (by omega)).mul (hr.odd_of_ne_two (by omega)), h2, ?_⟩
    omega
