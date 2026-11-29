import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1
-- Credit: @jhkchan
-- H1 := ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → p ≤ 2 * i → p ^ 1 ≤ 2 * (n % p ^ 1)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
-- p ∣ n - i with i < p gives n % p = i, and p ≤ 2 * i is the claim.
  intro n p i hip hin hdvd hp2
  rw [pow_one]
  have hmod : n % p = i := by
    obtain ⟨c, hc⟩ := hdvd
    have hn : n = i + p * c := by omega
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
  omega

