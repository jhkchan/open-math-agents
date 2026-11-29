import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R1.H3.R1
-- Credit: @jhkchan
-- H1 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →     P.card ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1.H1 := by
-- Each 1 + p ^ e with p odd is even, so each term of the sum is at least 1.
  intro P e hP
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro p hp
  have hodd : Odd p := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have heven : 2 ∣ 1 + p ^ e p := (odd_one.add_odd hodd.pow).two_dvd
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven

