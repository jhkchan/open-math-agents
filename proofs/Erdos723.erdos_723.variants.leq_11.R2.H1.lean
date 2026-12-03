import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1
  intro n h1 h11
  interval_cases n
  · exact Or.inl ((isPrimePow_nat_iff 2).2 ⟨2, 1, Nat.prime_two, by norm_num, by norm_num⟩)
  · exact Or.inl ((isPrimePow_nat_iff 3).2 ⟨3, 1, Nat.prime_three, by norm_num, by norm_num⟩)
  · exact Or.inl ((isPrimePow_nat_iff 4).2 ⟨2, 2, Nat.prime_two, by norm_num, by norm_num⟩)
  · exact Or.inl ((isPrimePow_nat_iff 5).2 ⟨5, 1, Nat.prime_five, by norm_num, by norm_num⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ((isPrimePow_nat_iff 7).2 ⟨7, 1, by norm_num, by norm_num, by norm_num⟩)
  · exact Or.inl ((isPrimePow_nat_iff 8).2 ⟨2, 3, Nat.prime_two, by norm_num, by norm_num⟩)
  · exact Or.inl ((isPrimePow_nat_iff 9).2 ⟨3, 2, Nat.prime_three, by norm_num, by norm_num⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ((isPrimePow_nat_iff 11).2 ⟨11, 1, by norm_num, by norm_num, by norm_num⟩)
