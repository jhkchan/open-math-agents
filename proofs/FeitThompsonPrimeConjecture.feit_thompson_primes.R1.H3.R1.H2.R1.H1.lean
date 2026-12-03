import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H1
  intro h p q hp hq hpq hqp h4 hr
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd with h2 | h2
    · subst h2
      exfalso
      rcases hq.eq_two_or_odd with h3 | h3
      · omega
      · exact hqp h3
    · have := hp.two_le
      omega
  have e1 : (q ^ p - 1) / (q - 1) = ∑ i ∈ Finset.range p, q ^ i :=
    (Nat.geomSum_eq hq.two_le p).symm
  have e2 : (p ^ q - 1) / (p - 1) = ∑ j ∈ Finset.range q, p ^ j :=
    (Nat.geomSum_eq hp.two_le q).symm
  rw [e1] at hr
  rw [e1, e2]
  exact h p q hp3 hp hq hpq hqp h4 hr
