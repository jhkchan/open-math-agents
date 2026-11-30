import OMAReductions.R_oeis_a007531_R1

open Nat

theorem OMA.solution : OMA.R_oeis_a007531_R1.H1 := by
  unfold OMA.R_oeis_a007531_R1.H1
  intro n k hk h
  have hf : k ! ≤ 720 := by
    calc k ! ≤ 6 ! := Nat.factorial_le hk
      _ = 720 := by norm_num [Nat.factorial]
  have hn : n ≤ 9 := by
    by_contra hc
    have h10 : 10 ≤ n := by omega
    have h4 : 100 * n ≤ n ^ 3 := by
      have h2 : 10 * 10 ≤ n * n := Nat.mul_le_mul h10 h10
      calc 100 * n = 10 * 10 * n := by norm_num
        _ ≤ n * n * n := Nat.mul_le_mul_right n h2
        _ = n ^ 3 := by ring
    generalize n ^ 3 = t at h h4
    omega
  interval_cases n <;> interval_cases k <;> simp_all [Nat.factorial]
