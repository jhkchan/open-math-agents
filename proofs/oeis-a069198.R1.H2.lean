import OMAReductions.R_oeis_a069198_R1

open OMA.S_oeis_a069198

theorem OMA.a069198_step_ge (s : ℕ) : s ≤ 3 * step s := by
  unfold step
  split_ifs <;> omega

theorem OMA.a069198_a_succ3 (n : ℕ) : a (n + 3) = step (a (n + 2) + a (n + 1)) := rfl

theorem OMA.solution : OMA.R_oeis_a069198_R1.H2 := by
  intro n
  rw [OMA.a069198_a_succ3 n]
  have h := OMA.a069198_step_ge (a (n + 2) + a (n + 1))
  omega
