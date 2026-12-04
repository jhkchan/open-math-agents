import OMAReductions.R_oeis_a259260_R1

open OMA.S_oeis_a259260

theorem OMA.solution : OMA.R_oeis_a259260_R1.H1 := by
  intro n
  have e : a (n + 2) = sInf {m : ℕ | 0 < m ∧ m ∉ pre n ∧
      ∃ s : ℕ, (pre n).getLastD 0 + m = 2 * s ^ 2} := by
    show (pre n ++ [_]).getLastD 0 = _
    rw [List.getLastD_concat]
  obtain ⟨s, hsdef⟩ : ∃ s, s = (pre n).getLastD 0 + (pre n).sum + 1 := ⟨_, rfl⟩
  have hs : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hne : 2 * s ^ 2 - (pre n).getLastD 0 ∈ {m : ℕ | 0 < m ∧ m ∉ pre n ∧
      ∃ t : ℕ, (pre n).getLastD 0 + m = 2 * t ^ 2} := by
    rw [Set.mem_setOf_eq]
    refine ⟨by omega, fun h => ?_, ⟨s, by omega⟩⟩
    have := List.le_sum_of_mem h
    omega
  have hm := Nat.sInf_mem ⟨_, hne⟩
  rw [e]
  exact ⟨hm.1, hm.2.1⟩
