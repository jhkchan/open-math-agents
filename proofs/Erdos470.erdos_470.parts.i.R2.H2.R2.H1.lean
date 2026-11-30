import OMAReductions.R_Erdos470_erdos_470_parts_i_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2.H1 := by
  intro n M E hnM S hS hsum d hd
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · have h1 : d ≤ ∑ x ∈ S, x :=
      Finset.single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hd
    rw [hsum] at h1
    omega
  · exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors (hS hd)) hnM
