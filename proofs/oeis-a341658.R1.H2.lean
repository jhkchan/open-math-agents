import OMAReductions.R_oeis_a341658_R1

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a341658_R1.H2 := by
  intro h
  exfalso
  obtain ⟨-, h1, -, -⟩ := h
  have h168 : (13 ^ 2 - 1 : ℕ) = 168 := by norm_num
  rw [h168] at h1
  first
    | (have hc : (Nat.divisors 168).card = 16 := (by decide); omega)
    | (revert h1; decide)
    | (simp [Nat.divisors_ofNat] at h1)
    | (norm_num [Nat.divisors_ofNat] at h1)
