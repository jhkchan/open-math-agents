import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1

/-!
# OeisA130911.conjecture.R1.H2.R1.H1

A `±1` sum over a finset equals `2 * (number of +1 terms) - (number of terms)`.
Since `a 4 = 0`, `a n` is the signed sum over `Finset.Ico 4 n`, so the counting bound
`n ≤ 2 * card + 4` gives `a n ≥ 0`.
-/

namespace OMA.A130911H2R1H1

theorem key (s : Finset ℕ) :
    ∑ i ∈ s, OeisA130911.signWeight (Nat.nth Nat.Prime i) =
      2 * ((s.filter (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card : ℤ)
        - (s.card : ℤ) := by
  have hc : (s.filter (fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card +
      (s.filter (fun i => ¬ (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1)).card = s.card :=
    Finset.card_filter_add_card_filter_not _
  simp only [OeisA130911.signWeight]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  omega

end OMA.A130911H2R1H1

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have h4 : OeisA130911.a 4 = 0 := OeisA130911.a_4
  have hn4 : 4 ≤ n := by omega
  have hsplit : OeisA130911.a n = OeisA130911.a 4 +
      ∑ i ∈ Finset.Ico 4 n, OeisA130911.signWeight (Nat.nth Nat.Prime i) := by
    unfold OeisA130911.a
    exact (Finset.sum_range_add_sum_Ico _ hn4).symm
  rw [hsplit, h4, zero_add, OMA.A130911H2R1H1.key, Nat.card_Ico]
  have h1 := h n hn
  omega
