import OMAReductions.R_oeis_a098699_R1

namespace OMA.Sol_a098699

open OMA.S_oeis_a098699

theorem key (n x : ℕ) (hn : 0 < n) (hx : arithDeriv x = n) : 0 < a n ∧ a n ≤ x := by
  have hne : ({y : ℕ | arithDeriv y = n}).Nonempty := ⟨x, hx⟩
  have hmem : arithDeriv (a n) = n := Nat.sInf_mem hne
  have hle : a n ≤ x := Nat.sInf_le (show x ∈ {y : ℕ | arithDeriv y = n} from hx)
  refine ⟨?_, hle⟩
  rcases Nat.eq_zero_or_pos (a n) with h0 | h0
  · exfalso
    rw [h0] at hmem
    unfold arithDeriv at hmem
    rw [if_pos (rfl : (0 : ℕ) = 0)] at hmem
    omega
  · exact h0

theorem ad_sq (p : ℕ) (hp : p.Prime) : arithDeriv (p ^ 2) = 2 * p := by
  have h1 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  have h2 : p ^ 2 / p = p := by rw [sq, Nat.mul_div_cancel _ hp.pos]
  have h3 : (p ^ 2).factorization p = 2 := Nat.factorization_pow_self hp
  have h4 : (p ^ 2).primeFactors = {p} :=
    Nat.primeFactors_prime_pow (by norm_num : (2 : ℕ) ≠ 0) hp
  unfold arithDeriv
  rw [if_neg h1, h4, Finset.sum_singleton, h2, h3]

theorem ad_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    arithDeriv (p * q) = q + p := by
  have hne : p * q ≠ 0 := mul_ne_zero hp.ne_zero hq.ne_zero
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    all_goals exact (Finset.insert_eq p {q}).symm
  have hfp : (p * q).factorization p = 1 := by
    simp [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization,
      Finsupp.single_apply, hpq, Ne.symm hpq]
  have hfq : (p * q).factorization q = 1 := by
    simp [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization,
      Finsupp.single_apply, hpq, Ne.symm hpq]
  unfold arithDeriv
  rw [if_neg hne, hpf, Finset.sum_pair hpq, hfp, hfq, Nat.mul_div_cancel_left q hp.pos,
    Nat.mul_div_cancel p hq.pos]
  all_goals omega

theorem fin_case (k x : ℕ) (hk : 0 < k) (hx : arithDeriv x = 2 * k) (hxk : x ≤ k ^ 2) :
    0 < a (2 * k) ∧ a (2 * k) ≤ k ^ 2 := by
  obtain ⟨h1, h2⟩ := key (2 * k) x (by omega) hx
  exact ⟨h1, le_trans h2 hxk⟩

end OMA.Sol_a098699

theorem OMA.solution : OMA.R_oeis_a098699_R1.H1 := by
  intro k h1 h2
  have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.Sol_a098699.fin_case 2 (2 ^ 2) (by norm_num)
      (OMA.Sol_a098699.ad_sq 2 Nat.prime_two) (by norm_num)
  · exact OMA.Sol_a098699.fin_case 3 (3 ^ 2) (by norm_num)
      (OMA.Sol_a098699.ad_sq 3 Nat.prime_three) (by norm_num)
  · exact OMA.Sol_a098699.fin_case 4 (3 * 5) (by norm_num)
      ((OMA.Sol_a098699.ad_mul 3 5 Nat.prime_three Nat.prime_five (by norm_num)).trans
        (by norm_num)) (by norm_num)
  · exact OMA.Sol_a098699.fin_case 5 (3 * 7) (by norm_num)
      ((OMA.Sol_a098699.ad_mul 3 7 Nat.prime_three (by norm_num) (by norm_num)).trans
        (by norm_num)) (by norm_num)
  · exact OMA.Sol_a098699.fin_case 6 (5 * 7) (by norm_num)
      ((OMA.Sol_a098699.ad_mul 5 7 Nat.prime_five (by norm_num) (by norm_num)).trans
        (by norm_num)) (by norm_num)
  · exact OMA.Sol_a098699.fin_case 7 (3 * 11) (by norm_num)
      ((OMA.Sol_a098699.ad_mul 3 11 Nat.prime_three (by norm_num) (by norm_num)).trans
        (by norm_num)) (by norm_num)
  · exact OMA.Sol_a098699.fin_case 8 (3 * 13) (by norm_num)
      ((OMA.Sol_a098699.ad_mul 3 13 Nat.prime_three (by norm_num) (by norm_num)).trans
        (by norm_num)) (by norm_num)
