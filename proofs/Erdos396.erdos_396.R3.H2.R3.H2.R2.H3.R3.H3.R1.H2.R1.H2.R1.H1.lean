import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv
  have hFn : Nat.factorial (k + 1) ∣ n + 1 :=
    (dvd_pow_self (Nat.factorial (k + 1)) two_ne_zero).trans hdiv
  have hpF : p ∣ Nat.factorial (k + 1) := Nat.dvd_factorial hp.pos hpk
  have hbound : ∀ i ∈ range (k + 1),
      (n - i).factorization p ≤ (i + 1).factorization p := by
    intro i hi
    rw [mem_range] at hi
    by_contra hlt
    push_neg at hlt
    have hni : n - i ≠ 0 := by omega
    have h1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization hni).2 (by omega)
    have hA : p ^ (i + 1).factorization p ∣ Nat.factorial (k + 1) :=
      (Nat.ordProj_dvd (i + 1) p).trans (Nat.dvd_factorial (by omega) (by omega))
    have h2 : p ^ ((i + 1).factorization p + 1) ∣ n + 1 := by
      rw [pow_succ]
      refine dvd_trans (mul_dvd_mul hA hpF) ?_
      rw [← sq]
      exact hdiv
    have h3 : p ^ ((i + 1).factorization p + 1) ∣ n + 1 - (n - i) := Nat.dvd_sub h2 h1
    have h4 : n + 1 - (n - i) = i + 1 := by omega
    rw [h4, hp.pow_dvd_iff_le_factorization (show i + 1 ≠ 0 by omega)] at h3
    omega
  have hsum : ∑ i ∈ range (k + 1), (n - i).factorization p
      ≤ (Nat.factorial (k + 1)).factorization p := by
    calc ∑ i ∈ range (k + 1), (n - i).factorization p
        ≤ ∑ i ∈ range (k + 1), (i + 1).factorization p := Finset.sum_le_sum hbound
      _ = (Nat.factorial (k + 1)).factorization p := by
        rw [← Finset.prod_range_add_one_eq_factorial, Nat.factorization_prod_apply]
        exact fun x _ => Nat.succ_ne_zero x
  exact (pow_dvd_pow p hsum).trans ((Nat.ordProj_dvd (Nat.factorial (k + 1)) p).trans hFn)
