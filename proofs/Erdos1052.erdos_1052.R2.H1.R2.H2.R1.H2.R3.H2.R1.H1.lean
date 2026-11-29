import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R3.H2.R1
-- Credit: @jhkchan
-- H1 := ∀ p k q r : ℕ, p.Prime → p ≠ 2 → 1 ≤ k → 0 < r → r < Nat.totient (p ^ k) →     p ^ k ∣ 1 + q ^ r →     padicValNat p r < k ∧ ¬ p ∣ ordCompl[p] r ∧       p ^ (k - padicValNat p r) ∣ 1 + q ^ (ordCompl[p] r)

-- Lifting the exponent. Write r = p ^ v * r' with p ∤ r'. Then v < k because p ^ v ≤ r < φ(p ^ k) < p ^ k.
-- As p ∤ q, Fermat gives q ^ r = (q ^ r') ^ (p ^ v) ≡ q ^ r' (mod p), so p ∣ 1 + q ^ r', and
-- padicValNat.pow_add_pow gives v_p(1 + q ^ r) = v_p(1 + q ^ r') + v, hence p ^ (k - v) ∣ 1 + q ^ r'.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro p k q r hp hp2 hk hr hrlt hdvd
  haveI := Fact.mk hp
  have hr0 : r ≠ 0 := hr.ne'
  have hv : r.factorization p = padicValNat p r := Nat.factorization_def r hp
  set v := padicValNat p r with hvdef
  set r' := ordCompl[p] r with hr'def
  have hsplit : p ^ v * r' = r := by
    rw [hr'def, ← hv]
    exact Nat.ordProj_mul_ordCompl_eq_self r p
  have hp1 : p ∣ 1 + q ^ r := (dvd_pow_self p (by omega : k ≠ 0)).trans hdvd
  have hpq : ¬ p ∣ q := by
    intro h
    have h2 : p ∣ q ^ r := h.trans (dvd_pow_self q hr0)
    have h3 : p ∣ 1 := (Nat.dvd_add_left h2).mp hp1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  have hvk : v < k := by
    have h1 : p ^ v ≤ r := Nat.le_of_dvd hr (hsplit ▸ dvd_mul_right _ _)
    have h2 : Nat.totient (p ^ k) < p ^ k :=
      Nat.totient_lt _ (Nat.one_lt_pow (by omega) hp.one_lt)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by omega)
  refine ⟨hvk, Nat.not_dvd_ordCompl hp hr0, ?_⟩
  have hqr : q ^ r = (q ^ r') ^ (p ^ v) := by
    rw [← pow_mul, mul_comm, hsplit]
  have hz : ((q : ZMod p) ^ r) = (q : ZMod p) ^ r' := by
    rw [← hsplit, pow_mul', ZMod.pow_card_pow]
  have hp1' : p ∣ q ^ r' + 1 := by
    have h := (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mpr hp1
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at h ⊢
    rw [hz, add_comm] at h
    exact h
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hnq' : ¬ p ∣ q ^ r' := fun h => hpq (hp.dvd_of_dvd_pow h)
  have hlte := padicValNat.pow_add_pow (p := p) hodd hp1' hnq' (Odd.pow hodd : Odd (p ^ v))
  rw [one_pow, ← hqr, padicValNat.prime_pow] at hlte
  have hk' : k ≤ padicValNat p (q ^ r + 1) := by
    rw [add_comm]
    exact (Nat.pow_dvd_iff_le_padicValNat hp.one_lt.ne' (by positivity)).mp hdvd
  rw [add_comm 1]
  exact (Nat.pow_dvd_iff_le_padicValNat hp.one_lt.ne' (by positivity)).mpr (by omega)
