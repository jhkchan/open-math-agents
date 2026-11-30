import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1

open SimpleGraph Filter Finset

theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro h ε hε hε1
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  obtain ⟨K, hK⟩ := h (m0 + 2) (by omega)
  have e : m0 + 2 - 1 = m0 + 1 := by omega
  rw [e] at hK
  have hmε : 1 < ((m0 : ℝ) + 2) * ε := by
    have h1 : 1 / ε < (m0 : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hbase : ((m0 : ℝ) + 2) * (1 - ε) ≤ (m0 : ℝ) + 1 := by nlinarith
  have hbase0 : 0 ≤ ((m0 : ℝ) + 2) * (1 - ε) := by
    have h2 : (0 : ℝ) ≤ 1 - ε := by linarith
    have h3 : (0 : ℝ) ≤ (m0 : ℝ) + 2 := by positivity
    exact mul_nonneg h3 h2
  rw [Filter.eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  intro V inst G hχ hfree hV
  have hpos : (0 : ℝ) < ((m0 : ℝ) + 2) ^ k := by positivity
  have key : ((m0 : ℝ) + 2) ^ k * ((1 - ε) ^ k * (diagonalRamsey k : ℝ))
      ≤ ((m0 : ℝ) + 1) ^ k * (diagonalRamsey k : ℝ) := by
    rw [← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase0 hbase k) (Nat.cast_nonneg _)
  have hR : ((m0 : ℝ) + 2) ^ k * (Fintype.card V : ℝ)
      ≤ ((m0 : ℝ) + 1) ^ k * (diagonalRamsey k : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left hV hpos.le) key
  have hnat : (m0 + 2) ^ k * Fintype.card V ≤ (m0 + 1) ^ k * diagonalRamsey k := by
    exact_mod_cast hR
  have hlt := hK k hk V G hχ hfree hnat
  have hltR : ((m0 : ℝ) + 1) ^ k * (diagonalRamsey k : ℝ)
      < ((m0 : ℝ) + 2) ^ k * (diagonalGraphRamsey G : ℝ) := by
    exact_mod_cast hlt
  have hfin : ((m0 : ℝ) + 2) ^ k * ((1 - ε) ^ k * (diagonalRamsey k : ℝ))
      < ((m0 : ℝ) + 2) ^ k * (diagonalGraphRamsey G : ℝ) := lt_of_le_of_lt key hltR
  exact lt_of_mul_lt_mul_left hfin hpos.le
