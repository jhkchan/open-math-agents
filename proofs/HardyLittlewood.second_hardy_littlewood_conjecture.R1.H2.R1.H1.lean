import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1

theorem hlR1H2R1H1_key (n : ℕ) :
    Nat.primeCounting n = ((Finset.Ioc 0 n).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]

theorem hlR1H2R1H1_split (a b : ℕ) :
    Nat.primeCounting (a + b) ≤
      Nat.primeCounting a + ((Finset.Ioc a (a + b)).filter Nat.Prime).card := by
  rw [hlR1H2R1H1_key (a + b), hlR1H2R1H1_key a,
    ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) (Nat.le_add_right a b), Finset.filter_union]
  exact Finset.card_union_le _ _

theorem OMA.solution : OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R1_H2_R1.H1 := by
  intro h x y hx hy
  unfold HardyLittlewood.SecondHardyLittlewoodConjectureFor
  rcases le_total x y with hxy | hyx
  · have h1 := h x y hx hxy
    have h2 := hlR1H2R1H1_split y x
    rw [← hlR1H2R1H1_key x] at h1
    rw [Nat.add_comm x y]
    omega
  · have h1 := h y x hy hyx
    have h2 := hlR1H2R1H1_split x y
    rw [← hlR1H2R1H1_key y] at h1
    omega
