import OMAReductions.R_mo_147407_R1

lemma oma_mo147407_pt (M n : ℕ) (hn : n ≤ 2) :
    M ^ n = (if n = 0 then 1 else 0) +
      M * ((if n = 1 then 1 else 0) + M * (if n = 2 then 1 else 0)) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with h | h | h <;> subst h <;> simp [pow_two]

lemma oma_mo147407_expand {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (M : ℕ) (c : Sym2 V → ℕ) (hc : ∀ e ∈ G.edgeSet, c e ≤ 2) (w : V) :
    ∑ x ∈ G.neighborFinset w, M ^ c (Sym2.mk w x) =
      ((G.neighborFinset w).filter (fun x => c (Sym2.mk w x) = 0)).card +
        M * (((G.neighborFinset w).filter (fun x => c (Sym2.mk w x) = 1)).card +
          M * ((G.neighborFinset w).filter (fun x => c (Sym2.mk w x) = 2)).card) := by
  have hpt : ∀ x ∈ G.neighborFinset w, M ^ c (Sym2.mk w x) =
      (if c (Sym2.mk w x) = 0 then 1 else 0) + M * ((if c (Sym2.mk w x) = 1 then 1 else 0) +
        M * (if c (Sym2.mk w x) = 2 then 1 else 0)) := by
    intro x hx
    have hadj : G.Adj w x := (G.mem_neighborFinset w x).mp hx
    exact oma_mo147407_pt M _ (hc _ (G.mem_edgeSet.mpr hadj))
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.card_filter]

lemma oma_mo147407_digit (M a b x y : ℕ) (ha : a < M) (hb : b < M)
    (h : a + M * x = b + M * y) : a = b ∧ x = y := by
  have hM : 0 < M := by omega
  have h1 : (a + M * x) % M = a := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (b + M * y) % M = b := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hab : a = b := by rw [← h1, ← h2, h]
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)⟩

theorem OMA.solution : OMA.R_mo_147407_R1.H2 := by
  intro V _ _ G _ M hM hdeg c hc hcode u v huv heq
  obtain ⟨k, hk, hne⟩ := hcode u v huv
  rw [oma_mo147407_expand G M c hc u, oma_mo147407_expand G M c hc v] at heq
  have hbd : ∀ (w : V) (j : ℕ),
      ((G.neighborFinset w).filter (fun x => c (Sym2.mk w x) = j)).card < M := by
    intro w j
    exact lt_of_le_of_lt (Finset.card_filter_le _ _)
      (by rw [G.card_neighborFinset_eq_degree]; exact hdeg w)
  obtain ⟨h0, h12⟩ := oma_mo147407_digit M _ _ _ _ (hbd u 0) (hbd v 0) heq
  obtain ⟨h1, h2⟩ := oma_mo147407_digit M _ _ _ _ (hbd u 1) (hbd v 1) h12
  interval_cases k
  · exact hne h0
  · exact hne h1
  · exact hne h2
