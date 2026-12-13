import OMAReductions.R_arxiv_1812_06288_R1
import Mathlib

open OMA.S_arxiv_1812_06288

lemma OMA_line_mem_left {V : Type} [MetricSpace V] (x y : V) : x ∈ line x y := by
  show dist x x + dist x y = dist x y ∨ _
  left
  simp

lemma OMA_line_mem_right {V : Type} [MetricSpace V] (x y : V) : y ∈ line x y := by
  show _ ∨ dist x y + dist y y = dist x y ∨ _
  right
  left
  simp

theorem OMA.solution : OMA.R_arxiv_1812_06288_R1.H2 := by
  intro V _ _ r hr
  classical
  let s : Finset (V × V) := (Finset.univ : Finset V).offDiag
  let φ : V × V → Set V := fun p => line p.1 p.2
  have hs : s.card = Fintype.card V * (Fintype.card V - 1) := by
    simp only [s, Finset.offDiag_card, Finset.card_univ]
    rw [Nat.mul_sub_one]
  have himg : lines V = ((s.image φ : Finset (Set V)) : Set (Set V)) := by
    ext L
    rw [Finset.coe_image]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      refine ⟨(x, y), ?_, rfl⟩
      simp [s, hxy]
    · rintro ⟨⟨x, y⟩, hp, rfl⟩
      have hxy : x ≠ y := by simpa [s] using hp
      exact ⟨x, y, hxy, rfl⟩
  have key : s.card ≤ r * (s.image φ).card := by
    refine Finset.card_le_mul_card_image s r ?_
    intro L hL
    rw [Finset.mem_image] at hL
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := hL
    have hxy : x ≠ y := by simpa [s] using hp
    let T : Finset V := Finset.univ.filter (fun z => z ∈ line x y)
    have hT : (T : Set V) = line x y := by
      ext z
      simp [T]
    have hcardT : T.card = (line x y).ncard := by
      rw [← hT, Set.ncard_coe_finset]
    refine le_trans (Finset.card_le_card (t := T.offDiag) ?_) ?_
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqs, heq⟩ := hq
      have hne : q.1 ≠ q.2 := by simpa [s] using hqs
      have heq' : line q.1 q.2 = line x y := heq
      have h1 : q.1 ∈ line x y := by
        rw [← heq']
        exact OMA_line_mem_left q.1 q.2
      have h2 : q.2 ∈ line x y := by
        rw [← heq']
        exact OMA_line_mem_right q.1 q.2
      rw [Finset.mem_offDiag]
      refine ⟨?_, ?_, hne⟩
      · simp [T, h1]
      · simp [T, h2]
    · rw [Finset.offDiag_card, ← Nat.mul_sub_one, hcardT]
      exact hr x y hxy
  calc Fintype.card V * (Fintype.card V - 1) = s.card := hs.symm
    _ ≤ r * (s.image φ).card := key
    _ = (lines V).ncard * r := by
      rw [himg, Set.ncard_coe_finset, mul_comm]
