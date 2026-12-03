import OMAReductions.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1_H1_R1

open Filter MeasureTheory
open scoped Topology
open Arxiv.«2406.10319»

theorem OMA.solution : OMA.R_Arxiv_2406_10319_pittel_hyperbola_threshold_R1_H1_R1.H2 := by
  intro η η' hη hη' hle n ε
  refine iSup_le fun p => ?_
  refine le_iSup_of_le ⟨p.1, ?_⟩ le_rfl
  have hfac : (0 : ℝ) ≤ (Real.log n) ^ 2 / n := by positivity
  have hcoef : (1 + η') ≤ (1 + η) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hfac
  calc
    (9 / 4 : ℝ) * (1 + η') * (Real.log n) ^ 2 / n =
        (9 / 4 : ℝ) * ((1 + η') * ((Real.log n) ^ 2 / n)) := by ring
    _ ≤ (9 / 4 : ℝ) * ((1 + η) * ((Real.log n) ^ 2 / n)) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = (9 / 4 : ℝ) * (1 + η) * (Real.log n) ^ 2 / n := by ring
    _ ≤ p.1 := p.2
