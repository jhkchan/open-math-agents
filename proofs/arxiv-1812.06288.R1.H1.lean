import OMAReductions.R_arxiv_1812_06288_R1
import Mathlib

open Module

theorem OMA.solution : OMA.R_arxiv_1812_06288_R1.H1 := by
  intro W _ _ _ f S
  classical
  let b := Module.finBasis ℚ W
  let φ : W → (Fin (finrank ℚ W) → ℝ) → ℝ :=
    fun s r => ∑ i, ((b.repr s i : ℚ) : ℝ) * r i
  have hf : ∀ s, f s = φ s (fun i => f (b i)) := by
    intro s
    calc f s = f (∑ i, b.repr s i • b i) := by rw [b.sum_repr s]
      _ = φ s (fun i => f (b i)) := by
        show _ = ∑ i, ((b.repr s i : ℚ) : ℝ) * f (b i)
        rw [map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [map_smul]
        exact Rat.smul_def _ _
  have hcont : ∀ s, Continuous (φ s) := by
    intro s
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  let U : Set (Fin (finrank ℚ W) → ℝ) :=
    ⋂ s ∈ S.filter (fun s => 0 < f s), {r | 0 < φ s r}
  have hU : IsOpen U :=
    isOpen_biInter_finset (fun s _ => isOpen_lt continuous_const (hcont s))
  have hmem : (fun i => f (b i)) ∈ U := by
    simp only [U, Set.mem_iInter, Finset.mem_filter, Set.mem_ofPred_eq]
    intro s hs
    rw [← hf s]
    exact hs.2
  have hdense : DenseRange
      (Pi.map (fun (_ : Fin (finrank ℚ W)) (x : ℚ) => (x : ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨r, hr⟩ := hdense.exists_mem_open hU ⟨_, hmem⟩
  refine ⟨∑ i, r i • b.coord i, ?_⟩
  intro s hs hpos
  have h1 : 0 < φ s (Pi.map (fun (_ : Fin (finrank ℚ W)) (x : ℚ) => (x : ℝ)) r) := by
    simp only [U, Set.mem_iInter, Finset.mem_filter, Set.mem_ofPred_eq] at hr
    exact hr s ⟨hs, hpos⟩
  have h2 : (((∑ i, r i • b.coord i) s : ℚ) : ℝ) =
      φ s (Pi.map (fun (_ : Fin (finrank ℚ W)) (x : ℚ) => (x : ℝ)) r) := by
    simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply,
      Basis.coord_apply, smul_eq_mul, Pi.map_apply]
    push_cast
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have h3 : (0 : ℝ) < (((∑ i, r i • b.coord i) s : ℚ) : ℝ) := by
    rw [h2]
    exact h1
  exact_mod_cast h3
