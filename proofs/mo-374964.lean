import OMAStatements.S_mo_374964

namespace OMAPf

open MeasureTheory Filter Topology Set OMA.S_mo_374964

-- An analytic function on the plane whose topological support lies in the disk vanishes.
lemma cs_zero (f : Plane → ℝ) (hf : ContDiff ℝ ⊤ f) (hsub : tsupport f ⊆ disk) : f = 0 := by
  have hA : AnalyticOnNhd ℝ f Set.univ := hf.analyticOnNhd
  have hz : (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Plane) ∉ tsupport f := by
    intro h
    have h2 := hsub h
    have h3 : ‖(PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Plane)‖ < 1 / 2 := by
      have h4 : (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Plane) ∈ Metric.ball (0 : Plane) (1 / 2) := h2
      rwa [Metric.mem_ball, dist_zero_right] at h4
    rw [PiLp.norm_single, norm_one] at h3
    norm_num at h3
  have hev : f =ᶠ[𝓝 (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : Plane)] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  funext x
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hev (Set.mem_univ x)

noncomputable def e0 : Plane := PiLp.single 2 (0 : Fin 2) (1 : ℝ)

lemma norm_v (t : ℝ) : ‖t • e0‖ = |t| := by
  rw [norm_smul, e0, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

lemma v_apply0 (t : ℝ) : (t • e0) 0 = t := by
  rw [PiLp.smul_apply, e0, PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one]

lemma v_ne (t : ℝ) (ht : t ≠ 0) : t • e0 ≠ 0 := by
  intro h
  have h1 := norm_v t
  rw [h, norm_zero] at h1
  exact ht (abs_eq_zero.mp h1.symm)

lemma fund_v (t : ℝ) (ht : 0 < t) :
    fundamental (t • e0) = (1 + t) * Real.log t / (2 * Real.pi) := by
  unfold fundamental
  rw [v_apply0, norm_v, abs_of_pos ht]

lemma fund_cont : ContinuousOn fundamental (disk \ {(0 : Plane)}) := by
  have h : ContinuousOn (fun x : Plane => (1 + x 0) * Real.log ‖x‖ / (2 * Real.pi))
      (disk \ {(0 : Plane)}) := by
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.mul ?_ ?_
    · exact (continuous_const.add (PiLp.continuous_apply 2 _ 0)).continuousOn
    · exact ContinuousOn.log continuous_norm.continuousOn
        (fun x hx => norm_ne_zero_iff.mpr hx.2)
  exact h

end OMAPf

open MeasureTheory Filter Topology Set OMA.S_mo_374964

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374964.main) := by
  rintro ⟨-, -, h3, -⟩
  obtain ⟨H, hH, hae⟩ := h3 (fun _ => (0 : ℝ)) ⟨integrableOn_zero, fun f hf _ hsub => by
    have h0 : f 0 = 0 := by rw [OMAPf.cs_zero f hf hsub]; rfl
    simp [h0]⟩
  have hdisk : IsOpen disk := Metric.isOpen_ball
  have hU : IsOpen (disk \ {(0 : Plane)}) := hdisk.sdiff isClosed_singleton
  have hae' : (fun _ => (0 : ℝ)) =ᵐ[volume.restrict (disk \ {(0 : Plane)})]
      (fun x => fundamental x + H x) :=
    ae_restrict_of_ae_restrict_of_subset diff_subset hae
  have hcont : ContinuousOn (fun x => fundamental x + H x) (disk \ {(0 : Plane)}) :=
    OMAPf.fund_cont.add (hH.continuousOn.mono diff_subset)
  have heq := Measure.eqOn_open_of_ae_eq hae' hU continuousOn_const hcont
  have hHc : ContinuousAt H 0 :=
    hH.continuousOn.continuousAt (hdisk.mem_nhds (Metric.mem_ball_self (by norm_num)))
  have hv_cont : Continuous (fun t : ℝ => t • OMAPf.e0) := continuous_id.smul continuous_const
  have h1 : Tendsto (fun t : ℝ => t • OMAPf.e0) (𝓝 0) (𝓝 0) := by
    have h2 := hv_cont.tendsto 0
    rw [zero_smul] at h2
    exact h2
  have hpath : Tendsto (fun t : ℝ => H (t • OMAPf.e0)) (𝓝[>] 0) (𝓝 (H 0)) :=
    (hHc.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have hval : ∀ t : ℝ, 0 < t → t < 1 / 2 →
      H (t • OMAPf.e0) = -((1 + t) * Real.log t / (2 * Real.pi)) := by
    intro t ht ht2
    have hmem : t • OMAPf.e0 ∈ disk \ {(0 : Plane)} := by
      constructor
      · show t • OMAPf.e0 ∈ Metric.ball (0 : Plane) (1 / 2)
        rw [Metric.mem_ball, dist_zero_right, OMAPf.norm_v, abs_of_pos ht]
        exact ht2
      · exact OMAPf.v_ne t ht.ne'
    have h4 := heq hmem
    simp only at h4
    have hf := OMAPf.fund_v t ht
    linarith
  have hlog : Tendsto (fun t : ℝ => -Real.log t / (2 * Real.pi)) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const (by positivity)
  have hbig : Tendsto (fun t : ℝ => H (t • OMAPf.e0)) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ hlog
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hev] with t ht
    rw [hval t ht.1 ht.2]
    have hlt : Real.log t < 0 := Real.log_neg ht.1 (by linarith [ht.2])
    have hpi : 0 < 2 * Real.pi := by positivity
    have h5 : -Real.log t ≤ (1 + t) * -Real.log t := by
      nlinarith [mul_pos ht.1 (neg_pos.mpr hlt)]
    have h6 : -((1 + t) * Real.log t / (2 * Real.pi)) = (1 + t) * -Real.log t / (2 * Real.pi) := by
      ring
    rw [h6]
    exact div_le_div_of_nonneg_right h5 hpi.le
  exact not_tendsto_atTop_of_tendsto_nhds hpath hbig
