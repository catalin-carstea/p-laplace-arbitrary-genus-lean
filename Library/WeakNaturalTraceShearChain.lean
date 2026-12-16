import NaturalTraceGraphSmooth
import WeakDerivativeCompactChain

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff Topology

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

set_option maxHeartbeats 3000000 in
/-- The weak chain differential of the graph term is the classical chain
differential a.e. away from its single singular target value. -/
theorem ae_weakFDeriv_naturalTraceGraph_comp_of_ne_zero
    {s : ℝ} (hs : 0 ≤ s) {Ω : Opens E} {Q : E → ℝ × ℝ}
    {DQ : E → E →L[ℝ] ℝ × ℝ} {D : E → E →L[ℝ] ℝ}
    (hq : ContinuousOn Q Ω) (hQ : HasWeakFDerivOn μ Ω Q DQ)
    (hDQ : MemLp DQ 2 (μ.restrict (Ω : Set E)))
    (hD : HasWeakFDerivOn μ Ω (fun x => naturalTraceGraph hs (Q x).1 (Q x).2) D) :
    let G := fun q : ℝ × ℝ => naturalTraceGraph hs q.1 q.2
    ∀ᵐ x ∂μ.restrict (Ω : Set E), Q x ≠ 0 →
      D x = (fderiv ℝ G (Q x)).comp (DQ x) := by
  intro G
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  refine ae_iff.2 ?_
  refine measure_null_of_locally_null _ ?_
  intro x hx
  have hxΩ : x ∈ Ω := (not_imp.mp hx).1
  have hne : Q x ≠ 0 := (not_imp.mp (not_imp.mp hx).2).1
  let U : Set (ℝ × ℝ) := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hQx : Q x ∈ U := hne
  have hPre : Q ⁻¹' U ∈ 𝓝 x :=
    (hq.continuousAt (Ω.isOpen.mem_nhds hxΩ)).preimage_mem_nhds (hU.mem_nhds hQx)
  obtain ⟨R, hR, hRball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (Ω.isOpen.mem_nhds hxΩ) hPre)
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hball := (closedBall_subset_ball (show r < R by dsimp [r]; linarith)).trans hRball
  let O : Opens E := ⟨ball x r, isOpen_ball⟩
  let K := Q '' closedBall x r
  have hSub : (O : Set E) ⊆ Ω := ball_subset_closedBall.trans (hball.trans inter_subset_left)
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (hq.mono (hball.trans inter_subset_left))
  have hKU : K ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).2
  have hG : ContDiffOn ℝ 1 G U := fun q hq' =>
    ((contDiffAt_naturalTraceGraph_of_ne_zero hs hq').of_le (by simp)).contDiffWithinAt
  have hh := (hasWeakFDerivOn_comp_of_contDiffOn_compact_range
    (hQ.mono hSub) ((hq.mono hSub).aemeasurable O.isOpen.measurableSet).aestronglyMeasurable
    (hDQ.mono_measure (Measure.restrict_mono_set μ hSub)) hK hU hKU
    (by filter_upwards [ae_restrict_mem (μ := μ) O.isOpen.measurableSet] with y hy
        exact ⟨y, ball_subset_closedBall hy, rfl⟩) hG).1
  have hEq := (hD.mono hSub).ae_eq hh
  refine ⟨_, inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self hr)), ?_⟩
  have hEq' : ∀ᵐ y ∂μ, y ∈ O → D y = (fderiv ℝ G (Q y)).comp (DQ y) :=
    ae_imp_of_ae_restrict hEq
  apply measure_mono_null _ (ae_iff.1 hEq')
  intro y hy
  exact fun h => hy.1 (fun _ _ => h hy.2)

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_weakFDeriv_naturalTraceGraph_comp_of_ne_zero
