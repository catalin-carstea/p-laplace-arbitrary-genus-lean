import SurfaceChartLocalTangentialTrace
import SurfaceBoundaryLocalSign

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal ContDiff Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M]

/-- The actual weak chart gradient agrees with the ordinary gradient
of a local C¹ representative wherever their values agree. -/
theorem ae_chartCovector_eq_of_local_contDiffOn
    (c : RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p volume c.domain p) {W O : Set NormalPlane}
    (hO : IsOpen O) (hOW : O ⊆ W)
    {f : NormalPlane → ℝ} (hf : ContDiffOn ℝ 1 f W)
    (hu : ∀ᵐ q ∂volume.restrict (c.domain : Set ChartPlane),
      chartToNormalPlane q ∈ O → W1p.value u q = f (chartToNormalPlane q)) :
    ∀ᵐ q ∂volume.restrict (c.domain : Set ChartPlane), chartToNormalPlane q ∈ O →
      WithLp.ofLp (W1p.gradient u q) = WithLp.ofLp (∇ (f ∘ chartToNormalPlane) q) := by
  let i := chartToNormalPlane
  let Q : Set ChartPlane := i ⁻¹' O
  let Ω : Opens ChartPlane := ⟨(c.domain : Set ChartPlane) ∩ Q,
    c.domain.isOpen.inter (hO.preimage i.continuous)⟩
  let s := f ∘ i
  have hΩ : Ω ≤ c.domain := inter_subset_left
  have hs : ContDiffOn ℝ 1 s Ω := hf.comp i.toContinuousLinearEquiv.contDiff.contDiffOn
    (fun _ hx => hOW hx.2)
  have hν : (volume.restrict (c.domain : Set ChartPlane)).restrict Q =
      volume.restrict (Ω : Set ChartPlane) := by
    rw [Measure.restrict_restrict (hO.preimage i.continuous).measurableSet]
    exact congrArg (volume.restrict) (Set.inter_comm _ _)
  have hQm : MeasurableSet Q := (hO.preimage i.continuous).measurableSet
  have hAEQ : W1p.value u =ᵐ[volume.restrict (Ω : Set ChartPlane)] s := by
    rw [← hν]
    exact (ae_restrict_iff' hQm).2 hu
  have hWeak := ((W1p.hasWeakFDerivOn u).mono hΩ).congr_ae hAEQ
  have hF : HasWeakFDerivOn (volume : Measure ChartPlane) Ω s (fderiv ℝ s) :=
    hs.hasWeakFDerivOn_fderiv
  have ha := hWeak.ae_eq hF
  apply (ae_restrict_iff' hQm).1
  rw [hν]
  filter_upwards [ha] with q hq
  change WithLp.ofLp (W1p.gradient u q) = WithLp.ofLp (∇ s q)
  apply congrArg (WithLp.ofLp)
  change innerSL ℝ (W1p.gradient u q) = fderiv ℝ s q at hq
  rw [← show (InnerProductSpace.toDual ℝ ChartPlane) (∇ s q) = fderiv ℝ s q from toDual_gradient] at hq
  exact (InnerProductSpace.toDual ℝ ChartPlane).injective hq

theorem continuousOn_local_normal_chart_covector {W : Set NormalPlane}
    (hW : IsOpen W) {f : NormalPlane → ℝ} (hf : ContDiffOn ℝ 1 f W) :
    ContinuousOn (fun q : ChartPlane => WithLp.ofLp (∇ (f ∘ chartToNormalPlane) q))
      (chartToNormalPlane ⁻¹' W) := by
  let i := chartToNormalPlane
  let P : ChartPlane ≃L[ℝ] Covector :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have hs : ContDiffOn ℝ 1 (f ∘ i) (i ⁻¹' W) :=
    hf.comp i.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx)
  have hg : ContinuousOn (∇ (f ∘ i)) (i ⁻¹' W) :=
    (InnerProductSpace.toDual ℝ ChartPlane).symm.continuous.comp_continuousOn
      (hs.continuousOn_fderiv_of_isOpen (hW.preimage i.continuous) le_rfl)
  exact P.continuous.comp_continuousOn hg

theorem normal_chart_covector_tangent_eq {f : NormalPlane → ℝ} {y : ℝ}
    (hf : DifferentiableAt ℝ f (WithLp.toLp 2 (0,y))) :
    WithLp.ofLp (∇ (f ∘ chartToNormalPlane) (chartProductCoordinates.symm (0,y))) 1 =
      fderiv ℝ f (WithLp.toLp 2 (0,y)) (WithLp.toLp 2 (0,1)) := by
  let i := chartToNormalPlane
  let q := chartProductCoordinates.symm (0,y)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hq : i q = WithLp.toLp 2 (0,y) := by
    change chartToNormalPlane (chartProductCoordinates.symm (0,y)) = _
    rw [SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary, chartToNormalPlane_boundary]
  have h1 : i (e 1) = WithLp.toLp 2 (0,1) := by
    have he : e 1 = surfaceBoundaryLine 1 := by
      simp [e, surfaceBoundaryLine, EuclideanSpace.basisFun_apply]
    rw [he]
    exact chartToNormalPlane_boundary 1
  have hcoord : WithLp.ofLp (∇ (f ∘ i) q) 1 =
      ⟪e 1, ∇ (f ∘ i) q⟫_ℝ :=
    (e.repr_apply_apply (∇ (f ∘ i) q) 1).symm.trans (EuclideanSpace.basisFun_repr _ _ _ _) |>.symm
  have hf' : DifferentiableAt ℝ f (i q) := hq ▸ hf
  rw [hcoord, real_inner_comm]
  change (innerSL ℝ (∇ (f ∘ i) q)) (e 1) = _
  rw [show innerSL ℝ (∇ (f ∘ i) q) = fderiv ℝ (f ∘ i) q from toDual_gradient]
  have hd := (hf'.hasFDerivAt.comp q i.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ i) q = _ at hd
  rw [hd]
  change fderiv ℝ f (i q) (i (e 1)) = _
  rw [hq, h1]

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.ae_chartCovector_eq_of_local_contDiffOn

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.normal_chart_covector_tangent_eq
