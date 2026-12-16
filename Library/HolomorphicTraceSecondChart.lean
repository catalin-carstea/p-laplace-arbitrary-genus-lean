import HolomorphicTraceSecondSegment
import SurfaceBoundaryIsothermalChart
import HolomorphicTraceEnergy

/-!
# Lemma 9: the surface-2 isothermal chart reading at a face point

From `exists_smooth_isothermalChart_at_innerBoundary` (smooth isothermal coordinates of the
normalized density at a point of the inner face), the chart reading
`Φ₂ = e ∘ chartComplexIso` with derivatives `D₂ q = e'(q) ∘ chartComplexIso` satisfies the
surface-2 chart hypotheses `hΦ₂`, `hdet₂`, `hP₂` of `exists_secondSurface_segmentFields` on a
neighbourhood of the face point (intersected with the closed chart core).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

/-- The derivative of the reading `e ∘ chartComplexIso`. -/
def isothermalReadingDeriv (e : ℂ → ℂ) (q : E) : E →L[ℝ] ℂ :=
  (fderiv ℝ e (chartComplexIso q)).comp (chartComplexIso.toContinuousLinearEquiv : E →L[ℝ] ℂ)

theorem chartComplexJacobian_isothermalReadingDeriv (e : ℂ → ℂ) (q : E) :
    chartComplexJacobian (isothermalReadingDeriv e q) =
      complexRealJacobian (fderiv ℝ e (chartComplexIso q)) := by
  have h0 := chartComplexIso_single 0
  have h1 := chartComplexIso_single 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chartComplexJacobian, isothermalReadingDeriv, complexRealJacobian, h0, h1]

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
/-- **Surface-2 isothermal chart reading near a face point.** -/
theorem exists_secondSurface_isothermalReading (C₂ : SurfaceConductivityDensity c)
    (h₂ : C₂.IsSmooth c) (k : ι) {x₀ : ℝ} (hx₀ : -x₀ ∈ (c k).innerBoundaryWindow) :
    ∃ U : Set E, IsOpen U ∧ stripToFace (x₀, 0) ∈ U ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧
      ContDiff ℝ 1 e.symm ∧ ∀ q ∈ U ∩ (c k).coordinateClosure,
        HasFDerivAt (fun y => e (chartComplexIso y)) (isothermalReadingDeriv e q) q ∧
        (chartComplexJacobian (isothermalReadingDeriv e q)).det ≠ 0 ∧
        chartComplexJacobian (isothermalReadingDeriv e q) * normalizedDensity (C₂.coeff k q) *
            (chartComplexJacobian (isothermalReadingDeriv e q))ᵀ =
          (chartComplexJacobian (isothermalReadingDeriv e q)).det • (1 : Mat₂) := by
  obtain ⟨x, hx, hxq⟩ := hx₀
  have hsrc : x ∈ (c k).chart.source := ((c k).mem_innerSource_iff.mp hx).1
  have hq : ((c k).chart x).val = stripToFace (x₀, 0) := by
    rw [hxq, stripToFace_face, SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary]
    rfl
  have hxB : x ∈ (𝓡∂ 2).boundary M := by
    refine (surfaceBoundaryPoint_iff_chart_zero (hc k) hsrc).2 ?_
    rw [hq]; rfl
  let N := C₂.normalized h₂ hc horient
  have hN := SurfaceConductivityDensity.normalized_isSmooth hc horient C₂ h₂
  obtain ⟨U, hU, hqU, e, he, hes, -, hiso⟩ :=
    (c k).exists_smooth_isothermalChart_at_innerBoundary (hc k) x hx hxB (A := N.coeff k)
      (hN k) (fun y hy => N.posDef k y hy)
      (fun y hy => SurfaceConductivityDensity.normalized_det hc horient C₂ h₂ k y hy)
  rw [hq] at hqU
  refine ⟨U, hU, hqU, e, he, hes, fun q hq' => ?_⟩
  obtain ⟨hdet, hP⟩ := hiso q hq'
  rw [chartComplexJacobian_isothermalReadingDeriv]
  set P := complexRealJacobian (fderiv ℝ e (chartComplexIso q))
  refine ⟨?_, hdet.ne', ?_⟩
  · exact (he.differentiable one_ne_zero (chartComplexIso q)).hasFDerivAt.comp q
      chartComplexIso.toContinuousLinearEquiv.hasFDerivAt
  · have h := congrArg (fun A : Mat₂ => P.det • A) hP
    simp only [smul_smul, mul_inv_cancel₀ hdet.ne', one_smul] at h
    exact h
end PLaplaceGenus

#print axioms PLaplaceGenus.chartComplexJacobian_isothermalReadingDeriv
#print axioms PLaplaceGenus.exists_secondSurface_isothermalReading
