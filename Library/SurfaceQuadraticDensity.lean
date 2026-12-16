import SurfaceTraceCurrent
import SurfaceScalarGluing
import LinearDensityEncoding
import Mathlib.Topology.Instances.Matrix

open Matrix Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart TauCeti

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- A positive continuous contravariant tensor density in the surface charts. -/
structure SurfaceConductivityDensity (c : ι → RelativelyCompactSurfaceChart M) where
  coeff : ι → ChartPlane → Mat₂
  continuousOn : ∀ i, ContinuousOn (coeff i) (c i).coordinateClosure
  posDef : ∀ i q, q ∈ (c i).coordinateClosure → (coeff i q).PosDef
  change_coordinates : ∀ i j q, q ∈ (c i).overlapInterior (c j) →
    let J := euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)
    coeff j ((c i).coordinateChange (c j) q) = J.det⁻¹ • (J * coeff i q * Jᵀ)

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

include hc horient

private theorem jacobian_det_pos_on_overlap (i j : ι) (q : ChartPlane)
    (hq : q ∈ (c i).overlapInterior (c j)) :
    0 < (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)).det := by
  let a := toSobolevChartFamily c hc horient
  change 0 < ((a.transition i j).jacobianMatrix q).det
  rw [(a.transition i j).jacobianMatrix_det]
  exact (a.transition i j).jacobianLower_pos.trans_le ((a.transition i j).jacobian_bound q hq)

/-- Use a reference metric to normalize the inverse of a conductivity density
to a covariant metric. -/
noncomputable def SurfaceConductivityDensity.realizingMetric
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c) : SurfaceMetricInCharts c where
  coeff i q := linearDensityMetric (g.coeff i q) (C.coeff i q)
  continuousOn i := by
    have hInv : ContinuousOn (fun q => (C.coeff i q)⁻¹) (c i).coordinateClosure := by
      intro q hq
      have hI : ContinuousAt Inv.inv (C.coeff i q) := by
        apply continuousAt_matrix_inv
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (C.posDef i q hq).det_pos.ne'
      exact hI.comp_continuousWithinAt (C.continuousOn i q hq)
    exact (Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn (g.continuousOn i))).smul hInv
  posDef i q hq := linearDensityMetric_posDef (g.posDef i q hq) (C.posDef i q hq)
  change_coordinates i j q hq := by
    rw [g.change_coordinates i j q hq, C.change_coordinates i j q hq]
    exact linearDensity_metric_change_coordinates (jacobian_det_pos_on_overlap hc horient i j q hq)

variable [Fintype ι]

/-- The determinant weight of a positive planar density descends to a
positive continuous scalar on the surface. -/
theorem exists_surfaceDensityWeight (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    ∃ σ : M → ℝ, Continuous σ ∧ (∀ x, 0 < σ x) ∧
      ∀ i q, q ∈ (c i).domain → σ ((c i).coordinates.symm q) = Real.sqrt (C.coeff i q).det := by
  refine exists_surfaceScalar_of_overlap c hc ρ hρ (fun i q => Real.sqrt (C.coeff i q).det)
    (fun i => Real.continuous_sqrt.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn (C.continuousOn i)))
    (fun i q hq => Real.sqrt_pos.2 (C.posDef i q hq).det_pos) ?_
  intro i j q hq
  rw [C.change_coordinates i j q hq, linearDensity_det_change_coordinates
    _ _ (jacobian_det_pos_on_overlap hc horient i j q hq)]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The quadratic weak flux for compatible chart sections against the given
conductivity density and partition. -/
noncomputable def surfaceDensityFlux (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (u w : (toSobolevChartFamily c hc horient).Sections (p := 2)) : ℝ :=
  let a := toSobolevChartFamily c hc horient
  ∑ i, ∫ q, ρ i ((c i).coordinates.symm q) *
    (WithLp.ofLp (W1p.gradient (w i) q) ⬝ᵥ C.coeff i q *ᵥ
      WithLp.ofLp (W1p.gradient (u i) q)) ∂a.chartMeasure i

theorem surfaceDensityFlux_eq_quadraticMetricFlux
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c) {σ : M → ℝ}
    (hσ : ∀ i q, q ∈ (c i).domain → σ ((c i).coordinates.symm q) = Real.sqrt (C.coeff i q).det)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (u w : (toSobolevChartFamily c hc horient).Sections (p := 2)) :
    let a := toSobolevChartFamily c hc horient
    a.metricFluxIntegral (C.realizingMetric hc horient g).coeff
      (fun i q => ρ i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)) u w =
      surfaceDensityFlux hc horient C ρ u w := by
  dsimp only
  unfold SobolevChartFamily.metricFluxIntegral surfaceDensityFlux
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (c i).domain.isOpen.measurableSet] with q hq
  have hq' := (c i).domain_subset_coordinateClosure (hc i) hq
  rw [mul_assoc, hσ i q hq]
  change _ * (Real.sqrt (C.coeff i q).det * fluxPair _ (linearDensityMetric _ _) _ _) = _
  norm_num only [ENNReal.toReal_ofNat]
  rw [weighted_fluxPair_two_linearDensityMetric (g.posDef i q hq') (C.posDef i q hq')]

section

variable [CompactSpace M] [PreconnectedSpace M]

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Each fractional boundary datum has a unique quadratic weak solution
and current for a positive continuous surface conductivity density. -/
theorem existsUnique_surfaceDensity_solution_current
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ₀ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ₀ : ρ₀.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := 2) c hc) :
    let a := toSobolevChartFamily c hc horient
    let T := surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) (by simp)
    ∃ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ,
      ρ.IsSubordinate (fun i => (c i).source) ∧
      ∃! u : a.compatibleSubmodule (p := 2) (by simp),
        T u = f ∧
        (∀ w : a.compatibleSubmodule (p := 2) (by simp), T w = 0 →
          surfaceDensityFlux hc horient C ρ u.1 w.1 = 0) ∧
        ∃! Λ : BoundaryTraceSpace (p := 2) c hc →L[ℝ] ℝ,
          ∀ w : a.compatibleSubmodule (p := 2) (by simp),
            Λ (T w) = surfaceDensityFlux hc horient C ρ u.1 w.1 := by
  intro a T
  obtain ⟨σ, hσ, hσpos, hσcoord⟩ := exists_surfaceDensityWeight hc horient C ρ₀ hρ₀
  obtain ⟨ρ, hρ, hu⟩ := existsUnique_surfaceWeakSolution_traceFiber (p := 2)
    (by norm_num) (by simp) c hc horient (C.realizingMetric hc horient g) σ hσ hσpos
    hinner root hroot f
  refine ⟨ρ, hρ, ?_⟩
  let part := surfaceWeightedPartition c hc horient (C.realizingMetric hc horient g) σ ρ hρ
  have hflux (u w : a.Sections (p := 2)) :
      a.metricFluxIntegral part.metric part.weighted u w = surfaceDensityFlux hc horient C ρ u w :=
    surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσcoord ρ u w
  dsimp only [a, part] at hflux
  simpa only [hflux] using hu

end

#print axioms existsUnique_surfaceDensity_solution_current

end PLaplaceGenus
