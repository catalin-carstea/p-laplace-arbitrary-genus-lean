import SurfaceLinearizedDNQuadraticMinimum
import SurfaceInverseUniquenessInterface
import SurfaceSmoothIntrinsicMetricRead
import SurfaceJetsFromSmooth
import SmoothConductivityReadings
import HolomorphicTraceAnalyticAssembly

/-!
# Reconstruction, task 2: smoothness of the actual linearized densities

The linear measurement step (`exists_commonLinearizedDN_of_equalData`) produces the
linearized densities

  `SurfaceConductivityDensity.linearized hc ho hpR g σ hσ hσpos
     (NoncriticalCovectors.ofC1Representative hc ho F hF hnc)`

from a `C¹` noncritical representative `F` of the background solution. This module
proves that these densities satisfy `SurfaceConductivityDensity.IsSmooth` (entrywise
`C^∞` on every closed chart core, including along the physical face) as soon as the
representative `F`, the weight `σ` and the chart metric are smooth up to the boundary.

* `reconstructionSmooth_linearized_isSmooth` : the general statement for any
  noncritical covector field whose readings are the chart differentials of a smooth
  function.
* `reconstructionSmooth_ofC1Representative_eq_ofSmoothFunction` : for a smooth
  representative the `C¹` covectors used by the linear measurement step are literally
  the smooth covectors `NoncriticalCovectors.ofSmoothFunction`; hence the two
  linearized densities coincide (`reconstructionSmooth_linearized_ofC1_eq_ofSmooth`).
* `reconstructionSmooth_linearized_ofC1Representative_isSmooth` : the actual densities
  of the linear measurement step are smooth.
* `reconstructionSmooth_linearized_ofIntrinsic_isSmooth` : the same with the chart
  metric read from a smooth intrinsic Riemannian metric.

The only input that is not proved here is smoothness of the background representative
itself; see `ReconstructionSmoothBackground`.
-/

noncomputable section

open Set Matrix Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

include hc in
/-- The linearized density of a noncritical covector field whose readings are the chart
differentials of a smooth function is smooth on every closed chart core, provided the
chart metric and the weight are smooth there. -/
theorem reconstructionSmooth_linearized_isSmooth
    {p : ℝ} (hp : 1 < p) (g : SurfaceMetricInCharts c)
    (hg : ∀ i k l, ContDiffOn ℝ ∞ (fun q => g.coeff i q k l) (c i).coordinateClosure)
    {σ : M → ℝ} (hσs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (v : NoncriticalCovectors c) {F : M → ℝ}
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (hv : ∀ i, v.value i = surfaceChartCovector F (c i)) :
    (SurfaceConductivityDensity.linearized hc ho hp g σ hσ hσpos v).IsSmooth c := by
  intro i k l
  have hσi := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσs i
  have hvi (m : Fin 2) : ContDiffOn ℝ ∞ (fun q => v.value i q m) (c i).coordinateClosure := by
    rw [hv i]
    exact contDiffOn_surfaceChartCovector hc i hF m
  have hCi := contDiffOn_conductivity_entry p (hg i) hvi (g.posDef i)
    (fun q hq => v.ne_zero i q hq) k l
  exact hσi.mul hCi

omit [Fintype ι] in
/-- For a smooth representative, the `C¹` covectors of the linear measurement step are
the smooth covectors `NoncriticalCovectors.ofSmoothFunction`. -/
theorem reconstructionSmooth_ofC1Representative_eq_ofSmoothFunction (F : M → ℝ)
    (hF1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F)
    (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) :
    NoncriticalCovectors.ofC1Representative hc ho F hF1 hnc =
      NoncriticalCovectors.ofSmoothFunction hc ho F hF hnc := rfl

omit [Fintype ι] in
/-- Consequently the two linearized densities agree. -/
theorem reconstructionSmooth_linearized_ofC1_eq_ofSmooth {p : ℝ} (hp : 1 < p)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (F : M → ℝ) (hF1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F)
    (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) :
    SurfaceConductivityDensity.linearized hc ho hp g σ hσ hσpos
        (NoncriticalCovectors.ofC1Representative hc ho F hF1 hnc) =
      SurfaceConductivityDensity.linearized hc ho hp g σ hσ hσpos
        (NoncriticalCovectors.ofSmoothFunction hc ho F hF hnc) := rfl

/-- The actual linearized densities of the linear measurement step
(`exists_commonLinearizedDN_of_equalData`, `exists_identifiedLinearizedDN_of_equalData`)
are smooth on the closed chart cores once the background representative, the weight and
the chart metric are smooth up to the boundary. -/
theorem reconstructionSmooth_linearized_ofC1Representative_isSmooth
    {p : ℝ} (hp : 1 < p) (g : SurfaceMetricInCharts c)
    (hg : ∀ i k l, ContDiffOn ℝ ∞ (fun q => g.coeff i q k l) (c i).coordinateClosure)
    {σ : M → ℝ} (hσs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) {F : M → ℝ} (hF1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F)
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) :
    (SurfaceConductivityDensity.linearized hc ho hp g σ hσ hσpos
      (NoncriticalCovectors.ofC1Representative hc ho F hF1 hnc)).IsSmooth c :=
  reconstructionSmooth_linearized_isSmooth hc ho hp g hg hσs hσ hσpos _ hF (fun _ => rfl)

omit [T2Space M] [Fintype ι] in
include hc in
/-- The chart metric read from a smooth intrinsic Riemannian metric is smooth on every
closed chart core, up to the physical face. -/
theorem reconstructionSmooth_ofIntrinsic_coeff_contDiffOn [T2Space M]
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane
      (TangentSpace (𝓡∂ 2) : M → Type _)) (i : ι) (k l : Fin 2) :
    ContDiffOn ℝ ∞
      (fun q => (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric).coeff
        i q k l) (c i).coordinateClosure := by
  have htarget : (c i).coordinateClosure ⊆ (c i).coordinates.target := by
    rintro q ⟨x, hx, rfl⟩
    apply (c i).coordinates.map_source
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
      (c i).compact_closure_source.2 hx
  have h := (contDiffOn_intrinsicChartPlaneMetric_of_smooth g (c i) (hc i)).mono htarget
  exact contDiffOn_pi.mp (contDiffOn_pi.mp h k) l

/-- The actual linearized densities for a smooth intrinsic metric, a smooth positive
weight and a smooth noncritical background representative are smooth. -/
theorem reconstructionSmooth_linearized_ofIntrinsic_isSmooth
    {p : ℝ} (hp : 1 < p)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane
      (TangentSpace (𝓡∂ 2) : M → Type _))
    {σ : M → ℝ} (hσs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) {F : M → ℝ} (hF1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F)
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) :
    (SurfaceConductivityDensity.linearized hc ho hp
      (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ hσ hσpos
      (NoncriticalCovectors.ofC1Representative hc ho F hF1 hnc)).IsSmooth c :=
  reconstructionSmooth_linearized_ofC1Representative_isSmooth hc ho hp _
    (reconstructionSmooth_ofIntrinsic_coeff_contDiffOn hc g) hσs hσ hσpos hF1 hF hnc

/-- Unit weights (the metric recovery case). -/
theorem reconstructionSmooth_linearized_unitWeight_isSmooth
    {p : ℝ} (hp : 1 < p) (g : SurfaceMetricInCharts c)
    (hg : ∀ i k l, ContDiffOn ℝ ∞ (fun q => g.coeff i q k l) (c i).coordinateClosure)
    {F : M → ℝ} (hF1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F)
    (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F) (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) :
    (SurfaceConductivityDensity.linearized hc ho hp g (fun _ => 1) continuous_const
      (fun _ => one_pos) (NoncriticalCovectors.ofC1Representative hc ho F hF1 hnc)).IsSmooth c :=
  reconstructionSmooth_linearized_ofC1Representative_isSmooth hc ho hp g hg contMDiff_const
    continuous_const (fun _ => one_pos) hF1 hF hnc

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionSmooth_linearized_isSmooth
#print axioms PLaplaceGenus.reconstructionSmooth_ofC1Representative_eq_ofSmoothFunction
#print axioms PLaplaceGenus.reconstructionSmooth_linearized_ofC1_eq_ofSmooth
#print axioms PLaplaceGenus.reconstructionSmooth_linearized_ofC1Representative_isSmooth
#print axioms PLaplaceGenus.reconstructionSmooth_ofIntrinsic_coeff_contDiffOn
#print axioms PLaplaceGenus.reconstructionSmooth_linearized_ofIntrinsic_isSmooth
#print axioms PLaplaceGenus.reconstructionSmooth_linearized_unitWeight_isSmooth
