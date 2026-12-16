import SurfaceQuadraticDensity
import ConductivityEllipticity
import ConductivityContinuity
import ConductivityCoordinates
import SurfaceDifferentials

open Matrix Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- Nonvanishing continuous chart covectors representing a single background differential. -/
structure NoncriticalCovectors (c : ι → RelativelyCompactSurfaceChart M) where
  value : ι → ChartPlane → Covector
  continuousOn : ∀ i, ContinuousOn (value i) (c i).coordinateClosure
  ne_zero : ∀ i q, q ∈ (c i).coordinateClosure → value i q ≠ 0
  change_coordinates : ∀ i j q, q ∈ (c i).overlapInterior (c j) →
    let J := euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q)
    value j ((c i).coordinateChange (c j) q) = J⁻¹ᵀ *ᵥ value i q

/-- The linearized flux density for a weighted background differential. -/
noncomputable def linearizedChartDensity (p : ℝ) (g : SurfaceMetricInCharts c)
    (σ : M → ℝ) (v : NoncriticalCovectors c) (i : ι) (q : ChartPlane) : Mat₂ :=
  σ ((c i).coordinates.symm q) • conductivity p (g.coeff i q) (v.value i q)

theorem linearizedChartDensity_posDef (hp : 1 < p) (g : SurfaceMetricInCharts c)
    {σ : M → ℝ} (hσpos : ∀ x, 0 < σ x) (v : NoncriticalCovectors c)
    (i : ι) (q : ChartPlane) (hq : q ∈ (c i).coordinateClosure) :
    (linearizedChartDensity p g σ v i q).PosDef :=
  (conductivity_posDef hp (g.posDef i q hq) (v.ne_zero i q hq)).smul (hσpos _)

theorem linearizedChartDensity_continuousOn (p : ℝ) [T2Space M] (g : SurfaceMetricInCharts c)
    {σ : M → ℝ} (hσ : Continuous σ) (v : NoncriticalCovectors c) (i : ι) :
    ContinuousOn (linearizedChartDensity p g σ v i) (c i).coordinateClosure := by
  exact (hσ.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse).smul
    (continuousOn_conductivity_comp p (g.continuousOn i) (v.continuousOn i)
      (g.posDef i) (v.ne_zero i))

theorem linearizedChartDensity_change_coordinates (p : ℝ) (g : SurfaceMetricInCharts c)
    (σ : M → ℝ) (v : NoncriticalCovectors c) (i j : ι) (q : ChartPlane)
    (hq : q ∈ (c i).overlapInterior (c j))
    {J : Mat₂} (hJ : J = euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c j)) q))
    (hdet : 0 < J.det) :
    linearizedChartDensity p g σ v j ((c i).coordinateChange (c j) q) =
      J.det⁻¹ • (J * linearizedChartDensity p g σ v i q * Jᵀ) := by
  subst J
  unfold linearizedChartDensity
  rw [symm_coordinateChange_eq hq, g.change_coordinates i j q hq, v.change_coordinates i j q hq,
    conductivity_change_coordinates _ _ _ _ hdet, Matrix.mul_smul, Matrix.smul_mul,
    smul_comm (σ ((c i).coordinates.symm q))]

variable [T2Space M] [IsManifold (𝓡∂ 2) ∞ M]
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

/-- The linearized operator of a noncritical covector field is a positive
continuous conductivity density. -/
noncomputable def SurfaceConductivityDensity.linearized {p : ℝ} (hp : 1 < p)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (v : NoncriticalCovectors c) : SurfaceConductivityDensity c where
  coeff := linearizedChartDensity p g σ v
  continuousOn i := linearizedChartDensity_continuousOn p g hσ v i
  posDef i := linearizedChartDensity_posDef hp g hσpos v i
  change_coordinates i j q hq := by
    let a := toSobolevChartFamily c hc horient
    let J := (a.transition i j).jacobianMatrix q
    have hdet : 0 < J.det := by
      change 0 < ((a.transition i j).jacobianMatrix q).det
      rw [(a.transition i j).jacobianMatrix_det]
      exact (a.transition i j).jacobianLower_pos.trans_le ((a.transition i j).jacobian_bound q hq)
    exact linearizedChartDensity_change_coordinates p g σ v i j q hq rfl hdet

/-- The differential of a smooth noncritical surface function supplies
compatible nonzero continuous chart covectors. -/
noncomputable def NoncriticalCovectors.ofSmoothFunction (f : M → ℝ)
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdf : ∀ x, mfderiv (𝓡∂ 2) (𝓘(ℝ, ℝ)) f x ≠ 0) : NoncriticalCovectors c where
  value i := surfaceChartCovector f (c i)
  continuousOn i := surfaceChartCovector_continuousOn f hf (c i) (hc i)
  ne_zero i _ hq := surfaceChartCovector_ne_zero f hdf (c i) (hc i) hq
  change_coordinates i j q hq := by
    let a := toSobolevChartFamily c hc horient
    have hdet : 0 < ((a.transition i j).jacobianMatrix q).det := by
      rw [(a.transition i j).jacobianMatrix_det]
      exact (a.transition i j).jacobianLower_pos.trans_le ((a.transition i j).jacobian_bound q hq)
    exact surfaceChartCovector_covariant f (c i) (c j) (hc i) (hc j) hq hdet.ne'

#print axioms SurfaceConductivityDensity.linearized
#print axioms NoncriticalCovectors.ofSmoothFunction

end PLaplaceGenus
