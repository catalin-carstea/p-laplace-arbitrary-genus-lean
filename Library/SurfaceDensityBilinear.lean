import SurfaceQuadraticDensity
import Mathlib.Analysis.Normed.Operator.Bilinear

open Matrix Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff ENNReal BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart TauCeti
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

theorem surfaceDensityFlux_symm (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (u w : (toSobolevChartFamily c hc horient).Sections (p := 2)) :
    surfaceDensityFlux hc horient C ρ u w = surfaceDensityFlux hc horient C ρ w u := by
  unfold surfaceDensityFlux
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet] with q hq
  have hspd := C.posDef i q ((c i).domain_subset_coordinateClosure (hc i) hq)
  have hsym : (C.coeff i q)ᵀ = C.coeff i q :=
    (Matrix.conjTranspose_eq_transpose_of_trivial _).symm.trans hspd.isHermitian.eq
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- The conductivity flux is represented by a bounded symmetric bilinear
form on the product of chart Sobolev spaces. -/
theorem exists_surfaceDensityBilinear (C : SurfaceConductivityDensity c)
    (g : SurfaceMetricInCharts c) {σ : M → ℝ} (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (hσcoord : ∀ i q, q ∈ (c i).domain → σ ((c i).coordinates.symm q) = Real.sqrt (C.coeff i q).det)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let a := toSobolevChartFamily c hc horient
    ∃ B : a.Sections (p := 2) →L[ℝ] a.Sections (p := 2) →L[ℝ] ℝ,
      ∀ u w, B u w = surfaceDensityFlux hc horient C ρ u w := by
  intro a
  let g' := C.realizingMetric hc horient g
  let part := surfaceWeightedPartition c hc horient g' σ ρ hρ
  obtain ⟨fields, hG, hw, hF⟩ := exists_surfaceGradientFields_ae c hc horient (2 : ℝ) (by norm_num)
    g' σ hσ (fun q => (hσpos q).le) ρ hρ
  have hp : 1 < (2 : ℝ≥0∞) := by norm_num
  have hpTop : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  let K (u : a.Sections (p := 2)) := a.fieldFluxL hp hpTop fields u
  have hK (u w : a.Sections (p := 2)) : K u w = surfaceDensityFlux hc horient C ρ u w :=
    (a.fieldFluxL_apply_eq_metricFluxIntegral hp hpTop fields part.metric part.weighted hG hw
      (by simpa only [ENNReal.toReal_ofNat] using hF) u w).trans
      (surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσcoord ρ u w)
  have hsymm (u w : a.Sections (p := 2)) : K u w = K w u := by
    rw [hK, hK, surfaceDensityFlux_symm hc horient C ρ]
  let L : a.Sections (p := 2) →ₗ[ℝ] a.Sections (p := 2) →ₗ[ℝ] ℝ :=
    { toFun := fun u => (K u).toLinearMap
      map_add' := fun u w => by
        ext v
        change K (u + w) v = K u v + K w v
        rw [hsymm (u + w), map_add, hsymm v u, hsymm v w]
      map_smul' := fun t u => by
        ext v
        change K (t • u) v = t • K u v
        rw [hsymm (t • u), map_smul, hsymm v u] }
  let D := a.transformedGradient (p := 2) fields
  have hbound (u : a.Sections (p := 2)) :
      ‖K u‖ ≤ (Fintype.card ι : ℝ) * ‖D‖ * ‖D‖ * ‖u‖ := by
    have hnorm := a.norm_fieldFluxL_le hp hpTop fields u
    norm_num only [ENNReal.toReal_ofNat, sub_self, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hnorm
    have hsum : (∑ i, ‖D u i‖) ≤ (Fintype.card ι : ℝ) * (‖D‖ * ‖u‖) := by
      calc
        _ ≤ ∑ _i : ι, ‖D‖ * ‖u‖ := Finset.sum_le_sum fun i _ =>
          (norm_le_pi_norm (D u) i).trans (D.le_opNorm u)
        _ = _ := by simp [nsmul_eq_mul]
    exact hnorm.trans ((mul_le_mul_of_nonneg_right hsum (norm_nonneg D)).trans_eq (by ring))
  refine ⟨L.mkContinuous₂ ((Fintype.card ι : ℝ) * ‖D‖ * ‖D‖) (fun u w => ?_), hK⟩
  exact ((K u).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hbound u) (norm_nonneg w))

#print axioms exists_surfaceDensityBilinear

end PLaplaceGenus
