import SurfaceVolumeForcing
import SurfacePiola
import AtlasQuadraticDensityTransport

noncomputable section

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 155000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TauCeti Matrix
open scoped NNReal ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local notation "a" => toSobolevChartFamily c hc horient

/-- Integrating a continuous signed scalar field supported in one chart
with the surface reference volume reduces to the unpartitioned integral
in that chart. -/
theorem surfaceScalarDensity_eq_single_chart_of_support
    (reference : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : Continuous f)
    (j : ι) (hs : tsupport f ⊆ (c j).source) :
    let V (i : ι) (x : ChartPlane) :=
      Real.sqrt (reference.coeff i x).det * f ((c i).coordinates.symm x)
    (∑ i, ∫ x, ρ i ((c i).coordinates.symm x) * V i x ∂(a).chartMeasure i) =
      ∫ x, V j x ∂(a).chartMeasure j := by
  intro V
  let part := surfaceWeightedPartition c hc horient reference (fun _ => 1) ρ hρ
  have hCov (i k : ι) : let φ := (a).transition i k
      ∀ᵐ x ∂volume.restrict ((a).overlapSource i k : Set ChartPlane),
        V k (φ.toFun x) = (φ.jacobianMatrix x).det⁻¹ * V i x := by
    intro φ
    filter_upwards [ae_restrict_mem ((a).overlapSource i k).isOpen.measurableSet] with x hx
    have hpos : 0 < (φ.jacobianMatrix x).det := by
      rw [φ.jacobianMatrix_det]
      exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)
    have hvol : Real.sqrt (reference.coeff k (φ.toFun x)).det =
        (φ.jacobianMatrix x).det⁻¹ * Real.sqrt (reference.coeff i x).det := by
      change Real.sqrt (reference.coeff k ((c i).coordinateChange (c k) x)).det = _
      rw [reference.change_coordinates i k x hx]
      exact metricVolume_change_coordinates hpos
    change Real.sqrt (reference.coeff k (φ.toFun x)).det *
        f ((c k).coordinates.symm ((c i).coordinateChange (c k) x)) = _
    rw [hvol, symm_coordinateChange_eq hx]
    exact mul_assoc .. 
  have hI (i : ι) : Integrable (fun x => part.weighted i x * V i x) ((a).chartMeasure i) := by
    have hi := (c i).continuousOn_coordinateClosure_inverse
    have hρi : ContinuousOn (fun x => ρ i ((c i).coordinates.symm x)) (c i).coordinateClosure :=
      (ρ i).property.continuous.comp_continuousOn hi
    have hvol : ContinuousOn (fun x => Real.sqrt (reference.coeff i x).det) (c i).coordinateClosure :=
      continuousOn_iff_continuous_domRestrict.mpr
        (Real.continuous_sqrt.comp ((reference.continuousOn i).domRestrict.matrix_det))
    have h : ContinuousOn (fun x => part.weighted i x * V i x) (c i).coordinateClosure := by
      simp only [part, surfaceWeightedPartition, mul_one, V]
      exact hρi.mul (hvol.mul (hf.comp_continuousOn hi))
    exact (h.integrableOn_compact (c i).isCompact_coordinateClosure).mono_set ((c i).domain_subset_coordinateClosure (hc i))
  have hzero (i : ι) : ∀ᵐ x ∂(a).chartMeasure i,
      x ∉ (a).overlapTarget j i → part.weighted i x * V i x = 0 := by
    filter_upwards [ae_restrict_mem ((c i).domain).isOpen.measurableSet] with x hx hxnot
    have hzero' : f ((c i).coordinates.symm x) = 0 := by
      by_contra hn
      have hmem := hs (subset_tsupport f hn)
      change x ∈ ((c i).domain : Set ChartPlane) at hx
      rw [← (c i).coordinates_image_source_interior (hc i)] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hs' : z ∈ (c i).coordinates.source := by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hz.1
      rw [(c i).coordinates.left_inv hs'] at hmem
      exact hxnot ⟨z, ⟨⟨hz.1, hmem⟩, hz.2⟩, rfl⟩
    change part.weighted i x * (Real.sqrt (reference.coeff i x).det * f ((c i).coordinates.symm x)) = 0
    rw [hzero', mul_zero, mul_zero]
  have hs' := ((a).chart_density_eq_sum_weighted_of_supported part V hCov hI j hzero).symm
  simpa only [part, surfaceWeightedPartition, mul_one, one_mul] using hs'

#print axioms surfaceScalarDensity_eq_single_chart_of_support

end PLaplaceGenus.DirichletHolder
