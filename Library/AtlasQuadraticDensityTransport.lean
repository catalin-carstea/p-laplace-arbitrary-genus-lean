import AtlasSingularConductivityGraph
import ConductivityCoordinates
import PartitionIntegral

open Filter MeasureTheory Set Matrix TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal BigOperators

noncomputable section

namespace PLaplaceGenus

namespace SobolevChartFamily

variable {ι : Type*} (a : SobolevChartFamily ι)

theorem gradient_coordinates_of_compatible {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : a.compatibleSubmodule (p := p) hp) (i j : ι) :
    let φ := a.transition i j
    ∀ᵐ x ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
      WithLp.ofLp (W1p.gradient (u.val j) (φ.toFun x)) =
        (φ.jacobianMatrix x)⁻¹ᵀ *ᵥ WithLp.ofLp (W1p.gradient (u.val i) x) := by
  intro φ
  have hs := W1p.gradient_restrictL_ae (a.source_le i j) (u.val i)
  have ht := W1p.gradient_restrictL_ae (a.target_le i j) (u.val j)
  rw [(a.mem_compatibleSubmodule hp u.val).1 u.property i j] at hs
  have ht' : ∀ᵐ x ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
      W1p.gradient (W1p.restrictL (a.target_le i j) (u.val j)) (φ.toFun x) =
        W1p.gradient (u.val j) (φ.toFun x) := by
    have hb (x) (hx : x ∈ (a.overlapSource i j : Set ChartPlane)) :
        φ.jacobianLower ≤ |(fderiv ℝ φ.toFun x).det| :=
      (φ.jacobian_bound x hx).trans (le_abs_self _)
    refine ae_comp_of_map_absolutelyContinuous
      (P := fun x => W1p.gradient (W1p.restrictL (a.target_le i j) (u.val j)) x =
        W1p.gradient (u.val j) x)
      (φ.differentiableOn.continuousOn.aemeasurable (a.overlapSource i j).isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume (a.overlapSource i j).isOpen φ.differentiableOn
          φ.injectiveOn φ.mapsTo φ.jacobianLower_pos hb)) ht
  filter_upwards [hs, ht', φ.gradient_coordinates hp (W1p.restrictL (a.target_le i j) (u.val j))]
    with x hsx htx hφx
  rw [← htx, hφx, hsx]

set_option maxHeartbeats 1800000 in
/-- Transport a scalar density across a partition, restricted to the
overlaps with a fixed chart. This equality also holds for signed data. -/
theorem chart_density_integral_eq_sum_overlaps [Fintype ι]
    (part : a.WeightedPartition) (F : ι → ChartPlane → ℝ)
    (hCov : ∀ i j, let φ := a.transition i j
      ∀ᵐ x ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
        F j (φ.toFun x) = (φ.jacobianMatrix x).det⁻¹ * F i x)
    (hI : ∀ j, Integrable (fun x => part.weighted j x * F j x) (a.chartMeasure j))
    (i : ι) :
    Integrable (fun x => part.original i x * F i x) (a.chartMeasure i) ∧
    (∫ x, part.original i x * F i x ∂a.chartMeasure i) =
      ∑ j, ∫ x in (a.overlapTarget i j : Set ChartPlane), part.weighted j x * F j x := by
  have htransport (j : ι) :
    IntegrableOn (fun x => part.transported i j x * F i x) (a.overlapSource i j : Set ChartPlane) ∧
      (∫ x in (a.overlapSource i j : Set ChartPlane), part.transported i j x * F i x) =
        ∫ x in (a.overlapTarget i j : Set ChartPlane), part.weighted j x * F j x := by
    let φ := a.transition i j
    let S := a.overlapSource i j
    let R := a.overlapTarget i j
    let f := fun x => part.transported i j x * F i x
    let g := fun x => part.weighted j x * F j x
    have hcov : ∀ᵐ x ∂volume.restrict (S : Set ChartPlane),
        g (φ.toFun x) = (fderiv ℝ φ.toFun x).det⁻¹ * f x := by
      filter_upwards [hCov i j, part.weight_overlap i j] with x hx hwt
      change F j (φ.toFun x) = (φ.jacobianMatrix x).det⁻¹ * F i x at hx
      change part.weighted j (φ.toFun x) = part.transported i j x at hwt
      unfold f g
      rw [hx, hwt, φ.jacobianMatrix_det]
      ring
    have hD (x) (hx : x ∈ (S : Set ChartPlane)) :
        HasFDerivWithinAt φ.toFun (fderiv ℝ φ.toFun x) S x :=
      ((φ.differentiableOn.differentiableAt (S.isOpen.mem_nhds hx)).hasFDerivAt).hasFDerivWithinAt
    have hJ (x) (hx : x ∈ (S : Set ChartPlane)) : 0 < (fderiv ℝ φ.toFun x).det :=
      φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)
    have h₀ : IntegrableOn g (R : Set ChartPlane) := (hI j).mono_measure
      (Measure.restrict_mono_set volume (a.target_le i j))
    have hIe := integrableOn_image_iff_of_coordinate_density volume S.isOpen.measurableSet
      (D := fun x => fderiv ℝ φ.toFun x) hD φ.injectiveOn hJ f g hcov
    have hInt := integral_image_eq_of_coordinate_density volume S.isOpen.measurableSet
      (D := fun x => fderiv ℝ φ.toFun x) hD φ.injectiveOn hJ f g hcov
    have he : φ.toFun '' (S : Set ChartPlane) = (R : Set ChartPlane) := φ.image_eq
    rw [he] at hIe hInt
    exact ⟨hIe.mp h₀, hInt.symm⟩
  obtain ⟨hJI, hEq⟩ := integral_finite_partition volume (a.domain i : Set ChartPlane)
    (fun j => (a.overlapSource i j : Set ChartPlane)) (part.transported i) (F i) (part.original i)
    (fun j => (a.overlapSource i j).isOpen.measurableSet) (a.source_le i)
    (part.sum_weight i) (fun j => (htransport j).1)
  exact ⟨hJI, hEq.trans (Finset.sum_congr rfl fun j _ => (htransport j).2)⟩

/-- A signed scalar density supported on the overlaps with one chart
has equal partitioned and unpartitioned integrals. -/
theorem chart_density_eq_sum_weighted_of_supported [Fintype ι]
    (part : a.WeightedPartition) (F : ι → ChartPlane → ℝ)
    (hCov : ∀ i j, let φ := a.transition i j
      ∀ᵐ x ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
        F j (φ.toFun x) = (φ.jacobianMatrix x).det⁻¹ * F i x)
    (hI : ∀ j, Integrable (fun x => part.weighted j x * F j x) (a.chartMeasure j))
    (i : ι)
    (hz : ∀ j, ∀ᵐ x ∂a.chartMeasure j,
      x ∉ (a.overlapTarget i j : Set ChartPlane) → part.weighted j x * F j x = 0) :
    (∫ x, part.original i x * F i x ∂a.chartMeasure i) =
      ∑ j, ∫ x, part.weighted j x * F j x ∂a.chartMeasure j := by
  rw [(a.chart_density_integral_eq_sum_overlaps part F hCov hI i).2]
  apply Finset.sum_congr rfl
  intro j _
  have h := setIntegral_eq_integral_of_ae_compl_eq_zero (hz j)
  rwa [SobolevChartFamily.chartMeasure, Measure.restrict_restrict_of_subset (a.target_le i j)] at h

/-- Transport a nonnegative scalar density, with inverse Jacobian
covariance, across a partition of the actual Sobolev atlas.
A chart's full unpartitioned cost is bounded by the sum, with equality
whenever the weighted densities vanish off overlaps with that chart. -/
theorem chart_density_le_sum_weighted [Fintype ι]
    (part : a.WeightedPartition) (F : ι → ChartPlane → ℝ)
    (hCov : ∀ i j, let φ := a.transition i j
      ∀ᵐ x ∂volume.restrict (a.overlapSource i j : Set ChartPlane),
        F j (φ.toFun x) = (φ.jacobianMatrix x).det⁻¹ * F i x)
    (hI : ∀ j, Integrable (fun x => part.weighted j x * F j x) (a.chartMeasure j))
    (hN : ∀ j, ∀ᵐ x ∂a.chartMeasure j, 0 ≤ part.weighted j x * F j x)
    (i : ι) :
    let E := ∑ j, ∫ x, part.weighted j x * F j x ∂a.chartMeasure j
    let J := ∫ x, part.original i x * F i x ∂a.chartMeasure i
    Integrable (fun x => part.original i x * F i x) (a.chartMeasure i) ∧
    J ≤ E ∧
    ((∀ j, ∀ᵐ x ∂a.chartMeasure j,
      x ∉ (a.overlapTarget i j : Set ChartPlane) → part.weighted j x * F j x = 0) → J = E) := by
  intro E J
  obtain ⟨hJI, hEq'⟩ := a.chart_density_integral_eq_sum_overlaps part F hCov hI i
  refine ⟨hJI, ?_, a.chart_density_eq_sum_weighted_of_supported part F hCov hI i⟩
  change (∫ x, part.original i x * F i x ∂a.chartMeasure i) ≤ E
  rw [hEq']
  exact Finset.sum_le_sum fun j _ => setIntegral_mono_set
    (hI j) (hN j) (ae_of_all _ (fun _ h => a.target_le i j h))

end SobolevChartFamily

/-- Diagonal conductivity density with both covectors transported. -/
theorem conductivity_quadratic_change_coordinates (p : ℝ) (P G : Mat₂) (v z : Covector)
    (hP : 0 < P.det) :
    let w := P⁻¹ᵀ *ᵥ z
    w ⬝ᵥ conductivity p (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) *ᵥ w =
      P.det⁻¹ * (z ⬝ᵥ conductivity p G v *ᵥ z) := by
  intro w
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.ne'
  have hleft : Pᵀ * P⁻¹ᵀ = 1 := by
    rw [← transpose_mul, P.nonsing_inv_mul hunit, transpose_one]
  rw [conductivity_change_coordinates _ _ _ _ hP, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  change (P⁻¹ᵀ *ᵥ z) ⬝ᵥ (P * conductivity p G v * Pᵀ) *ᵥ (P⁻¹ᵀ *ᵥ z) = _
  rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hleft, mul_one,
    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hleft, one_mulVec]

end PLaplaceGenus

#print axioms PLaplaceGenus.SobolevChartFamily.chart_density_le_sum_weighted
#print axioms PLaplaceGenus.conductivity_quadratic_change_coordinates
