import SurfaceHolderRange
import SurfaceTraceCurrent
import ClosedHolderJets
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 145000
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory TauCeti
open scoped NNReal ENNReal ContDiff Manifold InnerProductSpace BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite

/-- The local density of an inhomogeneous scalar term against the fixed
reference volume and the subordinate partition. -/
def chartReferenceForcing (reference : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (F : SurfaceHolder c α)
    (i : ι) (x : ChartPlane) : ℝ :=
  ρ i ((c i).coordinates.symm x) * Real.sqrt (reference.coeff i x).det *
    domainRead (c i).coordinateClosure (F.val i) x

/-- Hölder forcing defines a bounded functional on the quadratic atlas
Sobolev space, with the reference volume appearing in the actual chart
integral. -/
theorem exists_surfaceVolumeForcingL
    (reference : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (F : SurfaceHolder c α) :
    ∃ L : U →L[ℝ] ℝ, ∀ u, L u = ∑ i,
      ∫ x, chartReferenceForcing reference ρ F i x * W1p.value (u.val i) x ∂(a).chartMeasure i := by
  let f := chartReferenceForcing reference ρ F
  have hf (i : ι) : MemLp (f i) 2 ((a).chartMeasure i) := by
    let : IsFiniteMeasure ((a).chartMeasure i) :=
      SobolevChartFamily.isFiniteMeasure_restrict_chart (c i).bounded_domain
    have hρ : ContinuousOn (fun x => ρ i ((c i).coordinates.symm x)) (c i).coordinateClosure :=
      ((ρ i).property.continuous.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse)
    have hV : ContinuousOn (fun x => Real.sqrt (reference.coeff i x).det) (c i).coordinateClosure := by
      exact continuousOn_iff_continuous_domRestrict.mpr
        (Real.continuous_sqrt.comp ((reference.continuousOn i).domRestrict.matrix_det))
    have hC : ContinuousOn (f i) (c i).coordinateClosure :=
      (hρ.mul hV).mul (continuousOn_domainRead _ (F.val i).toBoundedContinuousFunction)
    obtain ⟨B, hB⟩ := (c i).isCompact_coordinateClosure.bddAbove_image hC.norm
    refine MemLp.of_bound ((hC.mono ((c i).domain_subset_coordinateClosure (hc i))).aestronglyMeasurable
      (c i).domain.isOpen.measurableSet) B ?_
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact hB ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx, rfl⟩
  let V (i : ι) : U →L[ℝ] Lp ℝ 2 ((a).chartMeasure i) :=
    W1p.valueL.comp ((ContinuousLinearMap.proj i).comp (U).subtypeL)
  let L : U →L[ℝ] ℝ := ∑ i, (innerSL ℝ ((hf i).toLp (f i))).comp (V i)
  refine ⟨L, fun u => ?_⟩
  rw [show L u = ∑ i, ⟪(hf i).toLp (f i), W1p.value (u.val i)⟫_ℝ by
    simp only [L, sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hf i).coeFn_toLp] with x hx
  rw [hx, real_inner_comm]
  rfl

#print axioms exists_surfaceVolumeForcingL

end PLaplaceGenus.DirichletHolder
