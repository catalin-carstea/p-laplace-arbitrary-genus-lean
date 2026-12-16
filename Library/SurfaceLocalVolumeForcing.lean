import SurfaceLocalScalarDensity

noncomputable section

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 140000

open Filter Set Function MeasureTheory TauCeti
open scoped NNReal ENNReal ContDiff Manifold BigOperators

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
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a (by simp)

/-- A surface Hölder forcing paired with a chart-supported test has its
unpartitioned reference-volume pairing in that chart. -/
theorem surfaceVolumeForcing_eq_single_chart_of_supported_test
    (reference : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (w : U)
    (j : ι) {ψ : M → ℝ} (hψ : Continuous ψ) (hψs : tsupport ψ ⊆ (c j).source)
    (hw : ∀ i, (W1p.value (w.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      ψ ∘ (c i).coordinates.symm) :
    (∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
        W1p.value (w.val i) x ∂(a).chartMeasure i) =
      ∫ x, Real.sqrt (reference.coeff j x).det *
        domainRead (c j).coordinateClosure (F.val j) x *
        ψ ((c j).coordinates.symm x) ∂(a).chartMeasure j := by
  let f := surfaceHolderValue c hcover F
  let d (i : ι) (x : ChartPlane) :=
    Real.sqrt (reference.coeff i x).det * (f * ψ) ((c i).coordinates.symm x)
  have hf : Continuous f := continuous_surfaceHolderValue c hcover F
  have hs : tsupport (f * ψ) ⊆ (c j).source := tsupport_mul_subset_right.trans hψs
  have htransport : (∑ i, ∫ x, ρ i ((c i).coordinates.symm x) * d i x ∂(a).chartMeasure i) =
      ∫ x, d j x ∂(a).chartMeasure j :=
    surfaceScalarDensity_eq_single_chart_of_support hc horient reference ρ hρ (hf.mul hψ) j hs
  have hs' (i : ι) (x : ChartPlane) (hx : x ∈ (c i).domain) :
      f ((c i).coordinates.symm x) = domainRead (c i).coordinateClosure (F.val i) x := by
    rw [domainRead_of_mem _ _ ((c i).domain_subset_coordinateClosure (hc i) hx)]
    exact surfaceHolderValue_apply_coordinates c hcover F i ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩
  calc
    _ = ∑ i, ∫ x, ρ i ((c i).coordinates.symm x) * d i x ∂(a).chartMeasure i := by
      apply Finset.sum_congr rfl
      intro i _
      apply integral_congr_ae
      filter_upwards [hw i, ae_restrict_mem ((c i).domain.isOpen.measurableSet)] with x he hx
      change W1p.value (w.val i) x = ψ ((c i).coordinates.symm x) at he
      rw [he]
      change (ρ i ((c i).coordinates.symm x) * Real.sqrt (reference.coeff i x).det *
        domainRead (c i).coordinateClosure (F.val i) x) * ψ ((c i).coordinates.symm x) =
        ρ i ((c i).coordinates.symm x) * (Real.sqrt (reference.coeff i x).det *
          (f ((c i).coordinates.symm x) * ψ ((c i).coordinates.symm x)))
      rw [hs' i x hx]
      ring
    _ = _ := htransport.trans (integral_congr_ae (by
      filter_upwards [ae_restrict_mem ((c j).domain.isOpen.measurableSet)] with x hx
      change Real.sqrt (reference.coeff j x).det *
          (f ((c j).coordinates.symm x) * ψ ((c j).coordinates.symm x)) = _
      rw [hs' j x hx, mul_assoc]))

#print axioms surfaceVolumeForcing_eq_single_chart_of_supported_test

end PLaplaceGenus.DirichletHolder
