import SurfaceChartPullback
import SurfaceTraceCoordinates
import SurfaceGlobalBoundaryLift
import TraceEquivalence

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

section

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
  (e : M ≃ₜ N) (c : ι → RelativelyCompactSurfaceChart N)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) N)
  (hc' : ∀ i, ((c i).pullbackChart e).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (hpullorient : ∀ i j, ∀ q ∈ (((c i).pullbackChart e).coordinateChange ((c j).pullbackChart e)).source,
    0 < (fderivWithin ℝ (((c i).pullbackChart e).coordinateChange ((c j).pullbackChart e))
      (((c i).pullbackChart e).coordinateChange ((c j).pullbackChart e)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "d" => (fun i => pullbackChart (c i) e)
local notation "V" => (SobolevChartFamily.compatibleSubmodule (toSobolevChartFamily c hc horient) hpTop)
local notation "W" => (SobolevChartFamily.compatibleSubmodule (toSobolevChartFamily d hc' hpullorient) hpTop)

set_option maxHeartbeats 1500000 in
private theorem compatibleSubmodule_pullbackChart
    (hInterior : e ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M) :
    V = W := by
  let a := toSobolevChartFamily c hc horient
  let b := toSobolevChartFamily d hc' hpullorient
  have hs (i j : ι) : (b.overlapSource i j : Set ChartPlane) = a.overlapSource i j :=
    (c i).pullbackChart_overlapInterior (c j) e hInterior
  have hf (i j : ι) : (b.transition i j).toFun = (a.transition i j).toFun := by
    funext q
    exact (c i).pullbackChart_coordinateChange_apply (c j) e q
  apply Submodule.ext
  intro u
  constructor
  · intro hu
    apply b.mem_compatibleSubmodule_of_value_overlap hpTop u
    intro i j
    rw [hs i j, hf i j]
    exact a.value_overlap_of_compatible hpTop u hu i j
  · intro hu
    apply a.mem_compatibleSubmodule_of_value_overlap hpTop u
    intro i j
    rw [← hs i j, ← hf i j]
    exact b.value_overlap_of_compatible hpTop u hu i j

/-- In transported charts the bulk Sobolev equivalence keeps the chart functions. -/
noncomputable def pullbackChartSobolevEquiv
    (hInterior : e ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M) : V ≃L[ℝ] W :=
  ContinuousLinearEquiv.ofEq _ _
    (compatibleSubmodule_pullbackChart e c hc hc' horient hpullorient hpTop hInterior)

@[simp]
theorem pullbackChartSobolevEquiv_apply
    (hInterior : e ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M)
    (u : V) (i : ι) :
    (pullbackChartSobolevEquiv e c hc hc' horient hpullorient hpTop hInterior u).1 i = u.1 i := rfl

variable [Fintype ι] [CompactSpace M] [CompactSpace N]
variable (hp : 1 < p)

local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "S" => surfaceBoundaryTraceL d hc' hpullorient hp hpTop

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The transported atlas preserves the trace, in the same tangential
coordinates on the two surfaces. -/
theorem exists_pullbackChartTraceEquiv
    (hInterior : e ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hcover' : (⋃ i, ((c i).pullbackChart e).innerSource) = univ) :
    let E := pullbackChartSobolevEquiv e c hc hc' horient hpullorient hpTop hInterior
    ∃ D : BoundaryTraceSpace (p := p) c hc ≃L[ℝ] BoundaryTraceSpace (p := p) d hc',
      (∀ u, D (T u) = S (E u)) ∧
      ∀ f i, (boundaryTraceCoordinatesL (p := p) d hc' (D f) i : ℝ → ℝ)
        =ᵐ[volume.restrict (c i).innerBoundaryWindow]
          (boundaryTraceCoordinatesL (p := p) c hc f i : ℝ → ℝ) := by
  intro E
  have heq (u : V) (i : ι) :
      (((c i).pullbackChart e).chartFractionalTraceL hp hpTop ((E u).1 i)) =
        (c i).chartFractionalTraceL hp hpTop (u.1 i) := rfl
  have hwin (i : ι) : ((c i).pullbackChart e).innerBoundaryWindow = (c i).innerBoundaryWindow :=
    (c i).pullbackChart_innerBoundaryWindow e
  have hK (u : V) : S (E u) = 0 ↔ T u = 0 := by
    rw [surfaceBoundaryTraceL_eq_zero_iff_windows d hc' hpullorient hp hpTop (E u),
      surfaceBoundaryTraceL_eq_zero_iff_windows c hc horient hp hpTop u]
    simp only [heq, hwin]
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL c hc horient hp hpTop hcover
  obtain ⟨Q, hQ⟩ := exists_surfaceBoundaryTrace_rightInverseL d hc' hpullorient hp hpTop hcover'
  obtain ⟨D, hD⟩ :=
    @exists_traceEquiv_of_kernel ↥V ↥W (BoundaryTraceSpace (p := p) c hc)
      (BoundaryTraceSpace (p := p) d hc')
      (V).addCommGroup (V).module inferInstance (W).addCommGroup (W).module inferInstance
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance E T S R Q hR hQ hK
  refine ⟨D, hD, fun f i => ?_⟩
  have hD' : D f = S (E (R f)) := (congrArg D (hR f)).symm.trans (hD (R f))
  have hS := coe_surfaceBoundaryTraceL_ae d hc' hpullorient hp hpTop (E (R f)) i
  rw [heq] at hS
  have hT := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop (R f) i
  rw [hR f] at hT
  rw [hD']
  exact Filter.EventuallyEq.trans (ae_mono (Measure.restrict_mono_set volume (hwin i).ge) hS) hT.symm

end

#print axioms pullbackChartSobolevEquiv
#print axioms exists_pullbackChartTraceEquiv

end PLaplaceGenus.RelativelyCompactSurfaceChart
