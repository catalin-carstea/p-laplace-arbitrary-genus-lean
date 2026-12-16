import SurfaceBoundarySpace
import SurfaceChartLift
import SurfaceBoundaryCutoff
import SurfacePartition
import FractionalCutoff

open Function MeasureTheory Set TauCeti
open scoped ENNReal ContDiff Manifold

namespace PLaplaceGenus

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]
variable {ι : Type*} [Fintype ι] (c : ι → RelativelyCompactSurfaceChart M)
variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

set_option maxHeartbeats 3200000 in
/-- Cut off a boundary trace inside one inner chart window, then extend it
to a Sobolev section in that chart. The chart trace recovers the cutoff
boundary data throughout the window. -/
theorem exists_boundaryWindowLiftL (hp : 1 < p) (hpTop : p ≠ ⊤)
    (i : ι) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηzero : ∀ y ∉ (c i).innerBoundaryWindow, η y = 0) :
    ∃ R : BoundaryTraceSpace (p := p) c hc →L[ℝ] W1p volume (c i).domain p,
      ∀ f, ∀ᵐ y ∂(volume.restrict (c i).innerBoundaryWindow),
        ((c i).chartFractionalTraceL hp hpTop (R f)).1.1 y =
          η y * boundaryTraceCoordinatesL (p := p) c hc f i y := by
  have hpR : 1 < p.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop]
  obtain ⟨A, hA⟩ := exists_fractionalTraceSmoothCutoffL hpR hpTop hη hηc
  obtain ⟨C, hC⟩ := exists_boundaryWindowCutoffL c hc i hηzero A hA
  let R : BoundaryTraceSpace (p := p) c hc →L[ℝ] W1p volume (c i).domain p :=
    ((c i).chartFractionalLiftL hp hpTop).comp C
  let K := compatibleBoundarySubmodule (p := p) c hc
  have hsurj : Surjective (boundaryTraceMkL (p := p) c hc) :=
    @Submodule.mkQ_surjective ℝ ↥K inferInstance K.addCommGroup K.module
      (boundaryNullSubmodule (p := p) c hc)
  refine ⟨R, fun f => ?_⟩
  obtain ⟨v, hv⟩ := hsurj f
  subst f
  have hCv := hC v
  filter_upwards [(c i).chartFractionalTraceL_lift_ae hp hpTop (C (boundaryTraceMkL (p := p) c hc v)),
    ae_restrict_of_ae (s := (c i).innerBoundaryWindow) (hA (v.1 i)),
    coe_boundaryTraceCoordinatesL_mk c hc v i] with y htrace hmul hval
  change ((c i).chartFractionalTraceL hp hpTop
    ((c i).chartFractionalLiftL hp hpTop (C (boundaryTraceMkL (p := p) c hc v)))).1.1 y = _
  rw [htrace, hCv, hmul, hval]

variable [T2Space M] [CompactSpace M]

set_option maxHeartbeats 1600000 in
/-- A partition subordinate to a finite inner-source cover supplies
bounded local lifts of all of its weighted boundary pieces. -/
theorem exists_innerPartition_windowLifts (hcover : (⋃ i, (c i).innerSource) = univ)
    (hp : 1 < p) (hpTop : p ≠ ⊤) :
    ∃ ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ,
      ρ.IsSubordinate (fun i => (c i).innerSource) ∧
      ∀ i, ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
        (∀ y ∉ (c i).innerBoundaryWindow, η y = 0) ∧
        (∀ y ∈ surfaceBoundaryModelPoint ⁻¹' (c i).chart.target,
          η y = ρ i ((c i).chart.symm (surfaceBoundaryModelPoint y))) ∧
        ∃ R : BoundaryTraceSpace (p := p) c hc →L[ℝ] W1p volume (c i).domain p,
          ∀ f, ∀ᵐ y ∂(volume.restrict (c i).innerBoundaryWindow),
            ((c i).chartFractionalTraceL hp hpTop (R f)).1.1 y =
              η y * boundaryTraceCoordinatesL (p := p) c hc f i y := by
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_inner_partition c hcover
  refine ⟨ρ, hρ, fun i => ?_⟩
  obtain ⟨η, hη, hηc, hηzero, hηeq⟩ :=
    exists_surfaceBoundaryChartScalar_cutoff (c i) (hc i) ((ρ i).contMDiff) (hρ i)
  exact ⟨η, hη, hηc, hηzero, hηeq,
    exists_boundaryWindowLiftL c hc hp hpTop i (hη.of_le (by simp)) hηc hηzero⟩

end RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_innerPartition_windowLifts

end PLaplaceGenus
