import SurfaceDensityStrongWeak
import SurfaceFluxPartition
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set Matrix TauCeti TopologicalSpace
open scoped NNReal ENNReal Manifold ContDiff BigOperators Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp

local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite

/-- The quadratic weak solution at zero trace is the zero Sobolev section,
for the caller's choice of subordinate partition. -/
theorem surfaceDensityWeak_eq_zero_of_trace_zero
    (C : SurfaceConductivityDensity c) (g : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : U) (hu : T u = 0)
    (hweak : ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0) :
    u = 0 := by
  let G := C.realizingMetric hc horient g
  obtain ⟨σ, hσ, hσpos, hσco⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
  obtain ⟨θ, hθ, u₀, _, huuniq⟩ :=
    existsUnique_surfaceDensity_solution_current hc horient C g hcover root hroot ρ hρ 0
  let partρ := surfaceWeightedPartition c hc horient G σ ρ hρ
  let partθ := surfaceWeightedPartition c hc horient G σ θ hθ
  have hFR (v w : U) :
      (a).metricFluxIntegral partρ.metric partρ.weighted v.val w.val =
        surfaceDensityFlux hc horient C ρ v.val w.val :=
    surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσco ρ v.val w.val
  have hFT (v w : U) :
      (a).metricFluxIntegral partθ.metric partθ.weighted v.val w.val =
        surfaceDensityFlux hc horient C θ v.val w.val :=
    surfaceDensityFlux_eq_quadraticMetricFlux hc horient C g hσco θ v.val w.val
  have hθweak (w : U) (hw : T w = 0) : surfaceDensityFlux hc horient C θ u.val w.val = 0 := by
    rw [← hFT, ← surface_metricFlux_partition_independent_of_continuous c hc horient oneLT twoFinite
      G σ hσ (fun x => (hσpos x).le) ρ θ hρ hθ u w, hFR]
    exact hweak w hw
  have hzero (w : U) : surfaceDensityFlux hc horient C θ (0 : U).val w.val = 0 := by
    unfold surfaceDensityFlux
    apply Finset.sum_eq_zero
    intro i _
    apply integral_eq_zero_of_ae
    have hz : (W1p.gradient (0 : W1p volume (c i).domain 2) : ChartPlane → ChartPlane) =ᵐ[(a).chartMeasure i] 0 := by
      have hz' : W1p.gradient (0 : W1p volume (c i).domain 2) = 0 :=
        map_zero (W1p.gradientL : W1p volume (c i).domain 2 →L[ℝ]
          Lp ChartPlane 2 (volume.restrict ((c i).domain : Set ChartPlane)))
      rw [hz']
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hz] with q hq
    change _ * (WithLp.ofLp (W1p.gradient (w.val i) q) ⬝ᵥ
      (C.coeff i q *ᵥ WithLp.ofLp (W1p.gradient (0 : W1p volume (c i).domain 2) q))) = 0
    rw [hq]
    simp
  have hCurrent (v : U)
      (hv : ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C θ v.val w.val = 0) :
      ∃! Λ : BoundaryTraceSpace (p := 2) c hc →L[ℝ] ℝ, ∀ w : U,
        Λ (T w) = surfaceDensityFlux hc horient C θ v.val w.val := by
    have hm (w : U) (hw : T w = 0) :
      (a).metricFluxIntegral partθ.metric partθ.weighted v.val w.val = 0 :=
      (hFT v w).trans (hv w hw)
    have h := existsUnique_surfaceBoundaryCurrent_of_weak oneLT twoFinite c hc horient
      G σ hσ hσpos θ hθ hcover v hm
    change ∃! Λ : BoundaryTraceSpace (p := 2) c hc →L[ℝ] ℝ, ∀ w : U,
      Λ (T w) = (a).metricFluxIntegral partθ.metric partθ.weighted v.val w.val at h
    simpa only [hFT] using h
  exact (huuniq u ⟨hu, hθweak, hCurrent u hθweak⟩).trans
    (huuniq 0 ⟨map_zero T, fun w _ => hzero w, hCurrent 0 (fun w _ => hzero w)⟩).symm

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceDensityWeak_eq_zero_of_trace_zero
