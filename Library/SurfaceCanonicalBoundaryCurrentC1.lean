import SurfaceCanonicalSmoothTraceMinimizerC1
import SurfaceSmoothBoundaryDatumLift
import SurfaceContinuousTracePointwiseEquality

noncomputable section

set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 240000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped BigOperators ContDiff ENNReal Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "HS" => 𝓡∂ 2
local notation "H" => EuclideanHalfSpace 2
local notation "IR" => 𝓘(ℝ,ℝ)
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((HS).boundary M)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Nonempty (Bd M)]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas H M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := ENNReal.ofReal p) a ENNReal.ofReal_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
local notation "Trace" => BoundaryTraceSpace (p := ENNReal.ofReal p) c hc

/-- A smooth intrinsic boundary voltage yields the actual weak
minimizer, its global C¹ representative with pointwise boundary values,
and the full continuous trace functional of that very solution. -/
theorem exists_canonicalBoundaryCurrentC1
    (hCover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hRoot : (c root).center.val 0 = 0)
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (weight : M → ℝ) (hWeight : ContMDiff HS IR ∞ weight) (hPos : ∀ x, 0 < weight x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (b : C^∞⟮𝓡 1, Bd M; IR, ℝ⟯) :
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c hc ho g₀ weight ρ hρ
    let bulk (u : V) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (u.val i) x
    ∃ (u : V) (F : M → ℝ) (Λ : Trace →L[ℝ] ℝ),
      ContMDiff HS IR 1 F ∧
      (∀ x : Bd M, F x.val = b x) ∧
      (∀ i, (W1p.value (u.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i] F ∘ (c i).coordinates.symm) ∧
      (∀ w : V, T w = T u → bulk u ≤ bulk w) ∧
      (∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0) ∧
      (∀ w : V, Λ (T w) = (a).metricFluxIntegral part.metric part.weighted u.val w.val) := by
  intro g₀ part bulk
  obtain ⟨φ,hφ,_,hφb⟩ := exists_smoothBoundaryDatum_lift_supported (U := univ) b.contMDiff
    isOpen_univ (subset_univ _)
  obtain ⟨z,hz,_⟩ := existsUnique_smoothAtlasSection (p := ENNReal.ofReal p)
    c hc ho ENNReal.ofReal_ne_top hφ
  obtain ⟨u,F,hTu,_,hMin,hWeak,hF,hRead⟩ :=
    exists_canonicalSmoothTrace_minimizerC1 c hc ho hp hCover root hRoot
      g hWeight hPos ρ hρ hφ z hz
  obtain ⟨Λ,hΛ,_⟩ := existsUnique_surfaceBoundaryCurrent_of_weak
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top c hc ho
    g₀ weight hWeight.continuous hPos ρ hρ hCover u hWeak
  have hBoundary := continuousSurface_eqOn_boundary_of_sameTrace c hc ho ENNReal.ofReal_ne_top
    (ENNReal.one_lt_ofReal.mpr hp) hCover u z hTu hF.continuous hφ.continuous hRead hz
  exact ⟨u,F,Λ,hF,fun x => (hBoundary x.property).trans (hφb x),hRead,
    fun w hw => hMin w (hw.trans hTu),hWeak,hΛ⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_canonicalBoundaryCurrentC1
