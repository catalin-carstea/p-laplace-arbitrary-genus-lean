import SurfaceDensityPoisson
import SurfaceVolumeForcing

noncomputable section

set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory TauCeti
open scoped NNReal ENNReal ContDiff Manifold BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite

/-- Prescribed Hölder forcing has a unique weak zero-trace solution for the
linear surface conductivity, with the sign of positive divergence and the
reference-volume density in the weak pairing. -/
theorem existsUnique_surfaceDensityPoisson_of_HolderForcing
    (C : SurfaceConductivityDensity c) (reference : SurfaceMetricInCharts c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) :
    ∃! u : (T).ker, ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ (u : U).val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i) := by
  obtain ⟨L, hL⟩ := exists_surfaceVolumeForcingL hc horient reference ρ F
  obtain ⟨K, hK⟩ := existsUnique_surfaceDensity_zeroTracePoisson
    hc horient C reference hcover root hroot ρ hρ
  let f : (T).ker →L[ℝ] ℝ := (-L).comp (T).ker.subtypeL
  have hf (w : (T).ker) : f w = -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
      W1p.value ((w : U).val i) x ∂(a).chartMeasure i) := by
    change -L w = _
    rw [hL]
  obtain ⟨u, hu, _, huniq⟩ := hK f
  refine ⟨u, fun w => (hu w).trans (hf w), fun v hv => ?_⟩
  exact huniq v (fun w => (hv w).trans (hf w).symm)

#print axioms existsUnique_surfaceDensityPoisson_of_HolderForcing

end PLaplaceGenus.DirichletHolder
