import SurfaceSobolevAtlas

open MeasureTheory Set TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (k : κ → ι) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

set_option maxHeartbeats 1600000 in
/-- Restrict a compatible section to the charts selected by the index map. -/
noncomputable def restrictAtlasSectionL :
    (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop →L[ℝ]
      (toSobolevChartFamily (fun j => c (k j)) (fun j => hc (k j))
        (fun i j => horient (k i) (k j))).compatibleSubmodule hpTop := by
  let a := toSobolevChartFamily c hc horient
  let b := toSobolevChartFamily (fun j => c (k j)) (fun j => hc (k j))
    (fun i j => horient (k i) (k j))
  let R : a.Sections (p := p) →L[ℝ] b.Sections (p := p) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (k j)
  change (a.compatibleSubmodule hpTop) →L[ℝ] (b.compatibleSubmodule hpTop)
  let T := R.comp (a.compatibleSubmodule hpTop).subtypeL
  refine T.codRestrict (b.compatibleSubmodule hpTop) ?_
  intro u
  apply (b.mem_compatibleSubmodule hpTop (T u)).2
  intro i j
  exact (a.mem_compatibleSubmodule hpTop u.1).1 u.2 (k i) (k j)

set_option maxHeartbeats 800000 in
@[simp] theorem restrictAtlasSectionL_apply
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) (j : κ) :
    (restrictAtlasSectionL c hc horient k hpTop u).1 j = u.1 (k j) := rfl

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.restrictAtlasSectionL
