import SurfaceAtlasCoverUniqueness
import SurfaceAtlasRestriction
import SurfaceAtlasExtension

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

section

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι] [Fintype κ]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (k : κ → ι)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "b" => toSobolevChartFamily (fun j => c (k j)) (fun j => hc (k j))
  (fun i j => horient (k i) (k j))

set_option maxHeartbeats 1300000 in
/-- Restriction to any covering subfamily of a finite atlas is a bounded
linear equivalence, with inverse given by supported local extensions. -/
theorem exists_atlasSectionRestrictionEquiv
    (hcover : (⋃ j, (c (k j)).source) = univ) :
    ∃ E : (a).compatibleSubmodule hpTop ≃L[ℝ] (b).compatibleSubmodule hpTop,
      ∀ u j, (E u).1 j = u.1 (k j) := by
  let R := restrictAtlasSectionL c hc horient k hpTop
  obtain ⟨L, hL⟩ := exists_atlasSectionExtensionL c hc horient hpTop k hcover
  have hRL : LeftInverse R L := by
    intro v
    exact Subtype.ext (funext (hL v))
  have hLR : LeftInverse L R := by
    intro u
    apply eq_of_covering_coordinates c hc horient k hcover hpTop
    exact hL (R u)
  exact ⟨{ toLinearEquiv := { R.toLinearMap with
              invFun := L
              left_inv := hLR
              right_inv := hRL }
           continuous_toFun := R.continuous
           continuous_invFun := L.continuous }, fun _ _ => rfl⟩

end

#print axioms exists_atlasSectionRestrictionEquiv

end PLaplaceGenus.RelativelyCompactSurfaceChart
