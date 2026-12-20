import MathlibOnly.LinearRecoveryEquivalence
import TheoremA1Inverse

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

open Set
open scoped ContDiff Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

theorem theorem_A_1 (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ z ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source z).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : ConductivityDensity c) (h₁ : C₁.IsSmooth) (h₂ : C₂.IsSmooth) :
    TheoremA1 c hc horient hcover root hroot hbd C₁ C₂ h₁ h₂ := by
  unfold TheoremA1
  rw [sameLinearBoundaryPairings_iff (c := c) hc horient hcover root hroot]
  simp only [ConductivityDensity.pullbackEq_iff]
  exact PLaplaceGenus.linearGaugeEquivalence (c := fun i ↦ (c i).toReleased) hc horient hcover root hroot hbd
    C₁.toReleased C₂.toReleased (ConductivityDensity.isSmooth_iff C₁ |>.mp h₁)
    (ConductivityDensity.isSmooth_iff C₂ |>.mp h₂)

end PLaplaceGenus.MathlibOnly
