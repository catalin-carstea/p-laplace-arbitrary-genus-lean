import MathlibOnly.Recovery
import MathlibOnly.SurfaceEnergyEquivalence
import Proof.Glue.Final11
import Proof.Glue.Final13

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

theorem preservesOrientation_iff (c : ι → RelativelyCompactSurfaceChart M) (Φ : M → M) :
    PreservesOrientation c Φ ↔
      PLaplaceGenus.SurfaceOrientationPreserving (fun i ↦ (c i).toReleased) Φ := by
  unfold PreservesOrientation PLaplaceGenus.SurfaceOrientationPreserving
  simp only [PLaplaceGenus.surfaceMapJacobian, PLaplaceGenus.euclideanJacobian, LinearMap.det_toMatrix]
  rfl

-- Use Mathlib’s manifold instances in the public declaration type.
attribute [-instance] IsManifold.one_of_two IsManifold.two_of_three
  IsManifold.three_of_infty in
theorem theorem_1_1
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)) :
    Theorem11 c hc horient hcover root hroot hbd hp hpTop hp₂ g₁ g₂ := by
  unfold Theorem11
  have a := sameReducedEnergy_iff c hc horient hcover hp hpTop root hroot
    g₁ g₂ (fun _ ↦ 1) (fun _ ↦ 1) continuous_const continuous_const
    (fun _ ↦ one_pos) (fun _ ↦ one_pos)
  rw [a]
  simp only [preservesOrientation_iff]
  exact PLaplaceGenus.Glue.unweightedGaugeEquivalence (fun i ↦ (c i).toReleased) hc horient hcover root hroot
    hbd hp hpTop hp₂ g₁ g₂

-- Use Mathlib’s manifold instances in the public declaration type.
attribute [-instance] IsManifold.one_of_two IsManifold.two_of_three
  IsManifold.three_of_infty in
theorem theorem_1_3
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    Theorem13 c hc horient hcover root hroot hbd hp hpTop g₁ g₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos := by
  unfold Theorem13
  have a := sameReducedEnergy_iff c hc horient hcover hp hpTop root hroot
    g₁ g₂ σ₁ σ₂ hσ₁.continuous hσ₂.continuous hσ₁pos hσ₂pos
  simp only [a]
  exact PLaplaceGenus.Glue.weightedGaugeEquivalence (fun i ↦ (c i).toReleased) hc horient hcover root hroot
    hbd hp hpTop g₁ g₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos

end PLaplaceGenus.MathlibOnly
