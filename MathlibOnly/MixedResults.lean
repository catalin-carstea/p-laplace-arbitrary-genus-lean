import MathlibOnly.MixedEquivalence
import Proof.Glue.Final115

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000

open Bundle Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

-- Use Mathlib’s manifold instances in the public declaration type.
attribute [-instance] IsManifold.one_of_two IsManifold.two_of_three
  IsManifold.three_of_infty in
theorem theorem_11_5
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q) {r : ℝ} (hr : r ≠ 2)
    (hexp : (p.toReal = 2 ∧ q.toReal = r) ∨ (p.toReal = r ∧ q.toReal = 2))
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    Theorem115 c hc horient hcover root hroot hbd hp hpTop hq hqTop hlt hr hexp g₁ g₂ α₁ α₂ σ₁ σ₂
      hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos := by
  unfold Theorem115
  dsimp only
  simp only [sameMixedEnergy_iff c hc horient hcover hp hpTop hq hqTop hlt.le root hroot
    g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁.continuous hα₂.continuous hσ₁.continuous hσ₂.continuous
    hα₁pos hα₂pos hσ₁pos hσ₂pos]
  exact PLaplaceGenus.Glue.mixedGaugeEquivalence (fun i ↦ (c i).toReleased) hc horient hcover root hroot hbd
    hp hpTop hq hqTop hlt hr hexp g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

end PLaplaceGenus.MathlibOnly
