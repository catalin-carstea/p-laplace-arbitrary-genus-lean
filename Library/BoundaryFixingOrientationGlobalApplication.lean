import BoundaryFixingOrientationGlobal
import WeightRecoveryIntrinsic

/-!
# Weight recovery without a separate orientation hypothesis

`eq_id_and_weight_eq_of_preserves_effectiveMetric` with its `hor` hypothesis discharged by
`surfaceOrientationPreserving_of_boundaryFixing`.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal Topology

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- **Weight recovery for boundary-fixing isometries**, no orientation hypothesis. -/
theorem eq_id_and_weight_eq_of_preserves_effectiveMetric_of_boundaryFixing
    [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : IntrinsicMetric M) (hg : (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth)
    {p : ℝ} (hp : p ≠ 2)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    (Φ : M → M) = id ∧ σ₁ = σ₂ :=
  eq_id_and_weight_eq_of_preserves_effectiveMetric hc horient hcover hbd g hg hp σ₁ σ₂
    hσ₁ hσ₂ hσ₁pos hσ₂pos Φ hfix
    (surfaceOrientationPreserving_of_boundaryFixing hc horient hcover hbd Φ hfix) hiso

end PLaplaceGenus

#print axioms PLaplaceGenus.eq_id_and_weight_eq_of_preserves_effectiveMetric_of_boundaryFixing
