import Proof.Glue.Immersion13W
import Proof.Glue.WitnessGlue

/-! Unconditional `theorem_1_3`, statement copied from Reference.lean. -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- **Theorem 1.3.**  (i) For `p ≠ 2`, the weighted maps `Λ_{p,σ₁,g₁}` and `Λ_{p,σ₂,g₂}` agree if
and only if a smooth diffeomorphism fixing `∂M` pointwise pulls `σ₂^{2/(2-p)} g₂` back to
`σ₁^{2/(2-p)} g₁`.  (ii) If `g₁ = g₂`, equality of the weighted maps forces `σ₁ = σ₂`, for every
`1 < p < ∞` including `p = 2`. -/
theorem Glue.theorem_1_3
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
    (p ≠ 2 →
      (SameSurfacePDN hc horient hp hpTop
          (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂ ↔
        ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
          ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
            σ₂ (Φ x) ^ (2 / (2 - p.toReal)) *
                g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
              σ₁ x ^ (2 / (2 - p.toReal)) * g₁.inner x v w)) ∧
    (g₁ = g₂ →
      SameSurfacePDN hc horient hp hpTop
          (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) σ₁
          (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) σ₂ →
        σ₁ = σ₂) := by
  exact theorem_1_3_of_witness c hc horient hcover root hroot hbd hp hpTop
    (witnessPremise_of_orientedAtlas hc horient hcover hbd hp hpTop) g₁ g₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos
    hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.Glue.theorem_1_3
