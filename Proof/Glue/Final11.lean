import Proof.Glue.Immersion11W
import Proof.Glue.WitnessGlue

/-! Unconditional `theorem_1_1`, statement copied from Reference.lean. -/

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

/-- **Theorem 1.1.**  For smooth metrics `g₁, g₂` on `M` and `p ∈ (1, ∞) \ {2}`, the unweighted
nonlinear Dirichlet-to-Neumann maps agree if and only if there is an orientation-preserving
smooth diffeomorphism `Φ : M → M` with `Φ|∂M = id` and `Φ^* g₂ = g₁`. -/
theorem Glue.theorem_1_1
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)) :
    SameSurfacePDN hc horient hp hpTop
        (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) (fun _ => 1)
        (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) (fun _ => 1) ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        SurfaceOrientationPreserving c Φ ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            g₁.inner x v w := by
  exact theorem_1_1_of_witness c hc horient hcover root hroot hbd hp hpTop hp₂
    (witnessPremise_of_orientedAtlas hc horient hcover hbd hp hpTop) g₁ g₂

end PLaplaceGenus

#print axioms PLaplaceGenus.Glue.theorem_1_1
