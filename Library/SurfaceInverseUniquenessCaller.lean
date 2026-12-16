import SurfaceWeakDNBoundaryCurrent
import SurfaceIntrinsicMetric
import ContinuousRiemannianMetricExistence

/-!
# Theorem A.1, inverse direction: caller with the reference metric discharged

On a compact surface a continuous Riemannian metric exists
(`Bundle.exists_continuousRiemannianMetric`), so the reference metric needed by
`theorem_A1_inverse_of_metric` (step B0) is not a hypothesis. The only remaining
premise is `HenkinSantacesariaCorePremise`.
-/

open Set
open scoped Manifold ContDiff

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

omit [Fintype ι] in
include hc in
/-- A compact surface carries a reference metric in any chart family. -/
theorem exists_surfaceMetricInCharts [CompactSpace M] :
    Nonempty (SurfaceMetricInCharts c) :=
  (Bundle.exists_continuousRiemannianMetric (B := M)
    (F := EuclideanSpace ℝ (Fin 2)) (E := (TangentSpace (𝓡∂ 2) : M → Type _))).map
    (SurfaceMetricInCharts.ofIntrinsic c hc)

/-- **Theorem A.1, inverse direction**, conditional only on the
Henkin–Santacesaria core premise. -/
theorem theorem_A1_inverse [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (core : HenkinSantacesariaCorePremise hc horient)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ :=
  theorem_A1_inverse_of_metric hc horient (exists_surfaceMetricInCharts hc).some hcover root hroot
    hbd core C₁ C₂ h₁ h₂ hDN

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceMetricInCharts
#print axioms PLaplaceGenus.theorem_A1_inverse
