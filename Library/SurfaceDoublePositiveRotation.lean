import SurfaceDoubleMetric
import SmoothPositiveSurfaceRotation
import SurfaceDoubleOriented

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty (Boundary M)]
  [RiemannianBundle (TangentSpace HS : M → Type _)]
  [IsContMDiffRiemannianBundle HS ∞ EM (TangentSpace HS : M → Type _)]

/-- On the actual oriented double the extended metric and the global area ray
determine a smooth positive almost complex structure. -/
theorem exists_metric_positiveRotation_double (d : Data M) (A : AreaFormOn HS M univ) :
    ∃ (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : Space d → Type _))
      (G : AreaFormOn I₂ (Space d) univ)
      (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
        (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)),
      (∀ x v w, g.inner (front d x) (mfderiv HS I₂ (front d) x v)
          (mfderiv HS I₂ (front d) x w) = inner ℝ v w) ∧
      (∀ i z, z ∈ orientationRegion d i →
        SameOrientation (G.form z) ((orientationRegionArea d A i).form z)) ∧
      (∀ z v, J z (J z v) = -v) ∧
      (∀ z v w, g.inner z (J z v) (J z w) = g.inner z v w) ∧
      (∀ z v w, G.form z (J z v) (J z w) = G.form z v w) ∧
      ∀ z v, v ≠ 0 → 0 < G.form z v (J z v) := by
  obtain ⟨g, hg⟩ := exists_metric_pullback_front d
  obtain ⟨G, hG⟩ := exists_doubleAreaForm d A
  obtain ⟨J, hsq, hmetric, hpres, harea⟩ := exists_smoothPositiveSurfaceRotation g G
  exact ⟨g, G, J, hg, hG, hsq, hmetric, hpres, harea⟩

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.exists_metric_positiveRotation_double
