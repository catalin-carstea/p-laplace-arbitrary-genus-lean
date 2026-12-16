import MetricFiberBound
import MetricRankOne
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

noncomputable section

open Set Filter Function Topology TopologicalSpace Bundle Bornology
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceExtension

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Restricting a smooth tangent form to an open set on which it is
symmetric and positive yields a bundled smooth Riemannian metric. -/
def openTangentMetric (W : Opens X) (Q : ∀ x : X, BilinearFiber I x)
    (hQ : ContMDiff I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
      (fun x ↦ TotalSpace.mk' (BilinearModel E) x (Q x)))
    (hsymm : ∀ x ∈ W, ∀ v w, Q x v w = Q x w v)
    (hpos : ∀ x ∈ W, ∀ v, v ≠ 0 → 0 < Q x v v) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : W → Type _) where
  inner y :=
    let D := mfderiv I I (Subtype.val : W → X) y
    (ContinuousLinearMap.precomp ℝ D).comp ((Q y.val).comp D)
  symm y v w := by
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    exact hsymm y.val y.property _ _
  pos y v hv := by
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    apply hpos y.val y.property
    exact (map_ne_zero_iff _ (TauCeti.Manifold.mfderiv_subtype_val_injective (I := I) y)).2 hv
  isVonNBounded y := by
    let D := mfderiv I I (Subtype.val : W → X) y
    let Q' : E →L[ℝ] E →L[ℝ] ℝ :=
      (ContinuousLinearMap.precomp ℝ D).comp ((Q y.val).comp D)
    change Bornology.IsVonNBounded ℝ {v | Q' v v < 1}
    apply isVonNBounded_bilinear_unitSublevel
    intro v hv
    simp only [Q']
    apply hpos y.val y.property
    exact (map_ne_zero_iff _ (TauCeti.Manifold.mfderiv_subtype_val_injective (I := I) y)).2 hv
  contMDiff y := (Bundle.contMDiffAt_bilinearForm_pullback
    (hQ.contMDiffAt (x := y.val)) contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt

theorem openTangentMetric_inner (W : Opens X) (Q : ∀ x : X, BilinearFiber I x)
    (hQ : ContMDiff I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
      (fun x ↦ TotalSpace.mk' (BilinearModel E) x (Q x)))
    (hsymm : ∀ x ∈ W, ∀ v w, Q x v w = Q x w v)
    (hpos : ∀ x ∈ W, ∀ v, v ≠ 0 → 0 < Q x v v)
    (y : W) (v w : TangentSpace I y) :
    (openTangentMetric W Q hQ hsymm hpos).inner y v w =
      Q y.val (mfderiv I I (Subtype.val : W → X) y v)
        (mfderiv I I (Subtype.val : W → X) y w) := rfl

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.openTangentMetric
