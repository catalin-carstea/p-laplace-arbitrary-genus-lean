import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceExtension

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

abbrev BilinearFiber (I : ModelWithCorners ℝ E H) {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] (x : X) :=
  TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ

abbrev BilinearModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] ℝ

/-- The metric coefficient of a bilinear section in a tangent chart is the
bilinear form composed with the inverse tangent frame in each argument. -/
theorem bilinearTrivialization_apply (Q : ∀ x : X, BilinearFiber I x)
    {x y : X} (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) (v w : E) :
    (trivializationAt (BilinearModel E) (BilinearFiber I : X → Type _) x
      (TotalSpace.mk' (BilinearModel E) y (Q y))).2 v w =
    Q y ((trivializationAt E (TangentSpace I) x).symmL ℝ y v)
      ((trivializationAt E (TangentSpace I) x).symmL ℝ y w) := by
  rw [hom_trivializationAt_apply]
  have ht : y ∈ (trivializationAt ℝ (Bundle.Trivial X ℝ) x).baseSet := by simp
  rw [inCoordinates_apply_eq₂ hy hy ht]
  have hlin : (trivializationAt ℝ (Bundle.Trivial X ℝ) x).linearMapAt ℝ y = LinearMap.id := by
    change (Bundle.Trivial.trivialization X ℝ).linearMapAt ℝ y = _
    exact Bundle.Trivial.linearMapAt_trivialization ℝ X ℝ y
  rw [hlin, LinearMap.id_apply]
  rw [Trivialization.symmL_apply _ hy, Trivialization.symmL_apply _ hy]

/-- Tensor product of the two scalar differentials at each tangent fiber. -/
def differentialProduct (f g : X → ℝ) (y : X) : BilinearFiber I y :=
  (mvfderiv I f y).smulRight (mvfderiv I g y)

omit [IsManifold I ∞ X] in
theorem differentialProduct_apply (f g : X → ℝ) (y : X) (v w : TangentSpace I y) :
    differentialProduct (I := I) f g y v w =
      mvfderiv I f y v * mvfderiv I g y w := rfl

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1000000 in
/-- Products of smooth exact covectors are smooth bilinear bundle sections. -/
theorem contMDiff_differentialProduct {f g : X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ContMDiff I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
      (fun y ↦ TotalSpace.mk' (BilinearModel E) y (differentialProduct (I := I) f g y)) := by
  intro x
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_section_iff x).mpr
  let e := trivializationAt E (TangentSpace I) x
  let A (h : X → ℝ) := inTangentCoordinates I 𝓘(ℝ) id h (mfderiv I 𝓘(ℝ) h) x
  have hA {h : X → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
      ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞ (A h) x := hh.contMDiffAt.mfderiv_const (by simp)
  have hb : IsBoundedBilinearMap ℝ (fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦
      p.1.smulRight p.2) := isBoundedBilinearMap_smulRight
  have hB : ContMDiff 𝓘(ℝ, (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ))
      𝓘(ℝ, BilinearModel E) ∞ (fun p : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦ p.1.smulRight p.2) := hb.contDiff.contMDiff
  have hprod : ContMDiffAt I 𝓘(ℝ, BilinearModel E) ∞
      (fun y ↦ (A f y).smulRight (A g y)) x :=
    hB.contMDiffAt.comp x ((hA hf).prodMk_space (hA hg))
  apply hprod.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)] with y hy
  ext v w
  rw [bilinearTrivialization_apply _ hy, differentialProduct_apply]
  change _ = ((A f y) v) * ((A g y) w)
  simp only [A, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space, ContinuousLinearMap.one_def]
  rfl

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.contMDiff_differentialProduct
