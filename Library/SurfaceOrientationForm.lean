import MetricRankOne
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

variable {E F H K X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]

/-- A smooth area form on an open region. On a two-dimensional model its
positivity determines an orientation. -/
structure AreaFormOn (I : ModelWithCorners ℝ E H) (X : Type*)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] (s : Set X) where
  form : ∀ x : X, BilinearFiber I x
  skew : ∀ x ∈ s, ∀ v w, form x v w = -form x w v
  nonzero : ∀ x ∈ s, form x ≠ 0
  smooth : ContMDiffOn I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
    (fun x ↦ TotalSpace.mk' (BilinearModel E) x (form x)) s

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 140000 in
/-- Pullback of an area form along a smooth map with surjective differential
on its open source. -/
def AreaFormOn.pullback {s : Set X} {t : Set Y} (A : AreaFormOn J Y t)
    {f : X → Y} (hs : IsOpen s) (ht : IsOpen t) (hf : ContMDiffOn I J ∞ f s)
    (hm : MapsTo f s t) (hd : ∀ x ∈ s, Surjective (mfderiv I J f x)) :
    AreaFormOn I X s where
  form x :=
    let D := mfderiv I J f x
    (ContinuousLinearMap.precomp ℝ D).comp ((A.form (f x)).comp D)
  skew x hx v w := by
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    exact A.skew (f x) (hm hx) _ _
  nonzero x hx hzero := by
    apply A.nonzero (f x) (hm hx)
    ext v w
    obtain ⟨v', rfl⟩ := hd x hx v
    obtain ⟨w', rfl⟩ := hd x hx w
    exact congrArg (fun L : BilinearFiber I x ↦ L v' w') hzero
  smooth x hx :=
    (Bundle.contMDiffAt_bilinearForm_pullback
      (A.smooth.contMDiffAt (ht.mem_nhds (hm hx))) (hf.contMDiffAt (hs.mem_nhds hx))).contMDiffWithinAt

/-- Reversal of an orientation changes the sign of its area form. -/
def AreaFormOn.reverse {s : Set X} (A : AreaFormOn I X s) : AreaFormOn I X s where
  form x := -A.form x
  skew x hx v w := by
    simp only [neg_apply, neg_neg]
    exact (neg_eq_iff_eq_neg.mpr (A.skew x hx v w))
  nonzero x hx hzero := by
    apply A.nonzero x hx
    ext v w
    have h := congrArg (fun L : BilinearFiber I x ↦ L v w) hzero
    simpa using h
  smooth := by
    exact A.smooth.neg_section

end PLaplaceGenus.SurfaceDouble
