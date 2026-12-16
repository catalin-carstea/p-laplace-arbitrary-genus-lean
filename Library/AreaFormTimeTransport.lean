import SurfaceOrientationForm
import ProductTangentTime
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

noncomputable section

open Set Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension

variable {E F F' H G G' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} {J' : ModelWithCorners ℝ F' G'}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Read an area form on one collar model through a smooth choice of its
time coordinate and a fixed invertible linear identification of the
normal tangent model. -/
def AreaFormOn.pullbackTimeBlock {s : Set (B × G)} {t : Set (B × G')}
    (A : AreaFormOn (I.prod J') (B × G') t) {g : G → G'} (hg : ContMDiff J J' ∞ g)
    (ht : IsOpen t) (hm : MapsTo (fun q : B × G ↦ (q.1, g q.2)) s t)
    (K : F →L[ℝ] F') (hK : Surjective K) :
    AreaFormOn (I.prod J) (B × G) s where
  form q :=
    let L := timeBlock (I := I) (J := J) (J' := J') g K q
    (ContinuousLinearMap.precomp ℝ L).comp ((A.form (q.1, g q.2)).comp L)
  skew q hq v w := by
    simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply]
    exact A.skew (q.1, g q.2) (hm hq) _ _
  nonzero q hq hzero := by
    apply A.nonzero (q.1, g q.2) (hm hq)
    have hL : Surjective (timeBlock (I := I) (J := J) (J' := J') g K q) := by
      intro v
      obtain ⟨w, hw⟩ := hK v.2
      exact ⟨(v.1, w), Prod.ext rfl hw⟩
    ext v w
    obtain ⟨v', rfl⟩ := hL v
    obtain ⟨w', rfl⟩ := hL w
    exact congrArg (fun L : BilinearFiber (I.prod J) q ↦ L v' w') hzero
  smooth q hq := by
    have hbase : ContMDiff (I.prod J) (I.prod J') ∞ (fun p : B × G ↦ (p.1, g p.2)) :=
      contMDiff_fst.prodMk (hg.comp contMDiff_snd)
    have hac := A.smooth.contMDiffAt (ht.mem_nhds (hm hq))
    exact (Bundle.contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
      (I := I.prod J) (J := I.prod J') (f := fun p : B × G ↦ (p.1, g p.2))
      (b := fun p ↦ A.form (p.1, g p.2))
      (hac.comp q hbase.contMDiffAt) (contMDiffAt_timeBlock (I := I) (J := J) (J' := J') g K q)).contMDiffWithinAt

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Along a fixed normal line, evaluating an area form on two constant
product frame vectors yields a continuous scalar. The time model may
have boundary. -/
theorem AreaFormOn.continuousOn_along_time {s : Set (B × G)}
    (A : AreaFormOn (I.prod J) (B × G) s) (b : B) (t₀ : G)
    {T : Type*} [TopologicalSpace T] {u : Set T} {h : T → G} (hh : ContinuousOn h u)
    (hm : MapsTo (fun t ↦ (b, h t)) u s) (v w : E × F) :
    ContinuousOn (fun t ↦ A.form (b, h t) v w) u := by
  let q (t : T) : B × G := (b, h t)
  let R (t : T) := TotalSpace.mk' (BilinearModel (E × F)) (q t) (A.form (q t))
  let e := trivializationAt (BilinearModel (E × F)) (BilinearFiber (I.prod J) : B × G → Type _)
    (b, t₀)
  have hR : ContinuousOn R u :=
    A.smooth.continuousOn.comp (continuousOn_const.prodMk hh) hm
  have hTan (t : T) : q t ∈ (trivializationAt (E × F) (TangentSpace (I.prod J)) (b, t₀)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, prodChartedSpace_chartAt,
      OpenPartialHomeomorph.prod_source]
    refine ⟨mem_chart_source H b, ?_⟩
    rw [chartAt_self_eq, OpenPartialHomeomorph.refl_source]
    exact mem_univ _
  have hRe : MapsTo R u e.source := by
    intro t ht
    apply e.mem_source.mpr
    change q t ∈ e.baseSet
    dsimp only [e]
    simp [q, mem_chart_source]
  have hread : ContinuousOn (fun t ↦ (e (R t)).2) u :=
    continuous_snd.comp_continuousOn (e.continuousOn.comp hR hRe)
  have heval := (hread.clm_apply (continuousOn_const (c := v))).clm_apply (continuousOn_const (c := w))
  apply heval.congr
  intro t _
  change A.form (q t) v w = (e (R t)).2 v w
  rw [bilinearTrivialization_apply A.form (hTan t), product_symmL_along_time,
    product_symmL_along_time]

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.AreaFormOn.pullbackTimeBlock
#print axioms PLaplaceGenus.SurfaceDouble.AreaFormOn.continuousOn_along_time
