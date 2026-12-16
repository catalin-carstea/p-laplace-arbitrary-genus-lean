import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

variable {E F F' H G G' B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G} {J' : ModelWithCorners ℝ F' G'}
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]

/-- A fixed real-linear time map together with the identity in the
tangential variable, considered between two product tangent bundles. -/
def timeBlock (g : G → G') (K : F →L[ℝ] F') (q : B × G) :
    TangentSpace (I.prod J) q →L[ℝ] TangentSpace (I.prod J') (q.1, g q.2) :=
  (ContinuousLinearMap.id ℝ E).prodMap K

set_option maxHeartbeats 1100000 in
/-- Such time blocks are constant when read in product tangent
trivializations, for any fixed linear map of the time models. -/
theorem inTangentCoordinates_timeBlock (g : G → G') (K : F →L[ℝ] F')
    {p q : B × G} (hq : q.1 ∈ (chartAt H p.1).source) :
    inTangentCoordinates (I.prod J) (I.prod J') id (fun r : B × G ↦ (r.1, g r.2))
        (timeBlock (I := I) (J := J) (J' := J') g K) p q =
      (ContinuousLinearMap.id ℝ E).prodMap K := by
  have hsrc : q ∈ (chartAt (ModelProd H G) p).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, chartAt_self_eq,
      OpenPartialHomeomorph.refl_source, mem_prod, mem_univ, and_true] using hq
  have hdst : (q.1, g q.2) ∈ (chartAt (ModelProd H G') (p.1, g p.2)).source := by
    simpa only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, chartAt_self_eq,
      OpenPartialHomeomorph.refl_source, mem_prod, mem_univ, and_true] using hq
  rw [inTangentCoordinates_eq _ _ _ hsrc hdst]
  change (tangentCoordChange (I.prod J') (q.1, g q.2) (p.1, g p.2) (q.1, g q.2)).comp
    (((ContinuousLinearMap.id ℝ E).prodMap K).comp (tangentCoordChange (I.prod J) p q q)) = _
  rw [TauCeti.Manifold.tangentCoordChange_prod
      ⟨mem_extChartAt_source (q.1, g q.2), by simpa only [extChartAt_source] using hdst⟩,
    TauCeti.Manifold.tangentCoordChange_prod
      ⟨by simpa only [extChartAt_source] using hsrc, mem_extChartAt_source q⟩]
  simp only [tangentBundleCore_coordChange_model_space]
  apply ContinuousLinearMap.ext
  intro u
  change (tangentCoordChange I q.1 p.1 q.1 (tangentCoordChange I p.1 q.1 q.1 u.1),
    K u.2) = (u.1, K u.2)
  have hq' : q.1 ∈ (extChartAt I p.1).source := by rwa [extChartAt_source]
  rw [tangentCoordChange_comp ⟨⟨hq', mem_extChartAt_source q.1⟩, hq'⟩,
    tangentCoordChange_self hq']

theorem contMDiffAt_timeBlock (g : G → G') (K : F →L[ℝ] F') (p : B × G) :
    ContMDiffAt (I.prod J) 𝓘(ℝ, (E × F) →L[ℝ] (E × F')) ∞
      (inTangentCoordinates (I.prod J) (I.prod J') id (fun r : B × G ↦ (r.1, g r.2))
        (timeBlock (I := I) (J := J) (J' := J') g K) p) p := by
  refine (contMDiffAt_const (c := (ContinuousLinearMap.id ℝ E).prodMap K)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually
    ((chartAt H p.1).open_source.mem_nhds (mem_chart_source H p.1))] with q hq
  exact inTangentCoordinates_timeBlock g K hq

/-- The product tangent frame along a normal line has constant
coordinates, including for a time model with boundary. -/
theorem product_symmL_along_time (b : B) (t₀ t : G) (v : E × F) :
    (trivializationAt (E × F) (TangentSpace (I.prod J)) (b, t₀)).symmL ℝ (b, t) v = v := by
  have hch : (b, t) ∈ (chartAt (ModelProd H G) (b, t₀)).source := by
    simp only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, chartAt_self_eq,
      OpenPartialHomeomorph.refl_source, mem_prod, mem_univ, and_true]
    exact mem_chart_source H b
  rw [TangentBundle.symmL_trivializationAt_eq_core hch]
  change tangentCoordChange (I.prod J) (b, t₀) (b, t) (b, t) v = v
  rw [TauCeti.Manifold.tangentCoordChange_prod
    ⟨by simpa only [extChartAt_source] using hch, mem_extChartAt_source _⟩]
  change ((tangentCoordChange I b b b).prodMap (tangentCoordChange J t₀ t t)) v = v
  have ht : tangentCoordChange J t₀ t t = ContinuousLinearMap.id ℝ F :=
    tangentBundleCore_coordChange_model_space t₀ t t
  rw [ht]
  change (tangentCoordChange I b b b v.1, v.2) = v
  rw [tangentCoordChange_self (mem_extChartAt_source b)]


end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.contMDiffAt_timeBlock
