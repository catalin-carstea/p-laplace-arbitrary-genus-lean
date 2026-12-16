import SurfaceClosedOverlap
import SurfaceJetReadings

noncomputable section

set_option maxHeartbeats 2600000

open Set Filter Function TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0} {B : (i : ι) → Set ((c i).coordinateClosure)}

local notation "E" => ChartPlane
local notation "φ" => fun i j => coordinateChange (c i) (c j)

abbrev surfaceTransitionFirst (i j : ι) :=
  fderivWithin ℝ (φ i j) (φ i j).source

abbrev surfaceTransitionSecond (i j : ι) :=
  fderivWithin ℝ (surfaceTransitionFirst c i j) (φ i j).source

omit [T2Space M] in
include hc in
private theorem contDiffOn_coordinateTransition (i j : ι) :
    ContDiffOn ℝ ∞ (φ i j) (φ i j).source :=
  (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (hc i))
    (IsManifold.subset_maximalAtlas (hc j))

include hc in
/-- The Hessian change-of-coordinate law extends to the closed core at
every point contained in the second open chart, including all physical
boundary points. Both transition derivatives use the actual half-plane
source. -/
theorem surfaceJetSecond_change_coordinates_closed
    (z : SurfaceChartJets c α B) (i j : ι) {x : E}
    (hx : x ∈ (c i).coordinateClosure) (hj : (c i).coordinates.symm x ∈ (c j).source)
    (u v : E) :
    let F := φ i j
    let D := surfaceTransitionFirst c i j
    let Q := surfaceTransitionSecond c i j
    surfaceJetSecond c z i x u v = surfaceJetSecond c z j (F x) (D x u) (D x v) +
      surfaceJetFirst c z j (F x) (Q x u v) := by
  intro F D Q
  let K := (c i).coordinateClosedOverlap (c j)
  let O := (c i).overlapInterior (c j)
  have hKF : K ⊆ F.source := (c i).coordinateClosedOverlap_subset_changeSource (c j)
  have hcore : K ⊆ (c i).coordinateClosure := (c i).coordinateClosedOverlap_subset_core (c j)
  have hmap : MapsTo F K (c j).coordinateClosure :=
    fun _ hx => (c j).coordinateClosedOverlap_subset_core (c i)
      ((c i).coordinateChange_mapsTo_coordinateClosedOverlap (c j) hx)
  have hO : O ⊆ K := image_mono fun _ h => ⟨subset_closure h.1.1, subset_closure h.1.2⟩
  have hcl : closure O ⊆ K :=
    closure_minimal hO ((c i).isCompact_coordinateClosedOverlap (c j)).isClosed
  have hφ := contDiffOn_coordinateTransition c hc i j
  have huniq : UniqueDiffOn ℝ F.source := (𝓡∂ 2).uniqueDiffOn_extendCoordChange_source
  have hD : ContDiffOn ℝ 2 D F.source := hφ.fderivWithin huniq (by simp)
  have hQ : ContinuousOn Q F.source := hD.continuousOn_fderivWithin huniq (by simp)
  have hjH := (continuousOn_domainRead ((c j).coordinateClosure)
    ((z.val j).val.2.2.toBoundedContinuousFunction)).comp (hφ.continuousOn.mono hKF) hmap
  have hjG := (continuousOn_domainRead ((c j).coordinateClosure)
    (z.val j).val.2.1).comp (hφ.continuousOn.mono hKF) hmap
  have hiH := (continuousOn_domainRead ((c i).coordinateClosure)
    ((z.val i).val.2.2.toBoundedContinuousFunction)).mono hcore
  have hleft : ContinuousOn (fun q => surfaceJetSecond c z i q u v) K :=
    (hiH.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hright : ContinuousOn (fun q =>
      surfaceJetSecond c z j (F q) (D q u) (D q v) + surfaceJetFirst c z j (F q) (Q q u v)) K :=
    ((hjH.clm_apply ((hD.continuousOn.mono hKF).clm_apply continuousOn_const)).clm_apply
       ((hD.continuousOn.mono hKF).clm_apply continuousOn_const)).add
      (hjG.clm_apply (((hQ.mono hKF).clm_apply continuousOn_const).clm_apply continuousOn_const))
  have hEq : EqOn (fun q => surfaceJetSecond c z i q u v)
      (fun q => surfaceJetSecond c z j (F q) (D q u) (D q v) +
        surfaceJetFirst c z j (F q) (Q q u v)) O := by
    intro q hq
    have ho := (c i).isOpen_overlapInterior (c j) (hc i)
    have hs (p : E) (hp : p ∈ O) : F.source ∈ 𝓝 p :=
      mem_of_superset (ho.mem_nhds hp) (hO.trans hKF)
    have heD : D =ᶠ[𝓝 q] fderiv ℝ F :=
      Filter.mem_of_superset (ho.mem_nhds hq) fun p hp => fderivWithin_of_mem_nhds (hs p hp)
    have heQ : Q q = fderiv ℝ (fderiv ℝ F) q :=
      (fderivWithin_of_mem_nhds (hs q hq)).trans heD.fderiv_eq
    dsimp only
    rw [heQ, heD.eq_of_nhds]
    exact surfaceJetSecond_change_coordinates c hc z i j hq u v
  exact hEq.of_subset_closure (hleft.mono hcl) (hright.mono hcl) subset_closure Subset.rfl
    ((c i).mem_closure_overlapInterior_of_mem_core (c j) (hc i) hx hj)

#print axioms surfaceJetSecond_change_coordinates_closed

end PLaplaceGenus.DirichletHolder
