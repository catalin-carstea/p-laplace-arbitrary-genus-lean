import SurfaceJetReadings
import ConvexBoundaryJets

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 140000

open Filter Function Set TauCeti Metric
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

local notation "E" => ChartPlane
local notation "D₀" => SurfaceDirichletJets α c
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

include hc in
/-- The closed core of a homogeneous Dirichlet jet has the recorded first and second
one-sided derivatives. Restricting to any patch contained in this core preserves them. -/
theorem surfaceDirichletJet_hasFDerivWithinAt_patches (w : D₀) (i : ι)
    {P : Set E} (hP : P ⊆ (c i).coordinateClosure) {x : E} (hx : x ∈ P) :
    HasFDerivWithinAt (surfaceJetChartValue c (w̃ w) i) (surfaceJetFirst c (w̃ w) i x) P x ∧
    HasFDerivWithinAt (surfaceJetFirst c (w̃ w) i) (surfaceJetSecond c (w̃ w) i x) P x := by
  let u := surfaceJetChartValue c (w̃ w) i
  let d := surfaceJetFirst c (w̃ w) i
  let h := surfaceJetSecond c (w̃ w) i
  have hdCont : ContinuousOn d (c i).coordinateClosure := continuousOn_domainRead _ _
  have huCont : ContinuousOn u (c i).coordinateClosure := continuousOn_domainRead _ _
  have hhCont : ContinuousOn h (c i).coordinateClosure := continuousOn_domainRead _ _
  have hcCore := (c i).coordinateClosure_eq_closure_domain (hc i)
  have hD (y : E) (hy : y ∈ (c i).domain) : HasFDerivAt u (d y) y :=
    ((w̃ w).val i).property.1 y ((c i).interior_coordinateClosure_eq_domain (hc i) ▸ hy)
  have hH (y : E) (hy : y ∈ (c i).domain) : HasFDerivAt d (h y) y :=
    surfaceJetFirst_hasFDerivAt c hc (w̃ w) i hy
  have hxcl : x ∈ closure (c i).domain := hcCore ▸ hP hx
  have hsb : P ⊆ closure (c i).domain := hcCore ▸ hP
  rw [hcCore] at hdCont huCont hhCont
  refine ⟨?_, ?_⟩
  · exact (hasFDerivWithinAt_closure_of_convex (c i).convex_domain huCont hdCont hD hxcl).mono hsb
  · exact (hasFDerivWithinAt_closure_of_convex (c i).convex_domain hdCont hhCont hH hxcl).mono hsb

include hc in
/-- The homogeneous Dirichlet value vanishes along the flat face of each chart core. -/
theorem surfaceDirichletJet_zero_flatFace (w : D₀) (i : ι)
    {x : E} (hx : x ∈ (c i).coordinateClosure) (hx₀ : x 0 = 0) :
    surfaceJetChartValue c (w̃ w) i x = 0 := by
  obtain ⟨y, hy, hxy⟩ := hx
  have hyChart := (c i).compact_closure_source.2 hy
  have hyCoord : y ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hyChart
  have hyFace : ((c i).chart y).val 0 = 0 := by
    change ((c i).coordinates y) 0 = 0
    rw [hxy, hx₀]
  have hyB := (surfaceBoundaryPoint_iff_chart_zero (hc i) hyChart).2 hyFace
  have hyNot : y ∉ (𝓡∂ 2).interior M := ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hyB
  let q : (c i).coordinateClosure := ⟨x, ⟨y, hy, hxy⟩⟩
  have hyInv : (c i).coordinates.symm q = y := by
    change (c i).coordinates.symm x = y
    rw [← hxy]
    exact (c i).coordinates.left_inv hyCoord
  have hq : (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M := hyInv.symm ▸ hyNot
  change domainRead (c i).coordinateClosure ((w̃ w).val i).val.1 x = 0
  rw [domainRead_of_mem _ _ q.property]
  exact (w.val i).property.2.2 q hq

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The full chart Hessian reading supplies a qualitative Hölder bound for any smaller patch. -/
theorem holderOnWith_surfaceDirichletJetSecond_patch (w : D₀) (i : ι)
    {P : Set E} (hP : P ⊆ (c i).coordinateClosure) :
    HolderOnWith ‖(w.val i).val.2.2‖₊ α (surfaceJetSecond c (w̃ w) i) P := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  change dist (domainRead _ ((w̃ w).val i).val.2.2.toBoundedContinuousFunction x)
    (domainRead _ ((w̃ w).val i).val.2.2.toBoundedContinuousFunction y) ≤ _
  rw [domainRead_of_mem _ _ (hP hx), domainRead_of_mem _ _ (hP hy)]
  exact (w.val i).val.2.2.holderWith_nnnorm.dist_le ⟨x, hP hx⟩ ⟨y, hP hy⟩

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceDirichletJet_hasFDerivWithinAt_patches
#print axioms PLaplaceGenus.DirichletHolder.surfaceDirichletJet_zero_flatFace
#print axioms PLaplaceGenus.DirichletHolder.holderOnWith_surfaceDirichletJetSecond_patch
