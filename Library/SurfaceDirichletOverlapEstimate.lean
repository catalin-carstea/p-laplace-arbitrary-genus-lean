import SurfaceClosedOverlapBounds
import SurfaceDirichletCompactReadings
import HessianOverlapTransportBound
import FlatBoundaryParity
import OverlapScalarEstimate

noncomputable section

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 180000

open Set Filter Function TauCeti Metric
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

local notation "E" => ChartPlane
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] G
local notation "D₀" => SurfaceDirichletJets α c
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup

local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

omit [T2Space M] [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem coordinate_mem_flatPositive_of_innerSource
    (i : ι) {x : M} (hx : x ∈ (c i).innerSource) :
    (c i).coordinates x ∈ flatPositive (flatCoordinateL 0)
      (ball (c i).center.val ((c i).radius / 2)) := by
  have hi := (c i).mem_innerSource_iff.mp hx
  exact ⟨hi.2, ((c i).chart x).2⟩

include hc in
private theorem surfaceDirichlet_gradient_dist_le_continuousReadings
    (w : D₀) (j : ι) (x y : (c j).coordinateClosure) :
    dist ((w.val j).val.2.1 x) ((w.val j).val.2.1 y) ≤
      ‖surfaceDirichletContinuousReadingsL c w‖ * dist x y := by
  let d := (c j).domain
  have hd := (c j).domain_subset_coordinateClosure (hc j)
  let Hess := (w.val j).val.2.2.toBoundedContinuousFunction
  have hderiv (x : E) (hx : x ∈ d) :
      HasFDerivAt (domainRead (c j).coordinateClosure (w.val j).val.2.1)
        (domainRead (c j).coordinateClosure Hess x) x :=
    (w.val j).property.2.1 x ((c j).interior_coordinateClosure_eq_domain (hc j) ▸ hx)
  have hLip := lipschitzWith_of_closed_derivative (c j).convex_domain hd
    ((c j).coordinateClosure_eq_closure_domain (hc j)).symm (w.val j).val.2.1 Hess hderiv
  have hH : ‖Hess‖ ≤ ‖surfaceDirichletContinuousReadingsL c w‖ :=
    (norm_snd_le (surfaceDirichletContinuousReadingsL c w j).2).trans
      ((norm_snd_le (surfaceDirichletContinuousReadingsL c w j)).trans
        (norm_le_pi_norm (surfaceDirichletContinuousReadingsL c w) j))
  exact (hLip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hH dist_nonneg)

include hc in
/-- For nearby points with preimages in a common inner chart, transport the
Hessian difference to that chart. The correction is bounded by the
continuous gradient and Hessian norms times the distance to power alpha. -/
theorem exists_surfaceDirichlet_overlapEstimate (hα : α ≤ 1) (i j : ι) :
    let F := (c i).coordinateChange (c j)
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (w : D₀) (x y : (c i).coordinateClosure),
      (c i).coordinates.symm x ∈ (c j).innerSource →
      (c i).coordinates.symm y ∈ (c j).innerSource →
      dist x y ≤ 1 →
      F x ∈ (c j).coordinateClosure ∧ F y ∈ (c j).coordinateClosure ∧
      F x ∈ flatPositive (flatCoordinateL 0) (ball (c j).center.val ((c j).radius / 2)) ∧
      0 ≤ (F y) 0 ∧ dist (F x) (F y) ≤ K * dist x y ∧
      dist ((w.val i).val.2.2 x) ((w.val i).val.2.2 y) ≤
        K * (dist (surfaceJetSecond c (w̃ w) j (F x)) (surfaceJetSecond c (w̃ w) j (F y)) +
          ‖surfaceDirichletContinuousReadingsL c w‖ * dist x y ^ (α : ℝ)) := by
  intro F
  obtain ⟨L, hL, hF, hD, hQ, hDS, hQS⟩ := exists_bound_surfaceClosedTransition c hc i j
  let D := surfaceTransitionFirst c i j
  let Q := surfaceTransitionSecond c i j
  let K : ℝ := 3 * (L : ℝ) ^ 2 + L + 1
  have hK : 1 ≤ K := by dsimp [K]; linarith only [mul_nonneg (show 0 ≤ (3 : ℝ) by norm_num) (sq_nonneg (L : ℝ)), L.coe_nonneg]
  refine ⟨K, hK, fun w x y hx hy hdist => ?_⟩
  let z := w̃ w
  let S := (c i).coordinateClosedOverlap (c j)
  have hxS : (x : E) ∈ S := (c i).mem_coordinateClosedOverlap_of_mem_core (c j) x.property
    (subset_closure ((c j).innerSource_subset_source hx))
  have hyS : (y : E) ∈ S := (c i).mem_coordinateClosedOverlap_of_mem_core (c j) y.property
    (subset_closure ((c j).innerSource_subset_source hy))
  let X : (c j).coordinateClosure := ⟨F x, (c j).coordinateClosedOverlap_subset_core (c i)
    ((c i).coordinateChange_mapsTo_coordinateClosedOverlap (c j) hxS)⟩
  let Y : (c j).coordinateClosure := ⟨F y, (c j).coordinateClosedOverlap_subset_core (c i)
    ((c i).coordinateChange_mapsTo_coordinateClosedOverlap (c j) hyS)⟩
  have hcapx : F x ∈ flatPositive (flatCoordinateL 0) (ball (c j).center.val ((c j).radius / 2)) :=
    coordinate_mem_flatPositive_of_innerSource c j hx
  have hcapy := coordinate_mem_flatPositive_of_innerSource c j hy
  have hLleK : (L : ℝ) ≤ K := by dsimp [K]; nlinarith only [sq_nonneg (L : ℝ)]
  have hFD : dist (F x) (F y) ≤ (L : ℝ) * dist x y := hF.dist_le_mul (x : E) hxS (y : E) hyS
  refine ⟨X.property, Y.property, hcapx, hcapy.2, hFD.trans (mul_le_mul_of_nonneg_right hLleK dist_nonneg), ?_⟩
  let R := ‖surfaceDirichletContinuousReadingsL c w‖
  have hR : 0 ≤ R := norm_nonneg _
  have hread : ‖surfaceDirichletContinuousReadingsL c w j‖ ≤ R :=
    norm_le_pi_norm (surfaceDirichletContinuousReadingsL c w) j
  have hGN : ‖(w.val j).val.2.1 Y‖ ≤ R :=
    ((w.val j).val.2.1.norm_coe_le_norm Y).trans
      ((norm_fst_le (surfaceDirichletContinuousReadingsL c w j).2).trans
        ((norm_snd_le (surfaceDirichletContinuousReadingsL c w j)).trans hread))
  have hHN : ‖(w.val j).val.2.2 Y‖ ≤ R :=
    ((w.val j).val.2.2.toBoundedContinuousFunction.norm_coe_le_norm Y).trans
      ((norm_snd_le (surfaceDirichletContinuousReadingsL c w j).2).trans
        ((norm_snd_le (surfaceDirichletContinuousReadingsL c w j)).trans hread))
  have hchain (q : (c i).coordinateClosure) (hq : (c i).coordinates.symm q ∈ (c j).innerSource)
      (p : (c j).coordinateClosure) (hqp : (p : E) = F q) :
      (w.val i).val.2.2 q =
        composeHessianReading (D q) (Q q) ((w.val j).val.2.1 p) ((w.val j).val.2.2 p) := by
    ext u v
    have he := surfaceJetSecond_change_coordinates_closed c hc z i j q.property
      ((c j).innerSource_subset_source hq) u v
    dsimp only at he
    rw [← hqp] at he
    simpa only [surfaceJetSecond, surfaceJetFirst, domainRead_of_mem _ _ q.property,
      domainRead_of_mem _ _ p.property, composeHessianReading_apply,
      show z = w̃ w from rfl, surfaceDirichletJetsToSurfaceJets_apply_reading,
      HolderSpace.toBoundedContinuousFunction_apply] using he
  have hGdiff : ‖(w.val j).val.2.1 X - (w.val j).val.2.1 Y‖ ≤ R * ((L : ℝ) * dist x y) :=
    ((dist_eq_norm _ _).symm.le.trans (surfaceDirichlet_gradient_dist_le_continuousReadings c hc w j X Y)).trans
      (mul_le_mul_of_nonneg_left hFD hR)
  have hDdiff : ‖D x - D y‖ ≤ (L : ℝ) * dist x y := (dist_eq_norm _ _).symm.le.trans (hD.dist_le_mul (x : E) hxS (y : E) hyS)
  have hQdiff : ‖Q x - Q y‖ ≤ (L : ℝ) * dist x y := (dist_eq_norm _ _).symm.le.trans (hQ.dist_le_mul (x : E) hxS (y : E) hyS)
  rw [dist_eq_norm, hchain x hx X rfl, hchain y hy Y rfl]
  have hsecX : surfaceJetSecond c z j (F x) = (w.val j).val.2.2 X :=
    domainRead_of_mem _ _ X.property
  have hsecY : surfaceJetSecond c z j (F y) = (w.val j).val.2.2 Y :=
    domainRead_of_mem _ _ Y.property
  rw [hsecX, hsecY, dist_eq_norm]
  calc
    _ ≤ (L : ℝ) ^ 2 * ‖(w.val j).val.2.2 X - (w.val j).val.2.2 Y‖ +
        2 * R * (L : ℝ) * ‖D x - D y‖ + (L : ℝ) * ‖(w.val j).val.2.1 X - (w.val j).val.2.1 Y‖ +
        R * ‖Q x - Q y‖ :=
      norm_composeHessianReading_sub_le _ _ _ _ _ _ _ _ L.coe_nonneg L.coe_nonneg hR hR
        (hDS _ hxS) (hDS _ hyS) (hQS _ hxS) hHN hGN
    _ ≤ _ := overlapScalarEstimate L.coe_nonneg hR (norm_nonneg _) dist_nonneg hdist
      (by exact_mod_cast hα) hDdiff hGdiff hQdiff

#print axioms exists_surfaceDirichlet_overlapEstimate

end PLaplaceGenus.DirichletHolder
