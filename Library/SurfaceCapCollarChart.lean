import DiskAttachmentIncidence
import BoundaryCapRadialCoordinates
import Mathlib.Topology.Piecewise

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Function Metric TauCeti Topology TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local instance (x : ℂ) : Decidable (x ∈ closedBall (0 : ℂ) 1) := Classical.propDecidable _

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]


variable (d : Data M) (e : ConnectedComponents (Boundary M) → C(Circle,(Boundary M)))

private abbrev a := boundaryCapMaps (capBoundaryInclusion (M := M)) e

/-- One compact annulus inside the original inward collar, with the zero 
radius displaced to radius one to match the attached disk. -/
def capCollarPoint (i : ConnectedComponents (Boundary M)) (z : ℂ) : M :=
  d.e (e i (capDirection z), normalRay (‖z‖ - 1))

theorem capCollarPoint_source (i : ConnectedComponents (Boundary M)) {z : ℂ}
    (hz : 1 ≤ ‖z‖) (hR : ‖z‖ ≤ 1 + d.a / 2) :
    (e i (capDirection z), normalRay (‖z‖ - 1)) ∈ d.e.source := by
  rw [d.source]
  refine ⟨mem_univ _,?_⟩
  rw [mem_normalIio,normalRay_coe_apply,max_eq_left (sub_nonneg.mpr hz)]
  linarith [d.width_pos,d.width_le]

theorem capCollarPoint_read (i : ConnectedComponents (Boundary M)) {z : ℂ}
    (hz : 1 ≤ ‖z‖) (hR : ‖z‖ ≤ 1 + d.a / 2) :
    d.f (capCollarPoint d e i z) = ‖z‖-1 := by
  rw [capCollarPoint,d.read _ (capCollarPoint_source d e i hz hR)]
  rw [normalRay_coe_apply,max_eq_left (sub_nonneg.mpr hz)]

private theorem continuousOn_capCollarPoint (i : ConnectedComponents (Boundary M)) :
    ContinuousOn (capCollarPoint d e i) {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + d.a / 2} := by
  apply d.e.contMDiffOn.continuousOn.comp
  · refine ContinuousOn.prodMk ((e i).continuous.comp_continuousOn
      (continuousOn_capDirection.mono ?_))
      (continuous_normalRay.comp (continuous_norm.sub continuous_const)).continuousOn
    intro z hz
    change z ≠ 0
    exact norm_pos_iff.mp (zero_lt_one.trans_le hz.1)
  · intro z hz
    exact capCollarPoint_source d e i hz.1 hz.2

private theorem capCollarPoint_unit (i : ConnectedComponents (Boundary M)) (u : Circle) :
    capCollarPoint d e i (u : ℂ) = (e i u : M) := by
  rw [capCollarPoint,capDirection_circle,Circle.norm_coe,sub_self]
  rw [normalRay_zero,d.zero]

/-- One enlarged cap, with its interior annulus mapped into the original
surface by the chosen boundary collar. -/
def enlargedCapMap (i : ConnectedComponents (Boundary M)) : ℂ → AttachDisks (a e) :=
  (closedBall (0 : ℂ) 1).piecewise
    (fun z => attachDisksDisk (a e) i (capDiskComplex.symm (capDiskProjection z)))
    (fun z => attachDisksBase (a e) (capCollarPoint d e i z))

theorem enlargedCapMap_eq_disk (i : ConnectedComponents (Boundary M)) (z : closedBall (0 : ℂ) 1) :
    enlargedCapMap d e i (z : ℂ) = attachDisksDisk (a e) i (capDiskComplex.symm z) := by
  calc
    enlargedCapMap d e i (z : ℂ) =
        attachDisksDisk (a e) i (capDiskComplex.symm (capDiskProjection z)) :=
      piecewise_eq_of_mem _ _ _ z.property
    _ = attachDisksDisk (a e) i (capDiskComplex.symm z) :=
      congrArg (fun w => attachDisksDisk (a e) i (capDiskComplex.symm w))
        (Subtype.ext (coe_capDiskProjection z (mem_closedBall_zero_iff.mp z.property)))

theorem enlargedCapMap_eq_collar (i : ConnectedComponents (Boundary M)) {z : ℂ} (hz : 1 < ‖z‖) :
    enlargedCapMap d e i z = attachDisksBase (a e) (capCollarPoint d e i z) := by
  apply piecewise_eq_of_notMem
  exact fun h => hz.not_ge (mem_closedBall_zero_iff.mp h)

theorem continuousOn_enlargedCapMap (i : ConnectedComponents (Boundary M)) :
    ContinuousOn (enlargedCapMap d e i) (closedBall 0 (1 + d.a / 2)) := by
  rw [enlargedCapMap]
  apply ContinuousOn.piecewise
  · intro z hz
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hz.2)
    let u : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hn⟩
    let s := capDiskBoundaryCircle.{0}.symm u
    have hs : capDiskBoundaryCircle s = u := capDiskBoundaryCircle.{0}.apply_symm_apply u
    have hq : capDiskComplex (TopCat.diskBoundaryInclusion 2 s) = capDiskProjection z := by
      apply Subtype.ext
      rw [capDiskComplex_boundary,hs,coe_capDiskProjection z hn.le]
    rw [← hq,Homeomorph.symm_apply_apply,attachDisksDisk_boundary]
    apply congrArg (attachDisksBase (a e))
    change (e i (capDiskBoundaryCircle s) : M) = capCollarPoint d e i (u : ℂ)
    rw [hs,capCollarPoint_unit]
  · exact ((attachDisksDisk (a e) i).continuous.comp
      (capDiskComplex.symm.continuous.comp continuous_capDiskProjection)).continuousOn
  · apply ((attachDisksBase (a e)).continuous.comp_continuousOn
      (continuousOn_capCollarPoint d e i)).mono
    intro z hz
    refine ⟨?_,mem_closedBall_zero_iff.mp hz.1⟩
    apply closure_minimal (t := {z : ℂ | 1 ≤ ‖z‖}) ?_ (show IsClosed ({z : ℂ | 1 ≤ ‖z‖}) from
      isClosed_le continuous_const continuous_norm) hz.2
    intro w hw
    exact le_of_lt (lt_of_not_ge (fun h => hw (mem_closedBall_zero_iff.mpr h)))


/-- The collar doesn't identify different angular or radial coordinates. -/
theorem injOn_capCollarPoint (i : ConnectedComponents (Boundary M)) (he : Injective (e i)) :
    InjOn (capCollarPoint d e i) {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 + d.a / 2} := by
  intro z hz w hw h
  have q := d.e.injOn (capCollarPoint_source d e i hz.1 hz.2)
    (capCollarPoint_source d e i hw.1 hw.2) h
  have ha := he (congrArg Prod.fst q)
  have hr := congrArg (fun p : (Boundary M) × EuclideanHalfSpace 1 => p.2.val 0) q
  rw [normalRay_coe_apply,normalRay_coe_apply,max_eq_left (sub_nonneg.mpr hz.1),
    max_eq_left (sub_nonneg.mpr hw.1)] at hr
  exact capDirection_norm_injective
    (norm_pos_iff.mp (zero_lt_one.trans_le hz.1)) (norm_pos_iff.mp (zero_lt_one.trans_le hw.1))
    ha (by linarith)

/-- The closed enlarged cap is continuously embedded. The potential equality
between opposite sides of the seam is ruled out by the positive collar time. -/
theorem injOn_enlargedCapMap
    (ha : Injective (fun q : Σ _ : ConnectedComponents (Boundary M), TopCat.diskBoundary 2 => a e q.1 q.2))
    (i : ConnectedComponents (Boundary M)) (he : Injective (e i)) :
    InjOn (enlargedCapMap d e i) (closedBall 0 (1 + d.a / 2)) := by
  have hNoEq (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : 1 < ‖w‖) (hR : ‖w‖ ≤ 1 + d.a/2) :
      enlargedCapMap d e i z ≠ enlargedCapMap d e i w := by
    intro h
    rw [show enlargedCapMap d e i z =
        attachDisksDisk (a e) i (capDiskComplex.symm ⟨z,mem_closedBall_zero_iff.mpr hz⟩) from
      enlargedCapMap_eq_disk d e i ⟨z,mem_closedBall_zero_iff.mpr hz⟩,
      enlargedCapMap_eq_collar d e i hw] at h
    obtain ⟨s,_,hs⟩ := (attachDisksDisk_eq_base_iff (a e) i _ _).mp h
    have hb : (a e i s) ∈ (𝓡∂ 2).boundary M := (e i (capDiskBoundaryCircle s)).property
    have hbi : capCollarPoint d e i w ∈ (𝓡∂ 2).interior M := (d.pos_iff _).mp (by
      rw [capCollarPoint_read d e i hw.le hR]
      exact sub_pos.mpr hw)
    exact (show (a e i s) ∉ (𝓡∂ 2).interior M from
      ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).mp hb) (hs.symm ▸ hbi)
  intro z hz w hw h
  have hzR := mem_closedBall_zero_iff.mp hz
  have hwR := mem_closedBall_zero_iff.mp hw
  by_cases hz1 : ‖z‖ ≤ 1 <;> by_cases hw1 : ‖w‖ ≤ 1
  · rw [show enlargedCapMap d e i z =
        attachDisksDisk (a e) i (capDiskComplex.symm ⟨z,mem_closedBall_zero_iff.mpr hz1⟩) from
      enlargedCapMap_eq_disk d e i ⟨z,mem_closedBall_zero_iff.mpr hz1⟩,
      show enlargedCapMap d e i w =
        attachDisksDisk (a e) i (capDiskComplex.symm ⟨w,mem_closedBall_zero_iff.mpr hw1⟩) from
      enlargedCapMap_eq_disk d e i ⟨w,mem_closedBall_zero_iff.mpr hw1⟩] at h
    exact congrArg Subtype.val (capDiskComplex.symm.injective
      ((attachDisksDisk_eq_disk_iff (a e) ha i i _ _).mp h).2)
  · exact (hNoEq z w hz1 (lt_of_not_ge hw1) hwR h).elim
  · exact (hNoEq w z hw1 (lt_of_not_ge hz1) hzR h.symm).elim
  · rw [enlargedCapMap_eq_collar d e i (lt_of_not_ge hz1),
      enlargedCapMap_eq_collar d e i (lt_of_not_ge hw1)] at h
    exact injOn_capCollarPoint d e i he ⟨le_of_not_ge hz1,hzR⟩ ⟨le_of_not_ge hw1,hwR⟩
      ((isClosedEmbedding_attachDisksBase (a e)).injective h)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.capCollarPoint_read
#print axioms PLaplaceGenus.SurfaceExtension.enlargedCapMap_eq_disk
#print axioms PLaplaceGenus.SurfaceExtension.enlargedCapMap_eq_collar
