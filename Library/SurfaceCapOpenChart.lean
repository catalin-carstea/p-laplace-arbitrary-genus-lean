import SurfaceCapCollarChart
import BoundaryCapSmoothPolar

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Function Metric TauCeti Topology TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]


variable (d : Data M) (e : ConnectedComponents (Boundary M) → C(Circle,(Boundary M)))

private abbrev a := boundaryCapMaps (capBoundaryInclusion (M := M)) e

/-- Open collar band on one boundary component, including the seam. -/
def capCollarBand (i : ConnectedComponents (Boundary M)) : Set M :=
  d.e '' (range (e i) ×ˢ normalIio (d.a/2))

private theorem isOpen_capCollarBand (i : ConnectedComponents (Boundary M)) (he : IsOpen (range (e i))) :
    IsOpen (capCollarBand d e i) := by
  apply d.e.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (he.prod (isOpen_normalIio _))
  intro q hq
  change q ∈ d.e.source
  rw [d.source]
  refine ⟨mem_univ _, (mem_normalIio.mpr ?_)⟩
  linarith [mem_normalIio.mp hq.2,d.width_pos,d.width_le]

private theorem attach_in_capCollarBand (i : ConnectedComponents (Boundary M)) (s : TopCat.diskBoundary 2) :
    a e i s ∈ capCollarBand d e i :=
  ⟨(e i (capDiskBoundaryCircle s), 0),
    ⟨mem_range_self _, zero_mem_normalIio (by linarith [d.width_pos])⟩,
    d.zero _⟩

private theorem mem_capCollarBand_of_collar (i : ConnectedComponents (Boundary M)) {z : ℂ}
    (hz : 1 ≤ ‖z‖) (hR : ‖z‖ < 1 + d.a/2) :
    capCollarPoint d e i z ∈ capCollarBand d e i := by
  refine ⟨(e i (capDirection z), normalRay (‖z‖-1)),⟨mem_range_self _,?_⟩,rfl⟩
  rw [mem_normalIio,normalRay_coe_apply,max_eq_left (sub_nonneg.mpr hz)]
  linarith

theorem enlargedCapMap_range (i : ConnectedComponents (Boundary M)) :
    enlargedCapMap d e i '' ball 0 (1 + d.a/2) =
      range (attachDisksDisk (a e) i) ∪ attachDisksBase (a e) '' capCollarBand d e i := by
  have hR : 1 < 1 + d.a / 2 := by linarith [d.width_pos]
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases hz' : ‖z‖ ≤ 1
    · rw [show enlargedCapMap d e i z =
        attachDisksDisk (a e) i (capDiskComplex.symm ⟨z,mem_closedBall_zero_iff.mpr hz'⟩) from
        enlargedCapMap_eq_disk d e i ⟨z,mem_closedBall_zero_iff.mpr hz'⟩]
      exact Or.inl (mem_range_self _)
    · have hz1 := lt_of_not_ge hz'
      rw [enlargedCapMap_eq_collar d e i hz1]
      exact Or.inr ⟨_,mem_capCollarBand_of_collar d e i hz1.le (mem_ball_zero_iff.mp hz),rfl⟩
  · rintro (⟨z,rfl⟩ | ⟨m,⟨⟨_,t⟩,⟨⟨u,rfl⟩,ht⟩,rfl⟩,rfl⟩)
    · let w := capDiskComplex z
      refine ⟨w, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.property).trans_lt hR),?_⟩
      rw [enlargedCapMap_eq_disk d e i w,Homeomorph.symm_apply_apply]
    · have ht0 : 0 ≤ t.val 0 := t.property
      have htR : t.val 0 < d.a/2 := mem_normalIio.mp ht
      by_cases h0 : t.val 0 = 0
      · have ht' : t = 0 := by
          calc
            t = normalRay (t.val 0) := (normalRay_normalCoord t).symm
            _ = 0 := by rw [h0,normalRay_zero]
        subst t
        let s := capDiskBoundaryCircle.{0}.symm u
        let w := capDiskComplex (TopCat.diskBoundaryInclusion 2 s)
        refine ⟨w, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp w.property).trans_lt hR),?_⟩
        rw [enlargedCapMap_eq_disk d e i w,show capDiskComplex.symm w =
          TopCat.diskBoundaryInclusion 2 s from capDiskComplex.symm_apply_apply _,attachDisksDisk_boundary,d.zero]
        congr 1
        change (e i (capDiskBoundaryCircle s) : M) = (e i u : M)
        rw [Homeomorph.apply_symm_apply]
      · let ρ : ℝ := 1 + t.val 0
        let z : ℂ := ρ • (u : ℂ)
        have hρ : 1 < ρ := by dsimp [ρ]; exact lt_add_of_pos_right 1 (lt_of_le_of_ne ht0 (Ne.symm h0))
        have hn : ‖z‖ = ρ := by
          rw [show z = ρ • (u : ℂ) from rfl,norm_smul,Circle.norm_coe,mul_one,
            Real.norm_of_nonneg (zero_le_one.trans hρ.le)]
        have hangle : capDirection z = u := capDirection_pos_smul _ (zero_lt_one.trans hρ) u
        refine ⟨z, mem_ball_zero_iff.mpr (by rw [hn]; dsimp [ρ]; linarith),?_⟩
        rw [enlargedCapMap_eq_collar d e i (hn.symm ▸ hρ),capCollarPoint,hangle,hn]
        have hrad : ρ - 1 = t.val 0 := by dsimp [ρ]; ring
        rw [hrad,normalRay_normalCoord]

omit [IsManifold HS ∞ M] in
private theorem injective_capMaps
    (he : ∀ i, Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j)))) :
    Injective (fun q : Σ _ : ConnectedComponents (Boundary M), TopCat.diskBoundary 2 => a e q.1 q.2) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have hs : e i (capDiskBoundaryCircle s) = e j (capDiskBoundaryCircle t) := Subtype.ext h
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) (mem_range_self (capDiskBoundaryCircle s))
      ⟨capDiskBoundaryCircle t, hs.symm⟩
  subst j
  exact congrArg (Sigma.mk i) (capDiskBoundaryCircle.injective (he i hs))

private theorem isOpen_enlargedCapMap_image (i : ConnectedComponents (Boundary M))
    (he : ∀ j, Injective (e j))
    (hd : Pairwise (fun j k => Disjoint (range (e j)) (range (e k))))
    (ho : IsOpen (range (e i))) :
    IsOpen (enlargedCapMap d e i '' ball 0 (1 + d.a/2)) := by
  rw [enlargedCapMap_range d e i]
  refine (isOpen_attachDisks_iff (a e) _).mpr ⟨?_,fun j => ?_⟩
  · suffices hpre : attachDisksBase (a e) ⁻¹'
      (range (attachDisksDisk (a e) i) ∪ attachDisksBase (a e) '' capCollarBand d e i) =
      capCollarBand d e i by rw [hpre]; exact isOpen_capCollarBand d e i ho
    ext x
    constructor
    · rintro (⟨z,hz⟩ | ⟨m,hm,heq⟩)
      · obtain ⟨s,_,hs⟩ := (attachDisksDisk_eq_base_iff (a e) i z x).mp hz
        exact hs ▸ attach_in_capCollarBand d e i s
      · exact ((isClosedEmbedding_attachDisksBase (a e)).injective heq) ▸ hm
    · exact fun h => Or.inr ⟨x,h,rfl⟩
  · by_cases hj : j = i
    · subst j
      suffices hpre : attachDisksDisk (a e) i ⁻¹'
          (range (attachDisksDisk (a e) i) ∪ attachDisksBase (a e) '' capCollarBand d e i) =
          univ by rw [hpre]; exact isOpen_univ
      exact eq_univ_of_forall fun z => Or.inl (mem_range_self z)
    · suffices hpre : attachDisksDisk (a e) j ⁻¹'
          (range (attachDisksDisk (a e) i) ∪ attachDisksBase (a e) '' capCollarBand d e i) =
          ∅ by rw [hpre]; exact isOpen_empty
      apply eq_empty_of_forall_notMem
      rintro z (⟨w,hw⟩ | ⟨x,⟨q,hq,hr⟩,hx⟩)
      · exact hj ((attachDisksDisk_eq_disk_iff (a e) (injective_capMaps e he hd)
          j i z w).mp hw.symm).1
      · obtain ⟨s,_,hs⟩ := (attachDisksDisk_eq_base_iff (a e) j z x).mp hx.symm
        have hq' : q ∈ d.e.source := by
          rw [d.source]
          refine ⟨mem_univ _,mem_normalIio.mpr ?_⟩
          linarith [mem_normalIio.mp hq.2,d.width_pos,d.width_le]
        have hs' : (e j (capDiskBoundaryCircle s), (0 : EuclideanHalfSpace 1)) ∈ d.e.source := by
          rw [d.source]
          exact ⟨mem_univ _,zero_mem_normalIio (d.width_pos.trans_le d.width_le)⟩
        have hfst := congrArg Prod.fst (d.e.injOn hq' hs' (hr.trans (hs.symm.trans (d.zero _).symm)))
        have hmem : e j (capDiskBoundaryCircle s) ∈ range (e i) := by
          rw [← (show q.1 = e j (capDiskBoundaryCircle s) from hfst)]
          exact hq.1
        exact Set.disjoint_left.mp (hd hj) (mem_range_self (capDiskBoundaryCircle s)) hmem

/-- Each cap and its adjacent inward collar form a single open complex
coordinate chart, with the original disk and collar maps as restrictions. -/
theorem isOpenEmbedding_enlargedCapMap [T2Space M] (i : ConnectedComponents (Boundary M))
    (he : ∀ j, Injective (e j))
    (hd : Pairwise (fun j k => Disjoint (range (e j)) (range (e k))))
    (ho : IsOpen (range (e i))) :
    IsOpenEmbedding (fun z : ball (0 : ℂ) (1 + d.a/2) => enlargedCapMap d e i z) := by
  have : T2Space (AttachDisks (a e)) := t2Space_attachDisks (a e)
  have : CompactSpace (closedBall (0 : ℂ) (1 + d.a/2)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f := fun z : closedBall (0 : ℂ) (1 + d.a/2) => enlargedCapMap d e i z
  have hEmb : IsClosedEmbedding f := (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_enlargedCapMap d e i)).isClosedEmbedding
    (fun x y h => Subtype.ext
      (injOn_enlargedCapMap d e (injective_capMaps e he hd) i (he i) x.property y.property h))
  refine ⟨hEmb.isEmbedding.comp (IsEmbedding.inclusion ball_subset_closedBall),?_⟩
  rw [show range (fun z : ball (0 : ℂ) (1 + d.a/2) => enlargedCapMap d e i z) =
    enlargedCapMap d e i '' ball 0 (1 + d.a/2) from range_domRestrict _ _]
  exact isOpen_enlargedCapMap_image d e i he hd ho


/-- The collar bands of two distinct selected boundary circles are disjoint. -/
theorem disjoint_capCollarBand
    (hd : Pairwise (fun j k => Disjoint (range (e j)) (range (e k))))
    {i j : ConnectedComponents (Boundary M)} (hij : i ≠ j) :
    Disjoint (capCollarBand d e i) (capCollarBand d e j) := by
  rw [Set.disjoint_left]
  rintro x ⟨q,hq,rfl⟩ ⟨p,hp,he⟩
  have hsource (t : (Boundary M) × EuclideanHalfSpace 1) (ht : t.2 ∈ normalIio (d.a/2)) :
      t ∈ d.e.source := by
    rw [d.source]
    refine ⟨mem_univ _,mem_normalIio.mpr ?_⟩
    linarith [d.width_pos,d.width_le,mem_normalIio.mp ht]
  have hfst := congrArg Prod.fst (d.e.injOn (hsource p hp.2) (hsource q hq.2) he)
  exact Set.disjoint_left.mp (hd hij) hq.1 (hfst ▸ hp.1)

/-- Enlarged disk charts on different components have no overlap in the
actual cap pushout. -/
theorem disjoint_enlargedCapMap_images
    (he : ∀ j, Injective (e j))
    (hd : Pairwise (fun j k => Disjoint (range (e j)) (range (e k))))
    {i j : ConnectedComponents (Boundary M)} (hij : i ≠ j) :
    Disjoint (enlargedCapMap d e i '' ball (0 : ℂ) (1 + d.a/2))
      (enlargedCapMap d e j '' ball (0 : ℂ) (1 + d.a/2)) := by
  rw [enlargedCapMap_range, enlargedCapMap_range, Set.disjoint_left]
  rintro y (⟨z,rfl⟩ | ⟨x,hx,rfl⟩) (⟨w,hw⟩ | ⟨t,ht,htw⟩)
  · exact hij ((attachDisksDisk_eq_disk_iff (a e) (injective_capMaps e he hd)
      i j z w).mp hw.symm).1
  · obtain ⟨s,_,hs⟩ := (attachDisksDisk_eq_base_iff (a e) i z t).mp htw.symm
    exact Set.disjoint_left.mp (disjoint_capCollarBand d e hd hij)
      (hs ▸ attach_in_capCollarBand d e i s) ht
  · obtain ⟨s,_,hs⟩ := (attachDisksDisk_eq_base_iff (a e) j w x).mp hw
    exact Set.disjoint_left.mp (disjoint_capCollarBand d e hd hij) hx
      (hs ▸ attach_in_capCollarBand d e j s)
  · have hx' : t = x := (isClosedEmbedding_attachDisksBase (a e)).injective htw
    exact Set.disjoint_left.mp (disjoint_capCollarBand d e hd hij) hx (hx' ▸ ht)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.isOpenEmbedding_enlargedCapMap
