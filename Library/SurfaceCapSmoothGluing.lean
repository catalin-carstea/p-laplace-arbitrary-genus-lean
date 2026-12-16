import SurfaceCapInteriorEmbedding
import SurfaceCapCollarSmooth
import TauCeti.Geometry.Manifold.Gluing.Basic

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

open Set Function Metric Filter TauCeti Topology
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "H₂" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "I" => (𝓡 2)
local notation "IC" => 𝓘(ℝ,ℂ)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H₂ M] [IsManifold HS ∞ M]


variable (d : Data M) (e : (ConnectedComponents (Boundary M)) → C(Circle,(Boundary M)))

private abbrev a := boundaryCapMaps (capBoundaryInclusion (M := M)) e
private abbrev Cap := BoundaryCappedSpace (capBoundaryInclusion (M := M)) e

def capComplexCoordinates : E ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The full enlarged disk in the Euclidean model of the interior. -/
def capModelDisk : TopologicalSpace.Opens E :=
  ⟨capComplexCoordinates ⁻¹' ball 0 (1 + d.a/2),
    isOpen_ball.preimage capComplexCoordinates.continuous⟩

private def capModelDiskComplex :
    capModelDisk d ≃ₜ ball (0 : ℂ) (1 + d.a/2) :=
  capComplexCoordinates.toHomeomorph.subtype (fun _ => Iff.rfl)

abbrev capPiece : Option (ConnectedComponents (Boundary M)) → Type
  | none => intCopy M
  | some _ => capModelDisk d

private instance capPiece_topology (j : Option (ConnectedComponents (Boundary M))) : TopologicalSpace (capPiece d j) := by
  cases j <;> exact inferInstance

private instance capPiece_charted (j : Option (ConnectedComponents (Boundary M))) : ChartedSpace E (capPiece d j) := by
  cases j <;> exact inferInstance

private instance capPiece_smooth (j : Option (ConnectedComponents (Boundary M))) : IsManifold I ∞ (capPiece d j) := by
  cases j <;> exact inferInstance

def capPieceMap : ∀ j : Option (ConnectedComponents (Boundary M)), capPiece d j → Cap e
  | none => cappedInteriorInclusion e
  | some i => fun z => enlargedCapMap d e i (capComplexCoordinates z)

variable [hFin : Fintype (ConnectedComponents (Boundary M))]
  (he : ∀ i, Injective (e i))
  (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
  (hc : (⋃ i, range (e i)) = univ)

include hFin he hd hc in
theorem capPiece_open (j : Option (ConnectedComponents (Boundary M))) :
    IsOpenEmbedding (capPieceMap d e j) := by
  cases j with
  | none => exact isOpenEmbedding_cappedInteriorInclusion e
  | some i =>
    have hC := isOpenEmbedding_enlargedCapMap d e i he hd
      (isOpen_range_boundaryCapParametrization e hd hc i)
    have hEmbed := hC.comp (capModelDiskComplex d).isOpenEmbedding
    change IsOpenEmbedding (fun z : capModelDisk d => enlargedCapMap d e i (capComplexCoordinates z))
    exact hEmbed

omit [T2Space M] hFin in
include hc in
theorem capPiece_cover (y : Cap e) : ∃ j z, capPieceMap d e j z = y := by
  have hy : y ∈ range (attachDisksBase (a e)) ∪ ⋃ i, range (attachDisksDisk (a e) i) := by
    rw [attachDisks_jointCover]
    exact mem_univ _
  have hDisk (i : (ConnectedComponents (Boundary M))) (z : TopCat.disk 2) :
      ∃ j w, capPieceMap d e j w = attachDisksDisk (a e) i z := by
    let w := capDiskComplex z
    let w' : ball (0 : ℂ) (1 + d.a/2) := ⟨w,mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp w.property).trans_lt (by linarith [d.width_pos]))⟩
    refine ⟨some i,(capModelDiskComplex d).symm w',?_⟩
    have hw : capComplexCoordinates ((capModelDiskComplex d).symm w' : E) = (w : ℂ) :=
      congrArg Subtype.val ((capModelDiskComplex d).apply_symm_apply w')
    change enlargedCapMap d e i (capComplexCoordinates ((capModelDiskComplex d).symm w' : E)) = _
    rw [hw,enlargedCapMap_eq_disk d e i w,Homeomorph.symm_apply_apply]
  rcases hy with ⟨x,rfl⟩ | hy
  · by_cases hx : x ∈ (𝓡∂ 2).interior M
    · let x' := interiorDiffeomorph (M := M) ⟨x,hx⟩
      refine ⟨none,x',?_⟩
      change cappedInteriorInclusion e x' = _
      rw [cappedInteriorInclusion,show interiorDiffeomorph.symm x' = ⟨x,hx⟩ from
        interiorDiffeomorph.symm_apply_apply _]
    · let b : (Boundary M) := ⟨x,((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).mpr hx⟩
      have hb : b ∈ ⋃ i, range (e i) := hc ▸ mem_univ _
      obtain ⟨i,u,hu⟩ := mem_iUnion.mp hb
      let s := capDiskBoundaryCircle.{0}.symm u
      have hglue := attachDisksDisk_boundary (a e) i s
      have hse : a e i s = x := by
        change (e i (capDiskBoundaryCircle s) : M) = x
        rw [show capDiskBoundaryCircle s = u from capDiskBoundaryCircle.{0}.apply_symm_apply u,hu]
      rw [← hse,← hglue]
      exact hDisk i _
  · obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hy
    exact hDisk i z

omit [T2Space M] hFin in
include he hd in
theorem capPiece_disk_ne {i j : (ConnectedComponents (Boundary M))} (hij : i ≠ j)
    (z : capPiece d (.some i)) (w : capPiece d (.some j)) :
    capPieceMap d e (.some i) z ≠ capPieceMap d e (.some j) w := by
  intro h
  exact Set.disjoint_left.mp (disjoint_enlargedCapMap_images d e he hd hij)
    ⟨_,z.property,rfl⟩ ⟨_,w.property,h.symm⟩


omit [T2Space M] hFin in
theorem disk_interiorOverlap (i : (ConnectedComponents (Boundary M))) (y : capModelDisk d) (x : intCopy M)
    (h : capPieceMap d e (.some i) y = cappedInteriorInclusion e x) :
    1 < ‖capComplexCoordinates (y : E)‖ ∧
      capCollarPoint d e i (capComplexCoordinates (y : E)) = (interiorDiffeomorph.symm x : Interior M) := by
  let z := capComplexCoordinates (y : E)
  let p : Interior M := interiorDiffeomorph.symm x
  have hopen : 1 < ‖z‖ := by
    by_contra hn
    have hz : ‖z‖ ≤ 1 := le_of_not_gt hn
    have h' : attachDisksDisk (a e) i (capDiskComplex.symm ⟨z,mem_closedBall_zero_iff.mpr hz⟩) =
        attachDisksBase (a e) p := (enlargedCapMap_eq_disk d e i
          ⟨z,mem_closedBall_zero_iff.mpr hz⟩).symm.trans h
    obtain ⟨s,_,hs⟩ := (attachDisksDisk_eq_base_iff (a e) i _ _).mp h'
    have hs' : (e i (capDiskBoundaryCircle s) : M) = (p : M) := hs
    exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).mp
      ((e i (capDiskBoundaryCircle s)).property) (by rw [hs']; exact p.property)
  exact ⟨hopen,(isClosedEmbedding_attachDisksBase (a e)).injective
    ((enlargedCapMap_eq_collar d e i hopen).symm.trans h)⟩

omit [T2Space M] hFin in
private theorem exists_transition_disk_to_interior
    (i : (ConnectedComponents (Boundary M))) (y : capModelDisk d) (x : intCopy M)
    (h : capPieceMap d e (.some i) y = cappedInteriorInclusion e x)
    (hlocal : IsLocalDiffeomorphAt IC HS ∞ (capCollarPoint d e i)
      (capComplexCoordinates (y : E))) :
    ∃ T : capModelDisk d → intCopy M, ContMDiffAt I I ∞ T y ∧
      cappedInteriorInclusion e ∘ T =ᶠ[𝓝 y] capPieceMap d e (.some i) := by
  classical
  let A (w : capModelDisk d) : M := capCollarPoint d e i (capComplexCoordinates (w : E))
  let T₀ (w : capModelDisk d) : Interior M :=
    if h : A w ∈ (𝓡∂ 2).interior M then ⟨A w,h⟩ else interiorDiffeomorph.symm x
  obtain ⟨hy,_⟩ := disk_interiorOverlap d e i y x h
  have hOpen : IsOpen {w : capModelDisk d | 1 < ‖capComplexCoordinates (w : E)‖} :=
    isOpen_lt continuous_const (capComplexCoordinates.continuous.comp continuous_subtype_val).norm
  have hevent : ∀ᶠ w : capModelDisk d in 𝓝 y, 1 < ‖capComplexCoordinates (w : E)‖ :=
    hOpen.mem_nhds hy
  have hI : ∀ᶠ w in 𝓝 y, A w ∈ (𝓡∂ 2).interior M := hevent.mono fun w hw =>
    (d.pos_iff _).mp (by
      rw [show A w = capCollarPoint d e i (capComplexCoordinates (w : E)) from rfl,
        capCollarPoint_read d e i hw.le (mem_ball_zero_iff.mp w.property).le]
      exact sub_pos.mpr hw)
  have h₀ : (fun w => (T₀ w : M)) =ᶠ[𝓝 y] A :=
    hI.mono fun w hw => congrArg Subtype.val (dite_eq_left hw)
  have hCoord : ContMDiffAt I IC ∞ (fun w : capModelDisk d => capComplexCoordinates (w : E)) y :=
    capComplexCoordinates.contDiff.contMDiff.contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt
  have hA : ContMDiffAt I HS ∞ A y := by
    change ContMDiffAt I HS ∞ (capCollarPoint d e i ∘
      (fun w : capModelDisk d => capComplexCoordinates (w : E))) y
    exact hlocal.contMDiffAt.comp y hCoord
  have hT₀ : ContMDiffAt I HS ∞ T₀ y :=
    (TauCeti.ContMDiffAt.subtypeVal_comp_iff (Interior M) T₀ y).mp
      (hA.congr_of_eventuallyEq h₀)
  refine ⟨interiorDiffeomorph ∘ T₀,interiorDiffeomorph.contMDiff.contMDiffAt.comp y hT₀,?_⟩
  filter_upwards [hevent,h₀] with w hw hval
  change attachDisksBase (a e) ((interiorDiffeomorph.symm (interiorDiffeomorph (T₀ w)) : Interior M) : M) =
    enlargedCapMap d e i (capComplexCoordinates (w : E))
  rw [interiorDiffeomorph.symm_apply_apply,hval,enlargedCapMap_eq_collar d e i hw]

omit [T2Space M] hFin in
private theorem exists_transition_interior_to_disk
    (i : (ConnectedComponents (Boundary M))) (y : capModelDisk d) (x : intCopy M)
    (h : capPieceMap d e (.some i) y = cappedInteriorInclusion e x)
    (hlocal : IsLocalDiffeomorphAt IC HS ∞ (capCollarPoint d e i)
      (capComplexCoordinates (y : E))) :
    ∃ T : intCopy M → capModelDisk d, ContMDiffAt I I ∞ T x ∧
      capPieceMap d e (.some i) ∘ T =ᶠ[𝓝 x] cappedInteriorInclusion e := by
  classical
  let B (w : intCopy M) : M := (interiorDiffeomorph.symm w : Interior M)
  let L := hlocal.localInverse
  obtain ⟨hy,heq⟩ := disk_interiorOverlap d e i y x h
  have hLx : L (B x) = capComplexCoordinates (y : E) := by
    rw [show B x = capCollarPoint d e i (capComplexCoordinates (y : E)) from heq.symm]
    exact hlocal.localInverse_left_inv hlocal.localInverse_mem_target
  have hLs : ContMDiffAt HS IC ∞ L (B x) := by
    rw [show B x = capCollarPoint d e i (capComplexCoordinates (y : E)) from heq.symm]
    exact hlocal.contMDiffAt_localInverse
  have hB : ContMDiff I HS ∞ B :=
    contMDiff_subtype_val.comp interiorDiffeomorph.symm.contMDiff
  let S : intCopy M → E := capComplexCoordinates.symm ∘ L ∘ B
  have hS : ContMDiffAt I I ∞ S x :=
    capComplexCoordinates.symm.contDiff.contMDiff.contMDiffAt.comp x (hLs.comp x (hB x))
  have hSx : S x = (y : E) := by
    change capComplexCoordinates.symm (L (B x)) = (y : E)
    rw [hLx,ContinuousLinearEquiv.symm_apply_apply]
  let T (w : intCopy M) : capModelDisk d := if h : S w ∈ capModelDisk d then ⟨S w,h⟩ else y
  have hT : (fun w => (T w : E)) =ᶠ[𝓝 x] S :=
    (hS.continuousAt.eventually_mem ((capModelDisk d).isOpen.mem_nhds (hSx.symm ▸ y.property))).mono
      fun w hw => congrArg Subtype.val (dite_eq_left hw)
  have hTc : ContMDiffAt I I ∞ T x :=
    (TauCeti.ContMDiffAt.subtypeVal_comp_iff (capModelDisk d) T x).mp (hS.congr_of_eventuallyEq hT)
  have hOpen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hxNorm : L (B x) ∈ {w : ℂ | 1 < ‖w‖} := by
    change 1 < ‖L (B x)‖
    rwa [hLx]
  have hNorm : ∀ᶠ w : intCopy M in 𝓝 x, 1 < ‖L (B w)‖ :=
    (hLs.continuousAt.comp hB.continuous.continuousAt).eventually_mem (hOpen.mem_nhds hxNorm)
  have hInv : ∀ᶠ w in 𝓝 x, capCollarPoint d e i (L (B w)) = B w := by
    have h' := hlocal.localInverse_eventuallyEq_right
    rw [heq] at h'
    exact hB.continuous.continuousAt.eventually h'
  refine ⟨T,hTc,?_⟩
  filter_upwards [hT,hNorm,hInv] with w hw hwn hinv
  change enlargedCapMap d e i (capComplexCoordinates (T w : E)) = attachDisksBase (a e) (B w)
  rw [hw,show capComplexCoordinates (S w) = L (B w) from capComplexCoordinates.apply_symm_apply _,
    enlargedCapMap_eq_collar d e i hwn,hinv]

include he hd in
omit [T2Space M] hFin in
private theorem capPiece_transition
    (hLocal : ∀ (i : (ConnectedComponents (Boundary M))) (z : ℂ), 1 < ‖z‖ → ‖z‖ < 1 + d.a/2 →
      IsLocalDiffeomorphAt IC HS ∞ (capCollarPoint d e i) z)
    (j k : Option (ConnectedComponents (Boundary M))) (x : capPiece d j) (y : capPiece d k)
    (h : capPieceMap d e j x = capPieceMap d e k y) :
    ∃ T : capPiece d j → capPiece d k, ContMDiffAt I I ∞ T x ∧
      capPieceMap d e k ∘ T =ᶠ[𝓝 x] capPieceMap d e j := by
  cases j with
  | none =>
    cases k with
    | none => exact ⟨id,contMDiffAt_id,.rfl⟩
    | some i =>
      exact exists_transition_interior_to_disk d e i y x h.symm
        (hLocal i _ (disk_interiorOverlap d e i y x h.symm).1 (mem_ball_zero_iff.mp y.property))
  | some i =>
    cases k with
    | none =>
      exact exists_transition_disk_to_interior d e i x y h
        (hLocal i _ (disk_interiorOverlap d e i x y h).1 (mem_ball_zero_iff.mp x.property))
    | some k =>
      by_cases hh : i = k
      · subst k
        exact ⟨id,contMDiffAt_id,.rfl⟩
      · exact (capPiece_disk_ne d e he hd hh x y h).elim

/-- Smooth atlas on the exact disk pushout, assembled from the original
interior and the explicit enlarged cap maps. -/
@[instance_reducible]
def Data.cappedSurfaceSmoothChartedSpace : ChartedSpace E (Cap e) :=
  chartedSpaceOfIsOpenEmbedding (capPiece_open d e he hd hc) (capPiece_cover d e hc)

local instance : IsManifold (𝓡 1) ∞ (Boundary M) := isManifold_boundary M

/-- Smoothness on the actual pushout. Its overlap is the original smooth
collar in polar coordinates. -/
theorem Data.isManifold_cappedSurface
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) :
    letI := d.cappedSurfaceSmoothChartedSpace e he hd hc
    IsManifold I ∞ (Cap e) :=
  isManifold_chartedSpaceOfIsOpenEmbedding (capPiece_open d e he hd hc) (capPiece_cover d e hc)
    (capPiece_transition d e he hd fun i _ hz hR => isLocalDiffeomorphAt_capCollarPoint d e i (hl i) hz hR)

/-- Each piece map is smooth with smooth local inverse for this atlas. -/
theorem Data.isLocalDiffeomorph_cappedSurfacePiece
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) (j : Option (ConnectedComponents (Boundary M))) :
    letI := d.cappedSurfaceSmoothChartedSpace e he hd hc
    IsLocalDiffeomorph I I ∞ (capPieceMap d e j) :=
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (capPiece_open d e he hd hc)
    (capPiece_cover d e hc)
    (capPiece_transition d e he hd fun i _ hz hR => isLocalDiffeomorphAt_capCollarPoint d e i (hl i) hz hR) j

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.isManifold_cappedSurface
#print axioms PLaplaceGenus.SurfaceExtension.Data.isLocalDiffeomorph_cappedSurfacePiece
