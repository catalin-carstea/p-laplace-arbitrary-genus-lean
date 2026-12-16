import SurfaceCapOverlapOrientation
import SurfaceCapOrientationCover

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000

open Set Function Metric TauCeti Topology
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "H₂" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "I" => (𝓡 2)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H₂ M] [IsManifold HS ∞ M]

local instance : IsManifold (𝓡 1) ∞ (Boundary M) := isManifold_boundary M

variable (d : Data M) (e : (ConnectedComponents (Boundary M)) → C(Circle,Boundary M))

private theorem cardOrientation : Fintype.card (Fin 2) = Module.finrank ℝ E := by simp

private def capOriginalOrientation (o : Manifold.Orientation HS M (Fin 2)) :
    Manifold.Orientation I (intCopy M) (Fin 2) :=
  (o.restrict (Interior M)).pullback
    (interiorDiffeomorph.symm.contMDiff.of_le (by simp))
    (fun x => (interiorDiffeomorph.symm.isLocalDiffeomorph x).isInvertible_mfderiv (by simp))
    cardOrientation

omit [T2Space M] in
private theorem capOriginalOrientation_inclusion (o : Manifold.Orientation HS M (Fin 2))
    (x : intCopy M) :
    Manifold.Orientation.IsOrientationPreservingAt (capOriginalOrientation o) o
      (fun w => ((interiorDiffeomorph.symm w : Interior M) : M)) x :=
  (o.isOrientationPreservingAt_restrict (Interior M) _).comp
    (Manifold.Orientation.isOrientationPreservingAt_pullback _ _ _ _ x)

private def capOverlapLiftToInterior (i : (ConnectedComponents (Boundary M))) (z : cappedAnnularOverlap d) : Interior M :=
  ⟨cappedAnnularToBase d e i z, (d.pos_iff _).mp (by
    change 0 < d.f (capCollarPoint d e i (capComplexCoordinates (z : E)))
    rw [capCollarPoint_read d e i z.property.1.le z.property.2.le]
    exact sub_pos.mpr z.property.1)⟩

private def capOverlapToInterior (i : (ConnectedComponents (Boundary M))) : cappedAnnularOverlap d → intCopy M :=
  interiorDiffeomorph ∘ capOverlapLiftToInterior d e i

omit [T2Space M] in
private theorem contMDiff_capOverlapToInterior (i : (ConnectedComponents (Boundary M)))
    (hl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) :
    ContMDiff I I ∞ (capOverlapToInterior d e i) := by
  apply interiorDiffeomorph.contMDiff.comp
  apply (TauCeti.ContMDiff.subtypeVal_comp_iff (Interior M) _).mp
  exact (isLocalDiffeomorph_cappedAnnularToBase d e i hl).contMDiff

omit [T2Space M] in
private theorem capOverlapIntoBase_eq (i : (ConnectedComponents (Boundary M))) :
    (fun w : intCopy M => ((interiorDiffeomorph.symm w : Interior M) : M)) ∘
      capOverlapToInterior d e i = cappedAnnularToBase d e i := by
  funext z
  change ((interiorDiffeomorph.symm (interiorDiffeomorph (capOverlapLiftToInterior d e i z)) :
    Interior M) : M) = _
  rw [Diffeomorph.symm_apply_apply]; rfl

omit [T2Space M] in
private theorem orientation_preserving_capOverlapToInterior
    (o : Manifold.Orientation HS M (Fin 2)) (v : Manifold.Orientation I E (Fin 2))
    (i : (ConnectedComponents (Boundary M))) (hl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    (hv : ∀ z : cappedAnnularOverlap d,
      Manifold.Orientation.IsOrientationPreservingAt (v.restrict (cappedAnnularOverlap d)) o
        (cappedAnnularToBase d e i) z)
    (z : cappedAnnularOverlap d) :
    Manifold.Orientation.IsOrientationPreservingAt (v.restrict (cappedAnnularOverlap d))
      (capOriginalOrientation o) (capOverlapToInterior d e i) z := by
  apply (capOriginalOrientation_inclusion o (capOverlapToInterior d e i z)).of_comp
  · rw [capOverlapIntoBase_eq]
    exact hv z
  · exact (contMDiff_capOverlapToInterior d e i hl z).mdifferentiableAt (by simp)

omit [T2Space M] in
private theorem capOverlap_maps_equal (i : (ConnectedComponents (Boundary M))) :
    capPieceMap d e (.some i) ∘ TopologicalSpace.Opens.inclusion (cappedAnnularOverlap_le d) =
      capPieceMap d e .none ∘ capOverlapToInterior d e i := by
  funext z
  change enlargedCapMap d e i (capComplexCoordinates (z : E)) =
    cappedInteriorInclusion e (interiorDiffeomorph (capOverlapLiftToInterior d e i z))
  rw [enlargedCapMap_eq_collar d e i z.property.1,cappedInteriorInclusion,Diffeomorph.symm_apply_apply]; rfl

variable [Fintype (ConnectedComponents (Boundary M))]
  (he : ∀ i, Injective (e i))
  (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
  (hc : (⋃ i, range (e i)) = univ)
  (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))

private def capPieceOrientation (o : Manifold.Orientation HS M (Fin 2))
    (v : (ConnectedComponents (Boundary M)) → Manifold.Orientation I E (Fin 2)) :
    ∀ j, Manifold.Orientation I (capPiece d j) (Fin 2)
  | none => capOriginalOrientation o
  | some i => (v i).restrict (capModelDisk d)

include hl in
/-- The smooth capped space carries an orientation extending the original
orientation on the interior. Each disk uses the sign chosen by its connected
overlap with the original surface. -/
theorem Data.exists_orientation_cappedSurface (o : Manifold.Orientation HS M (Fin 2)) :
    letI := d.cappedSurfaceSmoothChartedSpace e he hd hc
    letI : IsManifold I ∞ (BoundaryCappedSpace capBoundaryInclusion e) :=
      d.isManifold_cappedSurface e he hd hc hl
    Nonempty (Manifold.Orientation I (BoundaryCappedSpace capBoundaryInclusion e) (Fin 2)) := by
  let _ := d.cappedSurfaceSmoothChartedSpace e he hd hc
  have := d.isManifold_cappedSurface e he hd hc hl
  choose v hv using fun i => exists_capDiskOrientation_match_base d e i (hl i) o
  let hp (j : Option (ConnectedComponents (Boundary M))) := (d.isLocalDiffeomorph_cappedSurfacePiece e he hd hc hl j).of_le
    (show (1 : ℕ∞ω) ≤ ∞ from by simp)
  let O := capPieceOrientation d o v
  refine ⟨orientationOfCompatiblePieces hp O (capPiece_cover d e hc)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation cardOrientation ?_⟩
  have hMixed (i : (ConnectedComponents (Boundary M))) (y : capModelDisk d) (x : intCopy M)
      (h : capPieceMap d e (.some i) y = capPieceMap d e .none x) :
      orientationOfPieceAt hp O (.some i) y = orientationOfPieceAt hp O .none x := by
    have hy : ‖capComplexCoordinates (y : E)‖ < 1+d.a/2 := mem_ball_zero_iff.mp y.property
    let z : cappedAnnularOverlap d := ⟨y, (disk_interiorOverlap d e i y x h).1,hy⟩
    have hDisk : TopologicalSpace.Opens.inclusion (cappedAnnularOverlap_le d) z = y := rfl
    have hInt : capOverlapToInterior d e i z = x := by
      apply (capPiece_open d e he hd hc .none).injective
      exact ((congrFun (capOverlap_maps_equal d e i) z).symm.trans h)
    have h₁ := (v i).isOrientationPreservingAt_restrict_inclusion (cappedAnnularOverlap_le d) z
    have h₂ := orientation_preserving_capOverlapToInterior d e o (v i) i (hl i) (hv i) z
    have hCommon := orientationOfPieceAt_eq_of_overlap hp O ((v i).restrict (cappedAnnularOverlap d))
      (j := .some i) (k := .none) (z := z) h₁ h₂ (capOverlap_maps_equal d e i)
    have hm (j : Option (ConnectedComponents (Boundary M))) (u w : capPiece d j)
        (huw : u = w) : orientationOfPieceAt hp O j u = orientationOfPieceAt hp O j w := by
      subst w
      rfl
    exact (hm (.some i) _ _ hDisk).symm.trans (hCommon.trans (hm .none _ _ hInt))
  intro j k x y h
  cases j with
  | none =>
    cases k with
    | none =>
      obtain rfl := (capPiece_open d e he hd hc .none).injective h
      rfl
    | some k => exact (hMixed k y x h.symm).symm
  | some j =>
    cases k with
    | none => exact hMixed j x y h
    | some k =>
      by_cases hEq : j = k
      · subst k
        obtain rfl := (capPiece_open d e he hd hc (.some j)).injective h
        rfl
      · exact (capPiece_disk_ne d e he hd hEq x y h).elim

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_orientation_cappedSurface
