/-
The boundary chart construction is adapted from Tau Ceti at the pinned source revision.
Copyright (c) 2026 The Tau Ceti contributors.
Licensed under Apache 2.0. See TauCeti/LICENSE and THIRD_PARTY_NOTICES.md.
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

@[expose] public section
noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace PLaplaceGenus.MathlibOnly

section Slice
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

open scoped Classical in
/-- Restrict an open partial homeomorphism to a subtype represented by a parametrized coordinate
slice.

The map `ι : Z → Y` parametrizes the slice and `π : Y → Z` reads its coordinates. The hypotheses
say that ambient inverse images of slice points belong to `s`, that points of `s` visible in the
source lie on the slice, and that `π` is a left inverse of `ι` wherever the slice meets the target.
Only continuity of `π` where the parametrized slice meets the target is needed. Outside the target,
the inverse uses the canonical choice supplied by `Nonempty s`; its value there is irrelevant to an
open partial homeomorphism. -/
noncomputable def sliceChart (e : OpenPartialHomeomorph X Y) (s : Set X) (hs : Nonempty s)
    (ι : Z → Y) (π : Y → Z)
    (hι : ∀ {z}, ι z ∈ e.target → e.symm (ι z) ∈ s)
    (hslice : ∀ {x}, x ∈ e.source → x ∈ s → ι (π (e x)) = e x)
    (hπι : Set.LeftInvOn π ι (ι ⁻¹' e.target)) (hιc : Continuous ι)
    (hπc : ContinuousOn π (e.target ∩ Set.range ι)) : OpenPartialHomeomorph s Z where
  toFun x := π (e x.1)
  invFun z := if h : ι z ∈ e.target then ⟨e.symm (ι z), hι h⟩ else Classical.choice hs
  source := Subtype.val ⁻¹' e.source
  target := ι ⁻¹' e.target
  map_source' x hx := by
    rw [mem_preimage, hslice hx x.2]
    exact e.map_source hx
  map_target' z hz := by
    simp only [mem_preimage] at hz ⊢
    rw [dite_eq_left hz]
    exact e.map_target hz
  left_inv' x hx := Subtype.ext <| by
    simp [hslice hx x.2, e.map_source hx, e.left_inv hx]
  right_inv' z hz := by
    simp only [mem_preimage] at hz
    rw [dite_eq_left hz, e.right_inv hz]
    exact hπι hz
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage hιc
  continuousOn_toFun :=
    hπc.comp
      (e.continuousOn.comp continuous_subtype_val.continuousOn (mapsTo_preimage _ _))
      (fun x hx => ⟨e.map_source hx, ⟨π (e x.1), hslice hx x.2⟩⟩)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr
      (e.symm.continuousOn.comp hιc.continuousOn (mapsTo_preimage _ _)) fun z hz => ?_
    simp [mem_preimage.mp hz]

end Slice



/-- Put the normal coordinate first, followed by the tangential coordinates. -/
noncomputable def boundaryNormalCoordinates (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin n)) ℝ).trans <|
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ)).trans <|
      (Fin.consEquivL ℝ (fun _ : Fin (n + 1) ↦ ℝ)).trans
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm

/-- The boundary-normal equivalence places the normal coordinate in coordinate zero. -/
@[simp]
theorem boundaryNormalCoordinates_apply_zero (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    boundaryNormalCoordinates n (x, r) 0 = r := by
  simp [boundaryNormalCoordinates]

/-- The boundary-normal equivalence places the boundary coordinates after coordinate zero. -/
@[simp]
theorem boundaryNormalCoordinates_apply_succ (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) (i : Fin n) :
    boundaryNormalCoordinates n (x, r) i.succ = x i := by
  simp [boundaryNormalCoordinates]

/-- Insert a zero as the zeroth coordinate, parametrizing the boundary of a Euclidean
half-space by a Euclidean space of dimension one less. -/
noncomputable def euclideanHalfSpaceBoundaryParam (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (boundaryNormalCoordinates n).toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

@[simp]
theorem euclideanHalfSpaceBoundaryParam_apply_zero {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanHalfSpaceBoundaryParam n x 0 = 0 :=
  by simp [euclideanHalfSpaceBoundaryParam]

@[simp]
theorem euclideanHalfSpaceBoundaryParam_apply_succ {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanHalfSpaceBoundaryParam n x i.succ = x i :=
  by simp [euclideanHalfSpaceBoundaryParam]

/-- The boundary-normal equivalence at normal coordinate zero is the boundary parametrization. -/
@[simp]
theorem boundaryNormalCoordinates_apply_zero_eq_boundaryParam (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    boundaryNormalCoordinates n (x, 0) =
      euclideanHalfSpaceBoundaryParam n x := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Delete the zeroth coordinate of a point in `(n + 1)`-dimensional Euclidean space. -/
noncomputable def euclideanHalfSpaceBoundaryProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
    (boundaryNormalCoordinates n).symm.toContinuousLinearMap

@[simp]
theorem euclideanHalfSpaceBoundaryProj_apply {n : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    euclideanHalfSpaceBoundaryProj n x i = x i.succ :=
  by
    rw [euclideanHalfSpaceBoundaryProj, ContinuousLinearMap.comp_apply]
    -- `comp_apply` leaves the bundled first projection; expose its product application.
    change ((boundaryNormalCoordinates n).symm x).1 i = x i.succ
    rw [← boundaryNormalCoordinates_apply_succ n
      ((boundaryNormalCoordinates n).symm x).1
      ((boundaryNormalCoordinates n).symm x).2 i]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i.succ)
      ((boundaryNormalCoordinates n).apply_symm_apply x)

@[simp]
theorem euclideanHalfSpaceBoundaryProj_param {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) :
    euclideanHalfSpaceBoundaryProj n (euclideanHalfSpaceBoundaryParam n x) = x := by
  ext i
  simp

@[simp]
theorem euclideanHalfSpaceBoundaryParam_proj {n : ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x 0 = 0) :
    euclideanHalfSpaceBoundaryParam n (euclideanHalfSpaceBoundaryProj n x) = x := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa using hx.symm
  · simp

namespace EuclideanHalfSpace

variable {n : ℕ}

/-- Parametrize the boundary of the `(n + 1)`-dimensional Euclidean half-space by inserting a
zero as the zeroth coordinate. -/
noncomputable def boundaryParam (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanHalfSpace (n + 1) :=
  fun x ↦ ⟨euclideanHalfSpaceBoundaryParam n x, by simp⟩

/-- Delete the zeroth coordinate of a point of the `(n + 1)`-dimensional Euclidean half-space. -/
noncomputable def boundaryProj (n : ℕ) :
    EuclideanHalfSpace (n + 1) → EuclideanSpace ℝ (Fin n) :=
  fun y ↦ euclideanHalfSpaceBoundaryProj n y.1

/-- The parametrized boundary point, read in the ambient Euclidean space. -/
@[simp]
theorem boundaryParam_coe (x : EuclideanSpace ℝ (Fin n)) :
    (boundaryParam n x).1 = euclideanHalfSpaceBoundaryParam n x := (rfl)

/-- The boundary projection agrees with the ambient linear projection. -/
@[simp]
theorem boundaryProj_coe (y : EuclideanHalfSpace (n + 1)) :
    boundaryProj n y = euclideanHalfSpaceBoundaryProj n y.1 := (rfl)

/-- The coordinates of the boundary projection are the positive-index coordinates. -/
theorem boundaryProj_apply (y : EuclideanHalfSpace (n + 1)) (i : Fin n) :
    boundaryProj n y i = y.1 i.succ := by
  rw [boundaryProj_coe, euclideanHalfSpaceBoundaryProj_apply]

/-- Deleting the zeroth coordinate undoes the boundary parametrization. -/
theorem boundaryProj_boundaryParam (x : EuclideanSpace ℝ (Fin n)) :
    boundaryProj n (boundaryParam n x) = x := by
  rw [boundaryProj_coe, boundaryParam_coe, euclideanHalfSpaceBoundaryProj_param]

/-- On the boundary of the half-space, deleting and reinserting the zeroth coordinate is the
identity. -/
@[simp]
theorem boundaryParam_boundaryProj {y : EuclideanHalfSpace (n + 1)} (hy : y.1 0 = 0) :
    boundaryParam n (euclideanHalfSpaceBoundaryProj n y.1) = y :=
  Subtype.ext (euclideanHalfSpaceBoundaryParam_proj (hy))

/-- The boundary parametrization is continuous. -/
theorem continuous_boundaryParam : Continuous (boundaryParam n) :=
  (euclideanHalfSpaceBoundaryParam n).continuous.subtype_mk _

/-- The boundary projection is continuous. -/
theorem continuous_boundaryProj : Continuous (boundaryProj n) :=
  (euclideanHalfSpaceBoundaryProj n).continuous.comp continuous_subtype_val

end EuclideanHalfSpace

/-- The part of a preferred half-space chart lying in the boundary is the zeroth coordinate
hyperplane. -/
theorem mem_boundary_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    {e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))} {x : M}
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M) (hx : x ∈ e.source) :
    x ∈ (𝓡∂ (n + 1)).boundary M ↔ (e x).1 0 = 0 := by
  let I := 𝓡∂ (n + 1)
  change I.IsBoundaryPoint x ↔ _
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint, I.isInteriorPoint_iff_of_mem_atlas one_ne_zero he hx]
  have hequiv : e.extend I x ∈ interior (e.extend I).target ↔
      I (e x) ∈ interior (range I) :=
    ⟨fun h => e.interior_extend_target_subset_interior_range (I := I) h,
      fun h => e.mem_interior_extend_target (e.map_source hx) h⟩
  rw [hequiv]
  have hfront : I (e x) ∈ frontier (range I) ↔ I (e x) ∉ interior (range I) := by
    rw [I.isClosed_range.frontier_eq, mem_sdiff, and_iff_right (mem_range_self _)]
  rw [← hfront, frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

section Boundary
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]

open scoped Classical in
/-- The boundary chart attached to an ambient chart `e` of `M`: read a boundary point through `e`
and delete its (vanishing) zeroth coordinate.

The base point `p` witnesses that the boundary is nonempty, which `subtypeCoord` needs to choose an
irrelevant inverse value outside the target. -/
noncomputable def boundaryChart (p : ↥((𝓡∂ (n + 1)).boundary M))
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : e ∈ atlas (EuclideanHalfSpace (n + 1)) M) :
    OpenPartialHomeomorph ↥((𝓡∂ (n + 1)).boundary M) (EuclideanSpace ℝ (Fin n)) :=
  sliceChart e ((𝓡∂ (n + 1)).boundary M) ⟨p⟩ (EuclideanHalfSpace.boundaryParam n)
    (EuclideanHalfSpace.boundaryProj n) (fun hz => (mem_boundary_iff he (e.map_target hz)).2 (by
      rw [e.right_inv hz]
      simp))
    (fun hx hb => by
      simpa only [EuclideanHalfSpace.boundaryProj_coe] using
        EuclideanHalfSpace.boundaryParam_boundaryProj ((mem_boundary_iff he hx).1 hb))
    (fun _ _ => EuclideanHalfSpace.boundaryProj_boundaryParam _)
    EuclideanHalfSpace.continuous_boundaryParam
    EuclideanHalfSpace.continuous_boundaryProj.continuousOn

/-- The boundary atlas consists of the half-space charts restricted to normal coordinate zero. -/
@[irreducible] scoped instance boundaryChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥((𝓡∂ (n + 1)).boundary M) where
  atlas := range fun p ↦ boundaryChart p
    (chartAt (EuclideanHalfSpace (n + 1)) p.1) (chart_mem_atlas _ _)
  chartAt := fun p ↦ boundaryChart p
    (chartAt (EuclideanHalfSpace (n + 1)) p.1) (chart_mem_atlas _ _)
  mem_chart_source p := mem_chart_source _ p.1
  chart_mem_atlas p := mem_range_self p


end Boundary
end PLaplaceGenus.MathlibOnly
