import SurfaceSmoothExtension

noncomputable section

open Set Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

private def readNormal : EuclideanHalfSpace 1 → ℝ := fun x ↦ x.val 0

private def halfToSigned (q : Boundary M × EuclideanHalfSpace 1) : Boundary M × ℝ :=
  Prod.map id readNormal q

omit [IsManifold (𝓡∂ 2) ∞ M] in
private theorem smooth_halfToSigned : ContMDiff BP CP ∞ (halfToSigned (M := M)) :=
  contMDiff_id.prodMap ((EuclideanSpace.proj 0).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff)

private theorem injective_mfderiv_readNormal (q : EuclideanHalfSpace 1) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) readNormal q) := by
  let A := (EuclideanSpace.equiv (Fin 1) ℝ).trans
    (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ))
  have hA : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) readNormal q A.toContinuousLinearMap := by
    have h := A.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp q ((𝓡∂ 1).hasMFDerivAt)
    convert h using 1
    · rfl
  rw [hA.mfderiv]
  exact A.injective

omit [IsManifold (𝓡∂ 2) ∞ M] in
private theorem injective_mfderiv_halfToSigned (q : Boundary M × EuclideanHalfSpace 1) :
    Injective (mfderiv BP CP halfToSigned q) := by
  have hread : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) readNormal q.2 :=
    (((EuclideanSpace.proj 0).contDiff.contMDiff (n := ∞)).comp
      (𝓡∂ 1).contMDiff).mdifferentiableAt (by simp)
  unfold halfToSigned
  rw [mfderiv_prodMap mdifferentiableAt_id hread, mfderiv_id]
  intro u v huv
  have hfst := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ z.1) huv
  have hsnd := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × ℝ ↦ z.2) huv
  exact Prod.ext hfst (injective_mfderiv_readNormal q.2 hsnd)

variable (d : Data M)

theorem Data.cylinderCoordinates_mfderiv_injective {x : M} (hx : x ∈ d.e.target) :
    Injective (mfderiv HS CP (toCylinderCoordinates (f := d.f) d.e) x) := by
  have href : (toCylinderCoordinates (f := d.f) d.e) =ᶠ[𝓝 x] halfToSigned ∘ d.e.symm := by
    filter_upwards [d.e.open_target.mem_nhds hx] with y hy
    have hr := d.read (d.e.symm y) (d.e.map_target hy)
    have h : d.f y = (d.e.symm y).2.val 0 :=
      (congrArg d.f (d.e.right_inv hy)).symm.trans hr
    exact Prod.ext rfl h
  rw [href.mfderiv_eq]
  have hloc := d.e.symm.isLocalDiffeomorphAt HS BP ∞ hx
  rw [mfderiv_comp x (smooth_halfToSigned.mdifferentiableAt (by simp))
    (hloc.contMDiffAt.mdifferentiableAt (by simp))]
  exact (injective_mfderiv_halfToSigned _).comp
    (hloc.isInvertible_mfderiv (by simp)).injective

theorem Data.pieceMap_mfderiv_injective (i : Bool) (q : d.Piece i) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (d.pieceMap i) q) :=
  ((TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding d.pieceOpen d.pieceCover
    d.pieceDeck i q).isInvertible_mfderiv (by simp)).injective

theorem Data.intMap_mfderiv_injective (q : Interior M) :
    Injective (mfderiv HS (𝓡 2) d.intMap q) := by
  have heq : d.intMap = d.pieceMap false ∘ interiorDiffeomorph := by
    funext y
    change d.intMap y = d.intMap (interiorDiffeomorph.symm (interiorDiffeomorph y))
    rw [Diffeomorph.symm_apply_apply]
  rw [heq, mfderiv_comp q ((d.smooth_pieceMap false).mdifferentiableAt (by simp))
    (interiorDiffeomorph.contMDiff.mdifferentiableAt (by simp))]
  have hD := (interiorDiffeomorph.toPartialDiffeomorph.isLocalDiffeomorphAt HS (𝓡 2) ∞
    (x := q) (mem_univ q)).isInvertible_mfderiv (by simp)
  exact (d.pieceMap_mfderiv_injective false _).comp hD.injective

theorem Data.cylMap_mfderiv_injective (q : Cylinder M d.a) :
    Injective (mfderiv CP (𝓡 2) d.cylMap q) := by
  have heq : d.cylMap = d.pieceMap true ∘ cylinderDiffeomorph := by
    funext y
    change d.cylMap y = d.cylMap (cylinderDiffeomorph.symm (cylinderDiffeomorph y))
    rw [Diffeomorph.symm_apply_apply]
  rw [heq, mfderiv_comp q ((d.smooth_pieceMap true).mdifferentiableAt (by simp))
    (cylinderDiffeomorph.contMDiff.mdifferentiableAt (by simp))]
  have hD := (cylinderDiffeomorph.toPartialDiffeomorph.isLocalDiffeomorphAt CP (𝓡 2) ∞
    (x := q) (mem_univ q)).isInvertible_mfderiv (by simp)
  exact (d.pieceMap_mfderiv_injective true _).comp hD.injective

/-- The smooth compact inclusion has injective differential even at the zero slice. -/
theorem Data.inclusion_mfderiv_injective (x : M) :
    Injective (mfderiv HS (𝓡 2) d.inclusion x) := by
  by_cases hx : d.f x < d.a
  · let g := toCylinderCoordinates (f := d.f) d.e
    have hg := contMDiffAt_toCylinderCoordinates d.e d.smooth (d.sublevel hx)
    have hgx : g x ∈ Cylinder M d.a :=
      ⟨mem_univ _, (neg_neg_of_pos d.width_pos).trans_le (d.nonneg x), hx⟩
    obtain ⟨T, hT, hval⟩ := exists_openLift hg hgx
    have hder := hval.mfderiv_eq (I := HS) (I' := CP)
    have hsm : ContMDiff CP CP ∞ (Subtype.val : Cylinder M d.a → Boundary M × ℝ) :=
      contMDiff_subtype_val
    rw [mfderiv_comp x (hsm.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))] at hder
    have hc : Injective ((mfderiv CP CP Subtype.val (T x)).comp (mfderiv HS CP T x)) := by
      rw [hder]
      exact (tangentSpaceCast CP _ _).injective.comp
        (d.cylinderCoordinates_mfderiv_injective (d.sublevel hx))
    have hTin : Injective (mfderiv HS CP T x) := Function.Injective.of_comp hc
    have hEq : d.inclusion =ᶠ[𝓝 x] d.cylMap ∘ T := by
      filter_upwards [hval] with y hy
      exact (cylinderMap_coordinates_eq_embed d.e d.source d.zero d.read d.width_pos d.width_le
        d.sublevel y hy).symm
    rw [hEq.mfderiv_eq, mfderiv_comp x (d.smooth_cylMap.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp))]
    exact (d.cylMap_mfderiv_injective (T x)).comp hTin
  · have hi : x ∈ Interior M := (d.pos_iff x).1 (d.width_pos.trans_le (le_of_not_gt hx))
    obtain ⟨T, hT, hval⟩ := exists_openLift (g := id) (I := HS) (J := HS)
      (x := x) (U := Interior M) contMDiffAt_id hi
    have hder := hval.mfderiv_eq (I := HS) (I' := HS)
    have hsm : ContMDiff HS HS ∞ (Subtype.val : Interior M → M) := contMDiff_subtype_val
    rw [mfderiv_comp x (hsm.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp)),
      mfderiv_id] at hder
    have hc : Injective ((mfderiv HS HS Subtype.val (T x)).comp (mfderiv HS HS T x)) := by
      rw [hder]
      exact (tangentSpaceCast HS _ _).injective
    have hTin : Injective (mfderiv HS HS T x) := Function.Injective.of_comp hc
    have hEq : d.inclusion =ᶠ[𝓝 x] d.intMap ∘ T := by
      filter_upwards [hval] with y hy
      exact congrArg d.inclusion hy.symm
    rw [hEq.mfderiv_eq, mfderiv_comp x (d.smooth_intMap.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp))]
    exact (d.intMap_mfderiv_injective (T x)).comp hTin

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.inclusion_mfderiv_injective
