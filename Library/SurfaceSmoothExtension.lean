import SurfaceExtensionGluing
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

theorem nonempty_data [T2Space M] [CompactSpace M] [Nonempty (Boundary M)] :
    Nonempty (Data M) := by
  obtain ⟨f, ε, e, hf, hn, hp, hε, hs, hB, hz, hr⟩ :=
    exists_surfaceSmoothCollar_withDefiningFunction (M := M)
  obtain ⟨b, hb, hh⟩ :=
    exists_surfaceBoundary_sublevel_subset hf.continuous hp e.open_target hB
  exact ⟨⟨f, min b ε, ε, e, hf, hn, hp, lt_min hb hε, min_le_right _ _, hs,
    fun x hx ↦ hh (show f x < b from (show f x < min b ε from hx).trans_le (min_le_left _ _)), hz, hr⟩⟩

variable (d : Data M)

def Data.inclusion : M → d.Space := embed d.f d.a
def Data.signedDefiningFunction (q : d.Space) : ℝ := - time q

theorem Data.inclusion_embedding : IsEmbedding d.inclusion := isEmbedding_embed d.smooth.continuous

theorem Data.compact_inclusion [CompactSpace M] : IsCompact (range d.inclusion) :=
  isCompact_range_embed d.smooth.continuous

theorem Data.inclusion_sublevel : range d.inclusion = {q | d.signedDefiningFunction q ≤ 0} := by
  rw [show range d.inclusion = range (embed d.f d.a) from rfl, range_embed d.nonneg]
  ext q
  change 0 ≤ time q ↔ -time q ≤ 0
  exact neg_nonpos.symm

theorem Data.signedDefiningFunction_cylinder (q : Cylinder M d.a) :
    d.signedDefiningFunction (d.cylMap q) = -q.val.2 := rfl

theorem Data.signedDefiningFunction_inclusion (x : M) :
    d.signedDefiningFunction (d.inclusion x) = -d.f x := rfl

theorem Data.smooth_time : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (time : d.Space → ℝ) := by
  apply (TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding d.pieceOpen d.pieceCover
    d.pieceDeck).2
  intro i
  cases i
  · exact d.smooth.comp (contMDiff_subtype_val.comp interiorDiffeomorph.symm.contMDiff)
  · change ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x : d.Piece true ↦ (cylinderDiffeomorph.symm x).val.2)
    exact (contMDiff_snd (I := 𝓡 1) (J := 𝓘(ℝ))).comp
      (contMDiff_subtype_val.comp cylinderDiffeomorph.symm.contMDiff)

theorem Data.smooth_signedDefiningFunction :
    ContMDiff (𝓡 2) 𝓘(ℝ) ∞ d.signedDefiningFunction :=
  d.smooth_time.neg

theorem Data.smooth_intMap : ContMDiff HS (𝓡 2) ∞ d.intMap := by
  have h := (d.smooth_pieceMap false).comp interiorDiffeomorph.contMDiff
  convert h using 1
  funext x
  change d.intMap x = d.intMap (interiorDiffeomorph.symm (interiorDiffeomorph x))
  rw [Diffeomorph.symm_apply_apply]

theorem Data.smooth_cylMap : ContMDiff CP (𝓡 2) ∞ d.cylMap := by
  have h := (d.smooth_pieceMap true).comp cylinderDiffeomorph.contMDiff
  convert h using 1
  funext x
  change d.cylMap x = d.cylMap (cylinderDiffeomorph.symm (cylinderDiffeomorph x))
  rw [Diffeomorph.symm_apply_apply]

/-- The compact inclusion is smooth through the zero slice. -/
theorem Data.smooth_inclusion : ContMDiff HS (𝓡 2) ∞ d.inclusion := by
  intro x
  by_cases hx : d.f x < d.a
  · obtain ⟨T, hT, he⟩ := d.interior_to_cylinder x hx
    exact ((d.smooth_cylMap.contMDiffAt.comp x hT).congr_of_eventuallyEq he.symm).contMDiffWithinAt
  · have hi : x ∈ Interior M := (d.pos_iff x).1 (d.width_pos.trans_le (le_of_not_gt hx))
    obtain ⟨T, hT, he⟩ := exists_openLift (g := id) (I := HS) (J := HS)
      (x := x) (U := Interior M) contMDiffAt_id hi
    have hEq : d.inclusion =ᶠ[𝓝 x] d.intMap ∘ T := by
      filter_upwards [he] with y hy
      exact congrArg d.inclusion hy.symm
    exact ((d.smooth_intMap.contMDiffAt.comp x hT).congr_of_eventuallyEq hEq).contMDiffWithinAt

/-- The signed defining differential is nonzero on the full cylinder. -/
theorem Data.signedDefiningFunction_mfderiv_ne_zero {q : d.Space} (hq : time q < d.a) :
    mfderiv (𝓡 2) 𝓘(ℝ) d.signedDefiningFunction q ≠ 0 := by
  obtain ⟨y, rfl⟩ := (show q ∈ range d.cylMap by rw [d.cyl_range]; exact hq)
  let line : ℝ → Boundary M × ℝ := fun t ↦ (y.val.1, y.val.2 + t)
  have hline : ContMDiffAt 𝓘(ℝ) CP ∞ line 0 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.add contMDiffAt_id)
  have hline0 : line 0 = y.val := Prod.ext rfl (add_zero _)
  have hmem : line 0 ∈ Cylinder M d.a := hline0 ▸ y.property
  obtain ⟨L, hL, hLval⟩ := exists_openLift hline hmem
  have hL0 : L 0 = y := Subtype.ext (hLval.eq_of_nhds.trans hline0)
  let curve := d.cylMap ∘ L
  have hcurve : ContMDiffAt 𝓘(ℝ) (𝓡 2) ∞ curve 0 :=
    d.smooth_cylMap.contMDiffAt.comp 0 hL
  have hcurve0 : curve 0 = d.cylMap y := congrArg d.cylMap hL0
  have heq : d.signedDefiningFunction ∘ curve =ᶠ[𝓝 0] (fun t ↦ -(y.val.2 + t)) := by
    filter_upwards [hLval] with t ht
    exact congrArg (fun q : Boundary M × ℝ ↦ -q.2) ht
  have hd : HasDerivAt (d.signedDefiningFunction ∘ curve) (-1) 0 :=
    (((hasDerivAt_id 0).const_add y.val.2).neg).congr_of_eventuallyEq heq
  intro hzero
  have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 2) (I'' := 𝓘(ℝ)) (x := 0)
    (d.smooth_signedDefiningFunction.mdifferentiableAt (by simp))
    (hcurve.mdifferentiableAt (by simp))
  have hz' : mfderiv (𝓡 2) 𝓘(ℝ) d.signedDefiningFunction (curve 0) = 0 := by
    change (fun p : d.Space ↦ (mfderiv (𝓡 2) 𝓘(ℝ) d.signedDefiningFunction p :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (curve 0) = 0
    rw [hcurve0]
    exact hzero
  rw [hz', ContinuousLinearMap.zero_comp] at hcomp
  have hd' := hd.hasFDerivAt.hasMFDerivAt
  rw [hd'.mfderiv] at hcomp
  have h1 := DFunLike.congr_fun hcomp (1 : ℝ)
  change (1 : ℝ) • (-1 : ℝ) = (0 : ℝ) at h1
  rw [one_smul] at h1
  norm_num at h1

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.nonempty_data
#print axioms PLaplaceGenus.SurfaceExtension.Data.smooth_inclusion
#print axioms PLaplaceGenus.SurfaceExtension.Data.signedDefiningFunction_mfderiv_ne_zero
