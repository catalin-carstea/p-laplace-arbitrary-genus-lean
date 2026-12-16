import SurfaceDoubleTangent
import SurfaceDoubleOrientationTransition
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

noncomputable section

open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
variable [Nonempty (Boundary M)]
variable (d : Data M)

local instance : IsManifold (𝓡 1) ∞ (Boundary M) :=
  TauCeti.isManifold_boundary (n := 1) (M := M) (k := ∞)

instance (i : Option Bool) : Nonempty (Piece d i) := by
  obtain ⟨b⟩ := ‹Nonempty (Boundary M)›
  let q : Cylinder M d.a := ⟨(b, d.a / 2), mem_univ _, by linarith [d.width_pos],
    by linarith [d.width_pos]⟩
  cases i
  · exact ⟨cylinderDiffeomorph q⟩
  · have hp : cylinder d q ∈ range (frontInterior d) := by
      rw [frontInterior_range]
      change 0 < d.a / 2
      exact half_pos d.width_pos
    obtain ⟨x, _⟩ := hp
    exact ⟨interiorDiffeomorph x⟩

def pieceRead (i : Option Bool) : Space d → Piece d i :=
  ((pieceOpen d i).toOpenPartialHomeomorph (pieceMap d i)).symm

theorem pieceRead_apply (i : Option Bool) (q : Piece d i) :
    pieceRead d i (pieceMap d i q) = q :=
  IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ (pieceOpen d i)

theorem smoothOn_pieceRead (i : Option Bool) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (pieceRead d i) (range (pieceMap d i)) := by
  exact TauCeti.contMDiffOn_symm_chartedSpaceOfIsOpenEmbedding (pieceOpen d) (pieceCover d)
    (pieceDeck d) i

def sheetRegion (sw : Bool) : Set (Space d) := range (intSheet d sw)

omit [Nonempty (Boundary M)] in
theorem isOpen_sheetRegion (sw : Bool) : IsOpen (sheetRegion d sw) :=
  (intSheet_openEmbedding d sw).isOpen_range

omit [Nonempty (Boundary M)] in
theorem sheetRegion_sign (sw : Bool) {z : Space d} : z ∈ sheetRegion d sw ↔
    0 < sheetTime sw (signedTime d z) := by
  cases sw
  · exact Set.ext_iff.mp (frontInterior_range d) z
  · change z ∈ range (backInterior d) ↔ 0 < -signedTime d z
    rw [backInterior_range]
    exact ⟨fun h ↦ neg_pos.mpr h, fun h ↦ neg_pos.mp h⟩

theorem abs_time_eq_sheetTime (sw : Bool) {t : ℝ} (h : 0 < sheetTime sw t) :
    |t| = sheetTime sw t := by
  cases sw
  · change 0 < t at h
    exact abs_of_nonneg h.le
  · change 0 < -t at h
    exact abs_of_nonpos (neg_pos.mp h).le

def originalProjection (z : Space d) : M := z.val.1

theorem smoothOn_originalProjection (sw : Bool) :
    ContMDiffOn (𝓡 2) HS ∞ (originalProjection d) (sheetRegion d sw) := by
  have hsub : sheetRegion d sw ⊆ range (pieceMap d (some sw)) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨interiorDiffeomorph q, by simp only [pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply]⟩
  have hread := (smoothOn_pieceRead d (some sw)).mono hsub
  have hG : ContMDiff (𝓡 2) HS ∞ (Subtype.val ∘ (interiorDiffeomorph (M := M)).symm) :=
    contMDiff_subtype_val.comp interiorDiffeomorph.symm.contMDiff
  apply (hG.comp_contMDiffOn hread).congr
  intro z hz
  obtain ⟨q, rfl⟩ := hsub hz
  simp only [originalProjection, Function.comp_apply, pieceRead_apply]
  cases sw <;> rfl

theorem originalProjection_mfderiv_surjective (sw : Bool) {z : Space d} (hz : z ∈ sheetRegion d sw) :
    Surjective (mfderiv (𝓡 2) HS (originalProjection d) z) := by
  obtain ⟨q, rfl⟩ := hz
  have hsm := (smoothOn_originalProjection d sw).contMDiffAt
    ((isOpen_sheetRegion d sw).mem_nhds (mem_range_self q))
  have hval : originalProjection d ∘ intSheet d sw = (Subtype.val : Interior M → M) := by
    cases sw <;> rfl
  have hd := mfderiv_comp q (hsm.mdifferentiableAt (by simp))
    ((smooth_intSheet d sw).mdifferentiableAt (by simp))
  rw [hval, TauCeti.Manifold.mfderiv_subtype_val] at hd
  have hsurj : Surjective (mfderiv (𝓡 2) HS (originalProjection d) (intSheet d sw q) ∘
      mfderiv HS (𝓡 2) (intSheet d sw) q) := by
    change Surjective (((mfderiv (𝓡 2) HS (originalProjection d) (intSheet d sw q)).comp
      (mfderiv HS (𝓡 2) (intSheet d sw) q)))
    rw [← hd]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := HS) q).surjective
  exact Surjective.of_comp hsurj

def collarRegion : Set (Space d) := range (cylinder d)

omit [Nonempty (Boundary M)] in
theorem isOpen_collarRegion : IsOpen (collarRegion d) := (cylinder_openEmbedding d).isOpen_range

def collarRead : Space d → Cylinder M d.a :=
  cylinderDiffeomorph.symm ∘ pieceRead d none

theorem collarRead_apply (q : Cylinder M d.a) : collarRead d (cylinder d q) = q := by
  have h : cylinder d q = pieceMap d none (cylinderDiffeomorph q) := by
    simp only [pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply]
  rw [h]
  simp only [collarRead, Function.comp_apply, pieceRead_apply, Diffeomorph.symm_apply_apply]

theorem cylinder_collarRead {z : Space d} (hz : z ∈ collarRegion d) :
    cylinder d (collarRead d z) = z := by
  obtain ⟨q, rfl⟩ := hz
  rw [collarRead_apply]

def collarCoordinates : Space d → Boundary M × ℝ := Subtype.val ∘ collarRead d

theorem smoothOn_collarCoordinates : ContMDiffOn (𝓡 2) CP ∞ (collarCoordinates d) (collarRegion d) := by
  have hsub : collarRegion d ⊆ range (pieceMap d none) := by
    rintro _ ⟨q, rfl⟩
    exact ⟨cylinderDiffeomorph q, by simp only [pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply]⟩
  have h := (smoothOn_pieceRead d none).mono hsub
  have hG : ContMDiff (𝓡 2) CP ∞ (Subtype.val ∘ (cylinderDiffeomorph (M := M) (a := d.a)).symm) :=
    contMDiff_subtype_val.comp cylinderDiffeomorph.symm.contMDiff
  exact hG.comp_contMDiffOn h

theorem collarCoordinates_mfderiv_surjective {z : Space d} (hz : z ∈ collarRegion d) :
    Surjective (mfderiv (𝓡 2) CP (collarCoordinates d) z) := by
  obtain ⟨q, rfl⟩ := hz
  have hsm := (smoothOn_collarCoordinates d).contMDiffAt
    ((isOpen_collarRegion d).mem_nhds (mem_range_self q))
  have hval : collarCoordinates d ∘ cylinder d = (Subtype.val : Cylinder M d.a → Boundary M × ℝ) := by
    funext r
    simp only [collarCoordinates, Function.comp_apply, collarRead_apply]
  have hd := mfderiv_comp q (hsm.mdifferentiableAt (by simp))
    ((smooth_cylinder d).mdifferentiableAt (by simp))
  rw [hval, TauCeti.Manifold.mfderiv_subtype_val] at hd
  have hsurj : Surjective (mfderiv (𝓡 2) CP (collarCoordinates d) (cylinder d q) ∘
      mfderiv CP (𝓡 2) (cylinder d) q) := by
    change Surjective (((mfderiv (𝓡 2) CP (collarCoordinates d) (cylinder d q)).comp
      (mfderiv CP (𝓡 2) (cylinder d) q)))
    rw [← hd]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := CP) q).surjective
  exact Surjective.of_comp hsurj

theorem collarCoordinates_time {z : Space d} (hz : z ∈ collarRegion d) :
    (collarCoordinates d z).2 = signedTime d z := by
  rw [← cylinder_collarRead d hz]
  change _ = (collarRead d z).val.2
  simp only [collarCoordinates, Function.comp_apply, collarRead_apply]

theorem originalProjection_eq_sheetProjection {sw : Bool} {z : Space d}
    (hs : z ∈ sheetRegion d sw) (hc : z ∈ collarRegion d) :
    sheetProjection d sw (collarCoordinates d z) = originalProjection d z := by
  have heq := cylinder_collarRead d hc
  have ht := abs_time_eq_sheetTime sw ((sheetRegion_sign d sw).mp hs)
  change d.e ((collarRead d z).val.1, normalRay (sheetTime sw (collarCoordinates d z).2)) = z.val.1
  rw [collarCoordinates_time d hc, ← ht, ← collarCoordinates_time d hc]
  exact congrArg (originalProjection d) heq

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.originalProjection_eq_sheetProjection
