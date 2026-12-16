import SurfaceDoubleSeam

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
variable (d : Data M)

abbrev Piece : Option Bool → Type _
  | none => cylCopy M d.a
  | some _ => intCopy M

instance (i : Option Bool) : TopologicalSpace (Piece d i) := by cases i <;> exact inferInstance
instance (i : Option Bool) : ChartedSpace E₂ (Piece d i) := by cases i <;> exact inferInstance
instance (i : Option Bool) : IsManifold (𝓡 2) ∞ (Piece d i) := by cases i <;> exact inferInstance

def pieceMap : (i : Option Bool) → Piece d i → Space d
  | none => cylinder d ∘ cylinderDiffeomorph.symm
  | some sw => intSheet d sw ∘ interiorDiffeomorph.symm

theorem pieceOpen (i : Option Bool) : IsOpenEmbedding (pieceMap d i) := by
  cases i with
  | none => exact (cylinder_openEmbedding d).comp cylinderDiffeomorph.toHomeomorph.symm.isOpenEmbedding
  | some sw => exact (intSheet_openEmbedding d sw).comp interiorDiffeomorph.toHomeomorph.symm.isOpenEmbedding

theorem pieceCover (z : Space d) : ∃ i q, pieceMap d i q = z := by
  rcases lt_trichotomy (signedTime d z) 0 with hn | hz | hp
  · obtain ⟨x, hx⟩ := (show z ∈ range (backInterior d) by rw [backInterior_range]; exact hn)
    change intSheet d true x = z at hx
    refine ⟨some true, interiorDiffeomorph x, ?_⟩
    simpa only [pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply] using hx
  · obtain ⟨x, hx⟩ := (show z ∈ range (cylinder d) by
      rw [cylinder_range]
      change |signedTime d z| < d.a
      rw [hz, abs_zero]
      exact d.width_pos)
    refine ⟨none, cylinderDiffeomorph x, ?_⟩
    simpa only [pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply] using hx
  · obtain ⟨x, hx⟩ := (show z ∈ range (frontInterior d) by rw [frontInterior_range]; exact hp)
    change intSheet d false x = z at hx
    refine ⟨some false, interiorDiffeomorph x, ?_⟩
    simpa only [pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply] using hx

theorem pieceDeck (i j : Option Bool) (x : Piece d i) (y : Piece d j)
    (hxy : pieceMap d i x = pieceMap d j y) :
    ∃ T : Piece d i → Piece d j, ContMDiffAt (𝓡 2) (𝓡 2) ∞ T x ∧
      pieceMap d j ∘ T =ᶠ[𝓝 x] pieceMap d i := by
  cases i with
  | none =>
    cases j with
    | none => exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
    | some sw =>
      let p := cylinderDiffeomorph.symm x
      have hp : 0 < (flipIf sw p).val.2 := oldCylinder_time_positive d sw hxy
      obtain ⟨T, hT, hTeq⟩ := cylinder_to_sheet d sw hp
      refine ⟨interiorDiffeomorph ∘ T ∘ cylinderDiffeomorph.symm,
        interiorDiffeomorph.contMDiff.contMDiffAt.comp x
          (hT.comp x cylinderDiffeomorph.symm.contMDiff.contMDiffAt), ?_⟩
      filter_upwards [cylinderDiffeomorph.symm.continuous.continuousAt.eventually hTeq] with z hz
      simpa only [pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply] using hz
  | some sw =>
    cases j with
    | none =>
      let p := interiorDiffeomorph.symm x
      have hp : d.f p < d.a := by
        have hh := congrArg (fun z ↦ |signedTime d z|) hxy
        have hleft : |signedTime d (pieceMap d (some sw) x)| = d.f p := by
          cases sw
          · exact abs_of_nonneg (d.nonneg _)
          · rw [show signedTime d (pieceMap d (some true) x) = -d.f p from rfl,
              abs_neg, abs_of_nonneg (d.nonneg _)]
        rw [hleft] at hh
        exact hh.symm ▸ abs_lt.mpr (cylinderDiffeomorph.symm y).property.2
      obtain ⟨T, hT, hTeq⟩ := sheet_to_cylinder d hp sw
      let G : Piece d (some sw) → M := Subtype.val ∘ interiorDiffeomorph.symm
      have hG : ContMDiff (𝓡 2) HS ∞ G :=
        contMDiff_subtype_val.comp interiorDiffeomorph.symm.contMDiff
      refine ⟨cylinderDiffeomorph ∘ T ∘ G,
        cylinderDiffeomorph.contMDiff.contMDiffAt.comp x (hT.comp x hG.contMDiffAt), ?_⟩
      filter_upwards [hG.continuous.continuousAt.eventually hTeq] with z hz
      simpa only [pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply, G, intSheet] using hz
    | some sw' =>
      by_cases he : sw = sw'
      · subst sw'
        exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
      · have hcontra : frontInterior d (interiorDiffeomorph.symm x) =
            backInterior d (interiorDiffeomorph.symm y) ∨
          frontInterior d (interiorDiffeomorph.symm y) =
            backInterior d (interiorDiffeomorph.symm x) := by
          cases sw <;> cases sw'
          · exact (he rfl).elim
          · exact Or.inl hxy
          · exact Or.inr hxy.symm
          · exact (he rfl).elim
        have hsign (p q : Interior M) (heq : frontInterior d p = backInterior d q) : False := by
          have hp : 0 < signedTime d (frontInterior d p) := (d.pos_iff _).2 p.property
          have hq : signedTime d (backInterior d q) < 0 := neg_lt_zero.mpr ((d.pos_iff _).2 q.property)
          rw [heq] at hp
          exact lt_asymm hp hq
        exact (hcontra.elim (hsign _ _) (hsign _ _)).elim

instance : ChartedSpace E₂ (Space d) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (pieceOpen d) (pieceCover d)

instance : IsManifold (𝓡 2) ∞ (Space d) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (pieceOpen d) (pieceCover d) (pieceDeck d)

theorem smooth_pieceMap (i : Option Bool) : ContMDiff (𝓡 2) (𝓡 2) ∞ (pieceMap d i) :=
  TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding (pieceOpen d) (pieceCover d) (pieceDeck d) i

theorem smooth_cylinder : ContMDiff CP (𝓡 2) ∞ (cylinder d) := by
  have h := (smooth_pieceMap d none).comp cylinderDiffeomorph.contMDiff
  convert h using 1
  funext q
  change cylinder d q = cylinder d (cylinderDiffeomorph.symm (cylinderDiffeomorph q))
  rw [Diffeomorph.symm_apply_apply]

theorem smooth_intSheet (sw : Bool) : ContMDiff HS (𝓡 2) ∞ (intSheet d sw) := by
  have h := (smooth_pieceMap d (some sw)).comp interiorDiffeomorph.contMDiff
  convert h using 1
  funext q
  change intSheet d sw q = intSheet d sw (interiorDiffeomorph.symm (interiorDiffeomorph q))
  rw [Diffeomorph.symm_apply_apply]

/-- Both closed halves are smoothly embedded across the seam. -/
theorem smooth_sheet (sw : Bool) : ContMDiff HS (𝓡 2) ∞ (sheet d sw) := by
  intro x
  by_cases hx : d.f x < d.a
  · obtain ⟨T, hT, hTeq⟩ := sheet_to_cylinder d hx sw
    exact (((smooth_cylinder d).contMDiffAt.comp x hT).congr_of_eventuallyEq hTeq.symm).contMDiffWithinAt
  · have hi : x ∈ Interior M := (d.pos_iff x).1 (d.width_pos.trans_le (le_of_not_gt hx))
    obtain ⟨T, hT, he⟩ := exists_openLift (g := id) (I := HS) (J := HS)
      (x := x) (U := Interior M) contMDiffAt_id hi
    have hEq : sheet d sw =ᶠ[𝓝 x] intSheet d sw ∘ T := by
      filter_upwards [he] with y hy
      exact congrArg (sheet d sw) hy.symm
    exact (((smooth_intSheet d sw).contMDiffAt.comp x hT).congr_of_eventuallyEq hEq).contMDiffWithinAt

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.pieceDeck
#print axioms PLaplaceGenus.SurfaceDouble.smooth_sheet
