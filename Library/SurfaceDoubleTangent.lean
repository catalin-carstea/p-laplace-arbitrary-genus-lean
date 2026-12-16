import SurfaceDoubleSmooth
import SurfaceExtensionTangent

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
variable (d : Data M)

theorem pieceMap_mfderiv_injective (i : Option Bool) (q : Piece d i) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (pieceMap d i) q) :=
  ((TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (pieceOpen d) (pieceCover d)
    (pieceDeck d) i q).isInvertible_mfderiv (by simp)).injective

theorem intSheet_mfderiv_injective (sw : Bool) (q : Interior M) :
    Injective (mfderiv HS (𝓡 2) (intSheet d sw) q) := by
  have heq : intSheet d sw = pieceMap d (some sw) ∘ interiorDiffeomorph := by
    funext y
    change intSheet d sw y = intSheet d sw (interiorDiffeomorph.symm (interiorDiffeomorph y))
    rw [Diffeomorph.symm_apply_apply]
  rw [heq, mfderiv_comp q ((smooth_pieceMap d (some sw)).mdifferentiableAt (by simp))
    (interiorDiffeomorph.contMDiff.mdifferentiableAt (by simp))]
  have hD := (interiorDiffeomorph.toPartialDiffeomorph.isLocalDiffeomorphAt HS (𝓡 2) ∞
    (x := q) (mem_univ q)).isInvertible_mfderiv (by simp)
  exact (pieceMap_mfderiv_injective d (some sw) _).comp hD.injective

theorem cylinder_mfderiv_injective (q : Cylinder M d.a) :
    Injective (mfderiv CP (𝓡 2) (cylinder d) q) := by
  have heq : cylinder d = pieceMap d none ∘ cylinderDiffeomorph := by
    funext y
    change cylinder d y = cylinder d (cylinderDiffeomorph.symm (cylinderDiffeomorph y))
    rw [Diffeomorph.symm_apply_apply]
  rw [heq, mfderiv_comp q ((smooth_pieceMap d none).mdifferentiableAt (by simp))
    (cylinderDiffeomorph.contMDiff.mdifferentiableAt (by simp))]
  have hD := (cylinderDiffeomorph.toPartialDiffeomorph.isLocalDiffeomorphAt CP (𝓡 2) ∞
    (x := q) (mem_univ q)).isInvertible_mfderiv (by simp)
  exact (pieceMap_mfderiv_injective d none _).comp hD.injective

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem flipIf_mfderiv_injective {a : ℝ} (sw : Bool) (q : Cylinder M a) :
    Injective (mfderiv CP CP (flipIf sw) q) := by
  have heq : flipIf sw ∘ flipIf sw = (id : Cylinder M a → Cylinder M a) :=
    funext (flipIf_flipIf sw)
  have hdiff := mfderiv_comp (I := CP) (I' := CP) (I'' := CP) q
    ((smooth_flipIf sw).mdifferentiableAt (by simp)) ((smooth_flipIf sw).mdifferentiableAt (by simp))
  rw [heq, mfderiv_id] at hdiff
  exact Injective.of_comp (show Injective ((mfderiv CP CP (flipIf sw) (flipIf sw q)).comp
    (mfderiv CP CP (flipIf sw) q)) from by rw [← hdiff]; exact fun _ _ h ↦ h)

theorem sheet_mfderiv_injective (sw : Bool) (x : M) :
    Injective (mfderiv HS (𝓡 2) (sheet d sw) x) := by
  by_cases hx : d.f x < d.a
  · obtain ⟨T, hT, heq⟩ := d.interior_to_cylinder x hx
    have hdOld := heq.mfderiv_eq (I := HS) (I' := (𝓡 2))
    rw [mfderiv_comp x (d.smooth_cylMap.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp))] at hdOld
    have hTinj : Injective (mfderiv HS CP T x) :=
      Injective.of_comp (show Injective ((mfderiv CP (𝓡 2) d.cylMap (T x)).comp
        (mfderiv HS CP T x)) from by rw [hdOld]; exact d.inclusion_mfderiv_injective x)
    have hnew : (cylinder d ∘ (flipIf sw ∘ T)) =ᶠ[𝓝 x] sheet d sw := by
      filter_upwards [heq] with y hy
      exact cylinder_eq_sheet d sw hy
    have hcomp : Injective (mfderiv HS (𝓡 2) (cylinder d ∘ (flipIf sw ∘ T)) x) := by
      rw [mfderiv_comp x ((smooth_cylinder d).mdifferentiableAt (by simp))
          (((smooth_flipIf sw).contMDiffAt.comp x hT).mdifferentiableAt (by simp)),
        mfderiv_comp x ((smooth_flipIf sw).mdifferentiableAt (by simp))
          (hT.mdifferentiableAt (by simp))]
      exact (cylinder_mfderiv_injective d _).comp ((flipIf_mfderiv_injective sw _).comp hTinj)
    rw [hnew.mfderiv_eq (I := HS) (I' := (𝓡 2))] at hcomp
    intro u v huv
    apply hcomp
    simp only [ContinuousLinearMap.comp_apply, huv]
  · have hi : x ∈ Interior M := (d.pos_iff x).1 (d.width_pos.trans_le (le_of_not_gt hx))
    obtain ⟨T, hT, heq⟩ := exists_openLift (g := id) (I := HS) (J := HS)
      (x := x) (U := Interior M) contMDiffAt_id hi
    have hsm : ContMDiff HS HS ∞ (Subtype.val : Interior M → M) := contMDiff_subtype_val
    have hdiff := heq.mfderiv_eq (I := HS) (I' := HS)
    rw [mfderiv_comp x (hsm.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp)),
      mfderiv_id] at hdiff
    have hTinj : Injective (mfderiv HS HS T x) :=
      Injective.of_comp (show Injective ((mfderiv HS HS Subtype.val (T x)).comp
        (mfderiv HS HS T x)) from by rw [hdiff]; exact (tangentSpaceCast HS _ _).injective)
    have hnew : (intSheet d sw ∘ T) =ᶠ[𝓝 x] sheet d sw := by
      filter_upwards [heq] with y hy
      exact congrArg (sheet d sw) hy
    have hcomp : Injective (mfderiv HS (𝓡 2) (intSheet d sw ∘ T) x) := by
      rw [mfderiv_comp x ((smooth_intSheet d sw).mdifferentiableAt (by simp))
        (hT.mdifferentiableAt (by simp))]
      exact (intSheet_mfderiv_injective d sw _).comp hTinj
    rw [hnew.mfderiv_eq (I := HS) (I' := (𝓡 2))] at hcomp
    intro u v huv
    apply hcomp
    simp only [ContinuousLinearMap.comp_apply, huv]

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.sheet_mfderiv_injective
