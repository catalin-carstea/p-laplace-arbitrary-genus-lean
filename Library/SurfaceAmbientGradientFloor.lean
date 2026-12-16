import SurfaceExtensionTangent
import SurfaceIntrinsicGradientFloor

noncomputable section

open Bundle Function Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ)

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Pull the actual neighborhood solution back to the original surface
and bound the intrinsic length of its differential there. -/
theorem Data.exists_intrinsicGradient_floor_of_ambient
    (d : Data M) (W : Opens d.Space) (hW : range d.inclusion ⊆ W)
    (u : W → ℝ) (hu : ContMDiff IA IR ∞ u) (hNonzero : ∀ y, mfderiv IA IR u y ≠ 0)
    (g : ContinuousRiemannianMetric (EuclideanSpace ℝ (Fin 2)) (TangentSpace HS : M → Type _)) :
    let j (x : M) : W := ⟨d.inclusion x,hW (mem_range_self x)⟩
    letI : RiemannianBundle (TangentSpace HS : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ ‖mgradient HS (u ∘ j) x‖ := by
  intro j
  let _ : RiemannianBundle (TangentSpace HS : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hj : ContMDiff HS IA ∞ j := fun x =>
    ((ContMDiffAt.subtypeVal_comp_iff W j x).mp d.smooth_inclusion.contMDiffAt).contMDiffWithinAt
  have hjInj (x : M) : Injective (mfderiv HS IA j x) := by
    have hChain := mfderiv_comp x
      ((contMDiff_subtype_val : ContMDiff IA IA ∞ (Subtype.val : W → d.Space)).mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (by simp))
    change mfderiv HS IA d.inclusion x = _ at hChain
    intro v w hEqual
    apply d.inclusion_mfderiv_injective x
    rw [hChain]
    exact congrArg (mfderiv IA IA (Subtype.val : W → d.Space) (j x)) hEqual
  have hRead (x : M) : mfderiv HS IR (u ∘ j) x ≠ 0 := by
    intro hZero
    have hChain := mfderiv_comp x (hu.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    have hSurj := LinearMap.injective_iff_surjective.mp (hjInj x)
    apply hNonzero (j x)
    ext w
    obtain ⟨v,rfl⟩ := hSurj w
    exact DFunLike.congr_fun (hChain.symm.trans hZero) v
  exact exists_intrinsicGradient_floor ((hu.comp hj).of_le (by simp)) hRead

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_intrinsicGradient_floor_of_ambient
