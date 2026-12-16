import WolffEnlargedSublevelManifold
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

noncomputable section

open Set Function Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "I" => 𝓡 2
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The supplied developing immersion is injective on sufficiently
small open patches of the carrier, including at its outer edge, by
using its local inverse on the boundaryless ambient neighborhood. -/
theorem Data.exists_enlargedSublevel_injective_neighborhoods (d : Data M)
    {δ : ℝ}
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (κ : U → E) (hκ : ContMDiff I I ∞ κ) (hImm : ∀ z, Injective (mfderiv I I κ z)) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    ∀ x : S, ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ InjOn (κ ∘ j) V := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let j (x : S) : U := ⟨x.val,hU x.property⟩
  change ∀ x : S, ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ InjOn (κ ∘ j) V
  intro x
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjI : Injective j := fun y z he => Subtype.ext (congrArg (Subtype.val : U → d.Space) he)
  have hloc := isLocalDiffeomorphAt_of_injective_mfderiv
    hκ.contMDiffOn isOpen_univ (mem_univ (j x)) BoundarylessManifold.isInteriorPoint
    (by simp) (hImm (j x)) rfl
  let e := hloc.localInverse
  let V := j ⁻¹' e.target
  refine ⟨V,e.open_target.preimage hj,hloc.localInverse_mem_target,?_⟩
  intro y hy z hz he
  apply hjI
  exact (hloc.localInverse_left_inv hy).symm.trans
    ((congrArg e he).trans (hloc.localInverse_left_inv hz))

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_enlargedSublevel_injective_neighborhoods
