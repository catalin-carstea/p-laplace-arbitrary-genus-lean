import HalfSpaceBoundaryFlow
import SurfaceSmoothCollarAssembly
import TauCeti.Geometry.Manifold.Boundary.Collar.Basic

noncomputable section

open Set Function Manifold
open scoped ContDiff Manifold

namespace PLaplaceGenus

open TauCeti.HalfSpaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Tangential := EuclideanSpace ℝ (Fin 1)
private abbrev Coord := EuclideanSpace ℝ (Fin 2)

/-- Linear coordinates with the normal scalar in the first slot. -/
def surfaceNormalSplit : (ℝ × Tangential) ≃L[ℝ] Coord :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ Tangential).trans
    (((ContinuousLinearEquiv.refl ℝ Tangential).prodCongr
      ((EuclideanSpace.equiv (Fin 1) ℝ).trans
        (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 ↦ ℝ))).symm).trans
      (TauCeti.EuclideanHalfSpace.collarAmbientEquiv 1))

@[simp] theorem surfaceNormalSplit_apply_normal (z : ℝ × Tangential) :
    surfaceNormalSplit z 0 = z.1 := by
  simp [surfaceNormalSplit]

theorem surfaceNormalSplit_mem_range (z : ℝ × Tangential) :
    surfaceNormalSplit z ∈ range HS ↔ z ∈ upperHalfSpace Tangential := by
  rw [range_modelWithCornersEuclideanHalfSpace, mem_upperHalfSpace]
  change (0 ≤ surfaceNormalSplit z 0) ↔ 0 ≤ z.1
  rw [surfaceNormalSplit_apply_normal]

/-- Restrict a two-sided ambient local homeomorphism preserving the
half-space, using its given one-sided smoothness in both directions. -/
def surfaceHalfSpaceRestrict (e : OpenPartialHomeomorph (ℝ × Tangential) (ℝ × Tangential))
    (hside : ∀ x ∈ e.source, x ∈ upperHalfSpace Tangential ↔ e x ∈ upperHalfSpace Tangential)
    (hf : ContDiffOn ℝ ∞ e (upperHalfSpace Tangential ∩ e.source))
    (hg : ContDiffOn ℝ ∞ e.symm (upperHalfSpace Tangential ∩ e.target)) :
    PartialDiffeomorph HS HS H H ∞ := by
  let s : H → ℝ × Tangential := fun x ↦ surfaceNormalSplit.symm (HS x)
  let j : (ℝ × Tangential) → H := fun z ↦ (𝓡∂ 2).symm (surfaceNormalSplit z)
  have hside₀ (x : H) : s x ∈ upperHalfSpace Tangential := by
    apply (surfaceNormalSplit_mem_range _).mp
    simp [s]
  have hSide_inv {y : ℝ × Tangential} (hy : y ∈ e.target)
      (hy' : y ∈ upperHalfSpace Tangential) : e.symm y ∈ upperHalfSpace Tangential :=
    (hside _ (e.map_target hy)).mpr (by rwa [e.right_inv hy])
  have hjs (x : H) : j (s x) = x := by
    dsimp only [s, j]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (𝓡∂ 2).left_inv x
  have hsj {z : ℝ × Tangential} (hz : z ∈ upperHalfSpace Tangential) : s (j z) = z := by
    dsimp only [s, j]
    rw [(𝓡∂ 2).right_inv ((surfaceNormalSplit_mem_range _).mpr hz),
      ContinuousLinearEquiv.symm_apply_apply]
  have hsmooth : ContMDiff HS 𝓘(ℝ, ℝ × Tangential) ∞ s :=
    surfaceNormalSplit.symm.contDiff.contMDiff.comp (𝓡∂ 2).contMDiff
  have hjsmooth : ContMDiffOn 𝓘(ℝ, ℝ × Tangential) HS ∞ j (upperHalfSpace Tangential) :=
    (𝓡∂ 2).contMDiffOn_symm.comp surfaceNormalSplit.contDiff.contMDiff.contMDiffOn
      (fun z hz ↦ (surfaceNormalSplit_mem_range z).mpr hz)
  refine
    { toFun := j ∘ e ∘ s
      invFun := j ∘ e.symm ∘ s
      source := s ⁻¹' e.source
      target := s ⁻¹' e.target
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := e.open_source.preimage hsmooth.continuous
      open_target := e.open_target.preimage hsmooth.continuous
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }
  · intro x hx
    change s (j (e (s x))) ∈ e.target
    rw [hsj ((hside _ hx).mp (hside₀ x))]
    exact e.map_source hx
  · intro y hy
    change s (j (e.symm (s y))) ∈ e.source
    rw [hsj (hSide_inv hy (hside₀ y))]
    exact e.map_target hy
  · intro x hx
    change j (e.symm (s (j (e (s x))))) = x
    rw [hsj ((hside _ hx).mp (hside₀ x)), e.left_inv hx, hjs x]
  · intro y hy
    change j (e (s (j (e.symm (s y))))) = y
    rw [hsj (hSide_inv hy (hside₀ y)), e.right_inv hy, hjs y]
  · exact hjsmooth.comp
      (hf.contMDiffOn.comp hsmooth.contMDiffOn (fun x hx ↦ ⟨hside₀ x, hx⟩))
      (fun x hx ↦ (hside _ hx).mp (hside₀ x))
  · exact hjsmooth.comp
      (hg.contMDiffOn.comp hsmooth.contMDiffOn (fun y hy ↦ ⟨hside₀ y, hy⟩))
      (fun y hy ↦ hSide_inv hy (hside₀ y))

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceHalfSpaceRestrict
