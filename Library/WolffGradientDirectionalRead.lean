import WolffOffCriticalDifferentiatedTests
import TauCeti.Analysis.Calculus.Gradient

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "L" => E →L[ℝ] E

/-- The gradient of one direction derivative is the same direction
derivative of the gradient, on the open set where the potential is C².
This only uses finite-order mixed partial symmetry. -/
theorem gradient_directional_fderiv_eq
    {Ω : Opens E} {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (v : E)
    {x : E} (hx : x ∈ Ω) :
    ∇ (fun y : E => fderiv ℝ u y v) x = fderiv ℝ (∇ u) x v := by
  let T : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hGrad₁ : ContDiffOn ℝ 1 (∇ u) Ω :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen Ω.isOpen (by norm_num))
  have hD := ((hGrad₁.differentiableOn (by decide)).differentiableAt (Ω.isOpen.mem_nhds hx))
  have hSym := ((hu x hx).contDiffAt (Ω.isOpen.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hFun : (fun y => fderiv ℝ u y v) = T.flip v ∘ ∇ u := by
    funext y
    exact (congrArg (fun D : E →L[ℝ] ℝ => D v) (toDual_gradient (f := u) (x := y))).symm
  have hF : fderiv ℝ (fderiv ℝ u) x = T.comp (fderiv ℝ (∇ u) x) := by
    have hRead : fderiv ℝ u = T ∘ ∇ u := funext fun y => (toDual_gradient (f := u) (x := y)).symm
    rw [hRead]
    exact (T.hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, hFun, ((T.flip v).hasFDerivAt.comp x hD.hasFDerivAt).fderiv]
  apply ContinuousLinearMap.ext
  intro w
  change T (fderiv ℝ (∇ u) x w) v = T (fderiv ℝ (∇ u) x v) w
  simpa only [hF, ContinuousLinearMap.comp_apply] using hSym w v

#print axioms gradient_directional_fderiv_eq
end PLaplaceGenus.Wolff
