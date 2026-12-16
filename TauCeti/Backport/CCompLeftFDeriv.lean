-- Backport of the `CompLeft` section of `Mathlib/Analysis/Calculus/FDeriv/Linear.lean` from
-- Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727: `ContinuousLinearMap.comp_hasFDerivAtFilter`,
-- `comp_hasStrictFDerivAt`, `comp_hasFDerivAt`, `comp_hasFDerivWithinAt`,
-- `comp_differentiableWithinAt`, `comp_differentiableOn`, `comp_differentiableAt`,
-- `comp_differentiable`, `fderiv_comp_left`, `fderivWithin_comp_left`.
-- These are missing from the project's Mathlib 2ddf59c8. Statements and proofs copied.
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear

public section

open Asymptotics

section CompLeft
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
variable {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
variable {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
variable (g : F →L[𝕜] G) {f : E → F} {f' : E →L[𝕜] F} {s : Set E} {x : E} {L : Filter (E × E)}

namespace ContinuousLinearMap

theorem comp_hasFDerivAtFilter (hf : HasFDerivAtFilter f f' L) :
    HasFDerivAtFilter (g ∘ f) (g ∘L f') L :=
  .of_isLittleOTVS <| by
    simpa [Function.comp_def] using g.isBigOTVS_comp.trans_isLittleOTVS hf.isLittleOTVS

theorem comp_hasStrictFDerivAt (hf : HasStrictFDerivAt f f' x) :
    HasStrictFDerivAt (g ∘ f) (g ∘L f') x :=
  g.comp_hasFDerivAtFilter hf

theorem comp_hasFDerivAt (hf : HasFDerivAt f f' x) : HasFDerivAt (g ∘ f) (g ∘L f') x :=
  g.comp_hasFDerivAtFilter hf

theorem comp_hasFDerivWithinAt (hf : HasFDerivWithinAt f f' s x) :
    HasFDerivWithinAt (g ∘ f) (g ∘L f') s x :=
  g.comp_hasFDerivAtFilter hf

theorem comp_differentiableWithinAt (hf : DifferentiableWithinAt 𝕜 f s x) :
    DifferentiableWithinAt 𝕜 (g ∘ f) s x :=
  g.comp_hasFDerivWithinAt hf.hasFDerivWithinAt |>.differentiableWithinAt

theorem comp_differentiableOn (hf : DifferentiableOn 𝕜 f s) : DifferentiableOn 𝕜 (g ∘ f) s :=
  fun x hx ↦ g.comp_differentiableWithinAt (hf x hx)

theorem comp_differentiableAt (hf : DifferentiableAt 𝕜 f x) : DifferentiableAt 𝕜 (g ∘ f) x :=
  g.comp_hasFDerivAt hf.hasFDerivAt |>.differentiableAt

theorem comp_differentiable (hf : Differentiable 𝕜 f) : Differentiable 𝕜 (g ∘ f) :=
  fun x ↦ g.comp_differentiableAt (hf x)

variable [ContinuousAdd E] [ContinuousSMul 𝕜 E] [ContinuousAdd G] [ContinuousSMul 𝕜 G] [T2Space G]

theorem fderiv_comp_left (hf : DifferentiableAt 𝕜 f x) : fderiv 𝕜 (g ∘ f) x = g ∘L fderiv 𝕜 f x :=
  g.comp_hasFDerivAt hf.hasFDerivAt |>.fderiv

theorem fderivWithin_comp_left (hf : DifferentiableWithinAt 𝕜 f s x)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    fderivWithin 𝕜 (g ∘ f) s x = g ∘L fderivWithin 𝕜 f s x :=
  g.comp_hasFDerivWithinAt hf.hasFDerivWithinAt |>.fderivWithin hs

end ContinuousLinearMap

end CompLeft
