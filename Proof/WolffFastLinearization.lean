import Proof.WolffCellFluxDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The h=0 part of the normalized divergence on the two fast covector jets. -/
noncomputable def fastProfileFluxResidual (p : ℝ) (J : E → E) (a a' : E) : ℝ :=
  (p - 1) * J a 0 + fderiv ℝ J a a' 1

private theorem affine_fast_hasDerivAt (x v : E) :
    HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
  simpa only [id_eq, one_smul] using
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)

/-- Linearization commutes with the fast derivative of the flux by
symmetry of the second differential. -/
theorem hasDerivAt_fastProfileFluxResidual_perturbation
    (p : ℝ) (J : E → E) (hJ : ContDiff ℝ 2 J)
    {a w : ℝ → E} {s : ℝ} {a' w' : E}
    (ha : HasDerivAt a a' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun r : ℝ => fastProfileFluxResidual p J (a s + r • w s) (a' + r • w'))
      ((p - 1) * fderiv ℝ J (a s) (w s) 0 +
        deriv (fun t => fderiv ℝ J (a t) (w t)) s 1) 0 := by
  let e₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hJ₁ : Differentiable ℝ J := hJ.differentiable (by norm_num)
  have hJ₂ : Differentiable ℝ (fderiv ℝ J) :=
    (hJ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hJ₁a := (hJ₁ (a s)).hasFDerivAt
  have hJ₂a := (hJ₂ (a s)).hasFDerivAt
  have hpath := affine_fast_hasDerivAt (a s) (w s)
  have hprime := affine_fast_hasDerivAt a' w'
  have h₀ := e₀.hasFDerivAt.comp_hasDerivAt 0
    (hJ₁a.comp_hasDerivAt_of_eq 0 hpath (by simp))
  have h₂ := hJ₂a.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have h₁ := e₁.hasFDerivAt.comp_hasDerivAt 0 (h₂.clm_apply hprime)
  have hr := (h₀.const_mul (p - 1)).add h₁
  have hs := (hJ₂a.comp_hasDerivAt s ha).clm_apply hw
  have hswap := (hJ.contDiffAt (x := a s)).isSymmSndFDerivAt (by simp) (w s) a'
  change fderiv ℝ (fderiv ℝ J) (a s) (w s) a' =
    fderiv ℝ (fderiv ℝ J) (a s) a' (w s) at hswap
  change HasDerivAt (fun t => fderiv ℝ J (a t) (w t)) _ s at hs
  rw [hs.deriv]
  simpa only [fastProfileFluxResidual, Pi.add_def, comp_apply, zero_smul, add_zero,
    hswap, e₀, e₁, EuclideanSpace.coe_proj] using hr

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.hasDerivAt_fastProfileFluxResidual_perturbation
