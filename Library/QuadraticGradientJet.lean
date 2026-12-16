module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

public section

noncomputable section

open scoped InnerProductSpace Gradient ContDiff

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quadratic polynomial with prescribed gradient and symmetric
gradient differential at a point. -/
def quadraticPotentialJet (x a : E) (T : E →L[ℝ] E) (y : E) : ℝ :=
  ⟪a, y - x⟫_ℝ + (1 / 2) * ⟪T (y - x), y - x⟫_ℝ

omit [CompleteSpace E] in
theorem hasFDerivAt_quadraticPotentialJet (x a : E) (T : E →L[ℝ] E)
    (hT : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) (y : E) :
    HasFDerivAt (quadraticPotentialJet x a T) (innerSL ℝ (a + T (y - x))) y := by
  have h₁ := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have h₂ := (T.hasFDerivAt.comp y h₁)
  have hL := (innerSL ℝ a).hasFDerivAt.comp y h₁
  have hQ := (h₂.inner ℝ h₁).const_mul (1 / 2)
  convert hL.add hQ using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    add_apply, smul_apply, smul_eq_mul, inner_add_left, Function.comp_apply, id_eq,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  rw [hT v (y - x), real_inner_comm v (T (y - x))]
  ring

theorem gradient_quadraticPotentialJet (x a : E) (T : E →L[ℝ] E)
    (hT : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) :
    ∇ (quadraticPotentialJet x a T) = fun y => a + T (y - x) := by
  funext y
  rw [gradient, (hasFDerivAt_quadraticPotentialJet x a T hT y).fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (a + T (y - x))

omit [CompleteSpace E] in
theorem contDiff_quadraticPotentialJet {n : ℕ∞ω} (x a : E) (T : E →L[ℝ] E) :
    ContDiff ℝ n (quadraticPotentialJet x a T) := by
  unfold quadraticPotentialJet
  have h : ContDiff ℝ n (fun y : E => y - x) := contDiff_id.sub contDiff_const
  exact ((innerSL ℝ a).contDiff.comp h).add
    (contDiff_const.mul ((T.contDiff.comp h).inner ℝ h))

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFDerivAt_quadraticPotentialJet
#print axioms PLaplaceGenus.gradient_quadraticPotentialJet
