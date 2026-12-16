import FlatBoundaryParity
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section

set_option maxHeartbeats 1000000

open Function Set
open scoped NNReal

namespace PLaplaceGenus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pull back both argument slots of a continuous bilinear form. -/
def bilinearJetPrecomp (L : X →L[ℝ] X) :
    (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ :=
  let G := X →L[ℝ] ℝ
  let H := X →L[ℝ] G
  let p : G →L[ℝ] G := (ContinuousLinearMap.compL ℝ X X ℝ).flip L
  let pre : H →L[ℝ] H :=
    ContinuousLinearMap.flipₗᵢ ℝ H (X →L[ℝ] X) H (ContinuousLinearMap.compL ℝ X X G) L
  (ContinuousLinearMap.compL ℝ X G G p).comp pre

@[simp] theorem bilinearJetPrecomp_apply (L : X →L[ℝ] X)
    (h : X →L[ℝ] X →L[ℝ] ℝ) (a b : X) :
    bilinearJetPrecomp L h a b = h (L a) (L b) := rfl

theorem norm_bilinearJetPrecomp_apply_le (L : X →L[ℝ] X)
    (h : X →L[ℝ] X →L[ℝ] ℝ) :
    ‖bilinearJetPrecomp L h‖ ≤ ‖L‖ ^ 2 * ‖h‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg (sq_nonneg _) (ContinuousLinearMap.opNorm_nonneg h))
    fun x y => ?_
  rw [bilinearJetPrecomp_apply]
  calc
    ‖h (L x) (L y)‖ ≤ ‖h (L x)‖ * ‖L y‖ := (h (L x)).le_opNorm _
    _ ≤ (‖h‖ * ‖L x‖) * ‖L y‖ :=
      mul_le_mul_of_nonneg_right (h.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖h‖ * (‖L‖ * ‖x‖)) * (‖L‖ * ‖y‖) := by
      gcongr <;> exact L.le_opNorm _
    _ = (‖L‖ ^ 2 * ‖h‖) * ‖x‖ * ‖y‖ := by ring

/-- Precomposition in the base point costs a factor of the linear norm
to the Hölder exponent. Pullback of both argument slots contributes its square. -/
theorem holderOnWith_bilinearJetPrecomp (L : X →L[ℝ] X)
    {s t : Set X} (hL : MapsTo L s t)
    {h : X → X →L[ℝ] X →L[ℝ] ℝ} {C α : ℝ≥0}
    (hh : HolderOnWith C α h t) :
    HolderOnWith (‖L‖₊ ^ 2 * C * ‖L‖₊ ^ (α : ℝ)) α
      (fun x => bilinearJetPrecomp L (h (L x))) s := by
  let P := bilinearJetPrecomp L
  have hLip (a b : X →L[ℝ] X →L[ℝ] ℝ) :
      dist (P a) (P b) ≤ ‖L‖ ^ 2 * dist a b := by
    have h := norm_bilinearJetPrecomp_apply_le L (a - b)
    have he : P (a - b) = P a - P b := map_sub P a b
    rw [he] at h
    rw [@dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup,
      @dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup]
    exact h
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have hα : 0 ≤ (α : ℝ) := α.coe_nonneg
  have hm : dist (L x) (L y) ≤ ‖L‖ * dist x y := L.lipschitzWith.dist_le_mul x y
  calc
    dist (P (h (L x))) (P (h (L y))) ≤
        ‖L‖ ^ 2 * dist (h (L x)) (h (L y)) := hLip _ _
    _ ≤ ‖L‖ ^ 2 * (C * dist (L x) (L y) ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left (hh.dist_le (hL hx) (hL hy)) (sq_nonneg _)
    _ ≤ ‖L‖ ^ 2 * (C * (‖L‖ * dist x y) ^ (α : ℝ)) := by
      gcongr
    _ = (↑(‖L‖₊ ^ 2 * C * ‖L‖₊ ^ (α : ℝ)) : ℝ) * dist x y ^ (α : ℝ) := by
      rw [Real.mul_rpow (norm_nonneg _) dist_nonneg]
      push_cast
      ring

end PLaplaceGenus

#print axioms PLaplaceGenus.holderOnWith_bilinearJetPrecomp
