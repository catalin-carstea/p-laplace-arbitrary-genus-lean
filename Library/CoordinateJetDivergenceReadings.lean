import CoordinatePiola
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section

set_option maxHeartbeats 1600000

open Filter Function Matrix
open scoped Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] G
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The coefficient of the first jet in divergence form. -/
def coordinateJetDrift (a : E → Matrix (Fin 2) (Fin 2) ℝ) (x : E) : E :=
  ∑ j, (∑ i, fderiv ℝ (fun y => a y i j) x (e i)) • e j

/-- Exact principal and drift readings of an elliptic divergence. -/
theorem coordinateDivergence_of_matrix_gradient_reading
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {D : E → G} {J : H} {V : E → E} {x : E}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a y i j) x)
    (hD : HasFDerivAt D J x)
    (hV : ∀ᶠ y in 𝓝 x, ∀ i, V y i = ∑ j, a y i j * D y (e j)) :
    coordinateDivergence V x =
      (∑ i, ∑ j, a x i j * J (e i) (e j)) + D x (coordinateJetDrift a x) := by
  rw [coordinateDivergence_eq_sum]
  have hcomp (j : Fin 2) : HasFDerivAt (fun y => D y (e j))
      ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp J) x :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x hD
  have hread (i : Fin 2) : fderiv ℝ (fun y => V y i) x (e i) =
      ∑ j, (a x i j * J (e i) (e j) + (fderiv ℝ (fun y => a y i j) x (e i)) * D x (e j)) := by
    have hd := HasFDerivAt.fun_sum (u := Finset.univ)
      fun j _ => (ha i j).hasFDerivAt.mul (hcomp j)
    have hv := hd.congr_of_eventuallyEq (hV.mono fun y hy => hy i)
    rw [hv.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_eq_mul]
    ring
  simp only [hread, Finset.sum_add_distrib, add_right_inj, coordinateJetDrift, map_sum, map_smul,
    smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_comm

end PLaplaceGenus

#print axioms PLaplaceGenus.coordinateDivergence_of_matrix_gradient_reading
