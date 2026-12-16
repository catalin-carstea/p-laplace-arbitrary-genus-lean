import ChartStrongWeakDivergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

-- Unified-env adaptation: the rec-layer ChartStrongWeakDivergence keeps this lemma private
-- (the paper tree's copy is public); local copy, statement and proof unchanged.
section DivergenceBridge
open Filter Function MeasureTheory Set
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

private theorem coordinateDivergence_smul_at {φ : E → ℝ} {J : E → E} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hJ : DifferentiableAt ℝ J x) :
    coordinateDivergence (fun y => φ y • J y) x =
      fderiv ℝ φ x (J x) + φ x * coordinateDivergence J x := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum, Finset.mul_sum]
  have h (i : Fin 2) :
      fderiv ℝ (fun y => (φ y • J y) i) x (e i) =
        J x i * fderiv ℝ φ x (e i) + φ x * fderiv ℝ (fun y => J y i) x (e i) := by
    let ev : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ _).toContinuousLinearMap
    have hj : DifferentiableAt ℝ (fun y => J y i) x := ev.differentiableAt.comp x hJ
    change fderiv ℝ (fun y => φ y * J y i) x (e i) = _
    have hmul := (hφ.hasFDerivAt.mul hj.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => φ y * J y i) x = _ at hmul
    rw [hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib]
  congr 1
  have hre := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (J x)
  simp only [EuclideanSpace.basisFun_repr] at hre
  conv_rhs => rw [← hre, map_sum]
  simp only [map_smul, smul_eq_mul]

end DivergenceBridge

/-- Remove the exponential and the power of the wavelength from the
true divergence of the flux in adapted coordinates. -/
theorem coordinateDivergence_scaled_expFlux (p h : ℝ) (hh : 0 < h)
    {W : E → E} {x : E} (hW : DifferentiableAt ℝ W x) :
    coordinateDivergence
        (fun y => (h ^ (1-p) * Real.exp ((p-1) * y 0 / h)) • W y) x =
      h ^ (-p) * Real.exp ((p-1) * x 0 / h) *
        ((p-1) * W x 0 + h * coordinateDivergence W x) := by
  let e₁ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let A (y : E) := Real.exp (((p-1)/h) * e₁ y)
  let S (y : E) := h ^ (1-p) * A y
  have hS : HasFDerivAt S ((h ^ (1-p) * (A x * ((p-1)/h))) • e₁) x := by
    have h := (((e₁.hasFDerivAt (x := x)).const_mul ((p-1)/h)).exp).const_mul (h ^ (1-p))
    simpa only [A, S, smul_smul, mul_assoc] using h
  have hpow : h ^ (1-p) = h * h ^ (-p) := by
    rw [show 1-p = 1+(-p) by ring, Real.rpow_add hh, Real.rpow_one]
  have hExp (y : E) : A y = Real.exp ((p-1) * y 0 / h) := by
    change Real.exp (((p-1)/h) * y 0) = _
    rw [div_mul_eq_mul_div]
  have he (y : E) : S y = h ^ (1-p) * Real.exp ((p-1) * y 0 / h) :=
    congrArg (fun t => h ^ (1-p) * t) (hExp y)
  rw [show (fun y => (h ^ (1-p) * Real.exp ((p-1) * y 0 / h)) • W y) =
      (fun y => S y • W y) from funext fun y => by rw [he]]
  rw [coordinateDivergence_smul_at hS.differentiableAt hW, hS.fderiv]
  change (h ^ (1-p) * (A x * ((p-1)/h))) * W x 0 +
    (h ^ (1-p) * A x) * coordinateDivergence W x = _
  rw [hExp x, hpow]
  field_simp [hh.ne']

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.coordinateDivergence_scaled_expFlux
