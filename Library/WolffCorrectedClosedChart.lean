import WolffPhysicalH4JetReadout
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

noncomputable section
set_option maxHeartbeats 1000000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace Gradient BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {Ω V : Opens E} {h : ℝ} {r : ChartH Ω 4}

/-- The corrected function, using the adapted first coordinate as its
exponential phase. Its ambient extension is used only for the ordinary
derivative inside the patch. -/
def correctedChartFunction (J : PhysicalClosedH4Jet V h r) (u₀ : E → ℝ) (x : E) : ℝ :=
  u₀ x + Real.exp (x 0 / h) * closedJetExtend J.value x

def correctedClosedChartValue (J : PhysicalClosedH4Jet V h r) (u₀ : E → ℝ)
    (x : closure (V : Set E)) : ℝ :=
  u₀ x + Real.exp ((x : E) 0 / h) * J.value x

/-- The continuous gradient read on the closed adapted physical patch. -/
def correctedClosedChartGradient (J : PhysicalClosedH4Jet V h r) (u₀ : E → ℝ)
    (x : closure (V : Set E)) : E :=
  gradient u₀ x + (Real.exp ((x : E) 0 / h) / h) • J.scaledDisplacement x

theorem correctedChartFunction_eq_value_on_closure (J : PhysicalClosedH4Jet V h r)
    (u₀ : E → ℝ) (x : closure (V : Set E)) :
    correctedChartFunction J u₀ x = correctedClosedChartValue J u₀ x := by
  simp only [correctedChartFunction, correctedClosedChartValue, closedJetExtend_apply_of_mem]

theorem continuous_correctedClosedChartValue (J : PhysicalClosedH4Jet V h r)
    {u₀ : E → ℝ} (hu₀ : ContinuousOn u₀ (closure (V : Set E))) :
    Continuous (correctedClosedChartValue J u₀) := by
  have hCoord : Continuous (fun x : closure (V : Set E) => (x : E) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  exact (continuousOn_iff_continuous_domRestrict.mp hu₀).add
    ((Real.continuous_exp.comp (hCoord.div_const h)).mul J.continuous_value)

theorem continuous_correctedClosedChartGradient (J : PhysicalClosedH4Jet V h r)
    {u₀ : E → ℝ} (hu₀ : ContinuousOn (gradient u₀) (closure (V : Set E))) :
    Continuous (correctedClosedChartGradient J u₀) := by
  have hCoord : Continuous (fun x : closure (V : Set E) => (x : E) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
  exact (continuousOn_iff_continuous_domRestrict.mp hu₀).add
    (((Real.continuous_exp.comp (hCoord.div_const h)).div_const h).smul J.continuous_scaledDisplacement)

theorem continuous_correctedClosedChartGradient_of_contDiffOn
    (J : PhysicalClosedH4Jet V h r) {u₀ : E → ℝ} {U : Opens E}
    (hU : closure (V : Set E) ⊆ U) (hu₀ : ContDiffOn ℝ 1 u₀ U) :
    Continuous (correctedClosedChartGradient J u₀) := by
  apply continuous_correctedClosedChartGradient J
  have hGrad : ContinuousOn (gradient u₀) U :=
    (toDual ℝ E).symm.continuous.comp_continuousOn
      (hu₀.continuousOn_fderiv_of_isOpen U.isOpen le_rfl)
  exact hGrad.mono hU

private theorem innerSL_axis_zero_eq_proj :
    innerSL ℝ (chartAxis 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
  ext y
  change ⟪(EuclideanSpace.basisFun (Fin 2) ℝ) (0 : Fin 2), y⟫_ℝ = y 0
  rw [← OrthonormalBasis.repr_apply_apply]
  rfl

/-- The closed gradient reading restricts to the ordinary derivative
of the corrected function at every point of the open patch. -/
theorem correctedChartFunction_hasGradientAt
    (J : PhysicalClosedH4Jet V h r) (hV : V ≤ Ω) (hh : 0 < h)
    {u₀ : E → ℝ} (x : E) (hx : x ∈ V) (hu₀ : DifferentiableAt ℝ u₀ x) :
    HasGradientAt (correctedChartFunction J u₀)
      (correctedClosedChartGradient J u₀ ⟨x, subset_closure hx⟩) x := by
  let X := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hX : HasFDerivAt (fun y : E => y 0 / h) (h⁻¹ • X) x := by
    have heq : (fun y : E => y 0 / h) = (fun y => h⁻¹ * X y) := by
      funext y
      change _ = h⁻¹ * y 0
      rw [div_eq_inv_mul]
    rw [heq]
    exact X.hasFDerivAt.const_mul h⁻¹
  have hJ := J.hasFDerivAt_value hV hh.ne' x hx
  have huD := hu₀.hasFDerivAt
  have hd := huD.add (hX.exp.mul hJ)
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : (toDual ℝ E) (gradient u₀ x) = fderiv ℝ u₀ x := toDual_gradient
  have hdual (v : E) : (toDual ℝ E) v = innerSL ℝ v := rfl
  change HasFDerivAt (u₀ + (fun y : E => Real.exp (y 0 / h)) * closedJetExtend J.value) _ x
  convert hd using 1
  change _ = fderiv ℝ u₀ x + _
  unfold correctedClosedChartGradient PhysicalClosedH4Jet.scaledDisplacement
  simp only [map_add, map_smul, map_sum, h0, closedJetExtend_apply_of_mem _ (⟨x, subset_closure hx⟩ : closure (V : Set E))]
  rw [hdual (chartAxis 0), innerSL_axis_zero_eq_proj]
  simp only [hdual, Fin.sum_univ_two, smul_add, smul_smul, div_eq_mul_inv]
  module

theorem correctedChartFunction_gradient_eq
    (J : PhysicalClosedH4Jet V h r) (hV : V ≤ Ω) (hh : 0 < h)
    {u₀ : E → ℝ} (x : E) (hx : x ∈ V) (hu₀ : DifferentiableAt ℝ u₀ x) :
    gradient (correctedChartFunction J u₀) x =
      correctedClosedChartGradient J u₀ ⟨x, subset_closure hx⟩ :=
  (correctedChartFunction_hasGradientAt J hV hh x hx hu₀).gradient

#print axioms correctedChartFunction_hasGradientAt
#print axioms continuous_correctedClosedChartGradient
end PLaplaceGenus.Wolff
