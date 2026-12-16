import ChartWeakWirtingerTransport
import WeightedChartGradientBeltrami
import RadialGradientSmoothness
import Mathlib.Analysis.InnerProductSpace.Calculus

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

theorem chartComplexIso_symm_one_apply : chartComplexIso.symm (1 : ℂ) = e 0 := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_apply,
    EuclideanSpace.basisFun_apply]

theorem chartComplexIso_symm_I_apply : chartComplexIso.symm Complex.I = e 1 := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_apply,
    EuclideanSpace.basisFun_apply]

theorem wirtingerPartsCLM_of_basis_values (D : ℂ →L[ℝ] ℂ) :
    wirtingerPartsCLM ((D 1 - Complex.I * D Complex.I) / 2)
      ((D 1 + Complex.I * D Complex.I) / 2) = D := by
  apply DFunLike.coe_injective
  apply congrArg (fun L : ℂ →ₗ[ℝ] ℂ => (L : ℂ → ℂ))
  apply Complex.basisOneI.ext
  intro i
  fin_cases i
  · simp only [Complex.coe_basisOneI]
    change wirtingerPartsCLM _ _ (1 : ℂ) = D 1
    simp only [wirtingerPartsCLM_apply, map_one, one_smul]
    ring
  · simp only [Complex.coe_basisOneI]
    change wirtingerPartsCLM _ _ Complex.I = D Complex.I
    simp only [wirtingerPartsCLM_apply, Complex.conj_I, smul_eq_mul]
    rw [show Complex.I * ((D 1 - Complex.I * D Complex.I) / 2) +
      -Complex.I * ((D 1 + Complex.I * D Complex.I) / 2) =
        -Complex.I ^ 2 * D Complex.I by ring]
    rw [Complex.I_sq, neg_neg, one_mul]

/-- The manuscript conjugates the *value* of the planar gradient.
The independent complex coordinate remains positively oriented. -/
def conjugateChartIso : E ≃ₗᵢ[ℝ] ℂ := chartComplexIso.trans Complex.conjLIE

def conjugateChartDerivative (D : E →L[ℝ] E) : ℂ →L[ℝ] ℂ :=
  conjugateChartIso.toContinuousLinearMap.comp (D.comp chartComplexIso.symm.toContinuousLinearMap)

def chartDerivativeZ (D : E →L[ℝ] E) : ℂ :=
  (conjugateChartIso (D (e 0)) - Complex.I * conjugateChartIso (D (e 1))) / 2

def chartDerivativeBarZ (D : E →L[ℝ] E) : ℂ :=
  (conjugateChartIso (D (e 0)) + Complex.I * conjugateChartIso (D (e 1))) / 2

theorem conjugateChartDerivative_eq (D : E →L[ℝ] E) :
    conjugateChartDerivative D = wirtingerPartsCLM (chartDerivativeZ D) (chartDerivativeBarZ D) := by
  have h0 : conjugateChartDerivative D 1 = conjugateChartIso (D (e 0)) := by
    change conjugateChartIso (D (chartComplexIso.symm 1)) = _
    rw [chartComplexIso_symm_one_apply]
  have h1 : conjugateChartDerivative D Complex.I = conjugateChartIso (D (e 1)) := by
    change conjugateChartIso (D (chartComplexIso.symm Complex.I)) = _
    rw [chartComplexIso_symm_I_apply]
  rw [← wirtingerPartsCLM_of_basis_values (conjugateChartDerivative D), h0, h1]
  rfl

theorem conjugateChartIso_apply (v : E) :
    conjugateChartIso v = Complex.mk (WithLp.ofLp v 0) (-(WithLp.ofLp v 1)) := by
  have hv (i : Fin 2) : WithLp.ofLp (chartComplexIso.symm (chartComplexIso v)) i =
      WithLp.ofLp v i := congrArg (fun w : E => WithLp.ofLp w i) (chartComplexIso.symm_apply_apply v)
  have h0 : (chartComplexIso v).re = WithLp.ofLp v 0 := by
    simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_apply] at hv ⊢
  have h1 : (chartComplexIso v).im = WithLp.ofLp v 1 := by
    simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_apply] at hv ⊢
  apply Complex.ext
  · exact h0
  · exact congrArg Neg.neg h1

theorem chartComplexGradient_eq_conjugateChartIso_gradient (u : E → ℝ) (x : E) :
    chartComplexGradient u x = conjugateChartIso (∇ u x) := by
  rw [conjugateChartIso_apply, chartComplexGradient]
  have h (i : Fin 2) : chartDifferential u x i = WithLp.ofLp (∇ u x) i := by
    change fderiv ℝ u x (e i) = _
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      real_inner_comm, EuclideanSpace.basisFun_inner]
  rw [h, h]

theorem conjugateChartIso_radialGradientPower (s : ℝ) (v : E) :
    conjugateChartIso (radialGradientPower s v) = radialGradientPower s (conjugateChartIso v) := by
  rw [radialGradientPower, radialGradientPower, map_smul, conjugateChartIso.norm_map]

theorem hasWeakFDerivOn_conjugateChartIso {Ω : Opens E} {u : E → E} {D : E → E →L[ℝ] E}
    (h : HasWeakFDerivOn volume Ω u D) :
    HasWeakFDerivOn (volume : Measure ℂ) (chartComplexOpens Ω)
      (conjugateChartIso ∘ u ∘ chartComplexIso.symm)
      (fun z => wirtingerPartsCLM (chartDerivativeZ (D (chartComplexIso.symm z)))
        (chartDerivativeBarZ (D (chartComplexIso.symm z)))) := by
  have h₀ := h.clm_comp conjugateChartIso.toContinuousLinearMap
  have h₁ := h₀.comp_continuousLinearEquiv (U := chartComplexOpens Ω)
    chartComplexIso.symm.toContinuousLinearEquiv chartComplexIso.symm.measurePreserving
    (fun _ hz => hz)
  apply h₁.congr_ae_deriv
  exact Eventually.of_forall fun z => conjugateChartDerivative_eq (D (chartComplexIso.symm z))

end PLaplaceGenus

#print axioms PLaplaceGenus.chartComplexGradient_eq_conjugateChartIso_gradient
#print axioms PLaplaceGenus.hasWeakFDerivOn_conjugateChartIso
