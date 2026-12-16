module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.LocallyIntegrable

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti LineDeriv
open scoped InnerProductSpace Distributions ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

set_option maxHeartbeats 4000000 in
/-- Read the divergence of a genuinely weakly differentiable vector
field from its tested law. The output is an a.e. trace identity. -/
theorem ae_weakDivergence_eq_forcing_of_flux_tests
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) {J : E → E} {DJ : E → E →L[ℝ] E}
    (hJ : HasWeakFDerivOn μ Ω J DJ) {D₀ : E → ℝ} (hD₀ : LocallyIntegrableOn D₀ Ω μ)
    (hweak : ∀ φ : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x) ∂μ) =
        -(∫ x, φ x • D₀ x ∂μ)) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), (∑ i, ⟪e i, DJ x (e i)⟫_ℝ) = D₀ x := by
  classical
  let D := fun x => ∑ i, ⟪e i, DJ x (e i)⟫_ℝ
  have hD : LocallyIntegrableOn D Ω μ :=
    locallyIntegrableOn_finsetSum _ fun i _ =>
      ((hJ.hasWeakLineDerivOn (e i)).clm_comp (innerSL ℝ (e i))).locallyIntegrableOn_deriv
  have hIntegral (φ : 𝓓(Ω, ℝ)) : (∫ x, (φ : E → ℝ) x • (D x - D₀ x) ∂μ) = 0 := by
    have hvanish (x : E) (hx : x ∉ (Ω : Set E)) : fderiv ℝ (φ : E → ℝ) x (J x) = 0 := by
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), zero_apply]
    have hw := hweak φ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvanish] at hw
    have hIBP := hJ.integral_inner_gradient_eq_neg_integral_smul_trace φ
    have hInner (x : E) : ⟪∇ (φ : E → ℝ) x, J x⟫_ℝ = fderiv ℝ (φ : E → ℝ) x (J x) := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    simp_rw [hInner, LinearMap.trace_eq_sum_inner _ e] at hIBP
    have heq : (∫ x, φ x • D x ∂μ) = ∫ x, φ x • D₀ x ∂μ := neg_injective (hIBP.symm.trans hw)
    simp only [smul_sub]
    rw [integral_sub (φ.integrable_smul hD) (φ.integrable_smul hD₀), heq, sub_self]
  have hAE := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hD.sub hD₀)
    (fun φ hφ hφc hφs => hIntegral ⟨φ, hφ, hφc, hφs⟩)
  apply (ae_restrict_iff' Ω.isOpen.measurableSet).2
  filter_upwards [hAE] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)

theorem ae_weakDivergence_eq_zero_of_flux_tests
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) {J : E → E} {DJ : E → E →L[ℝ] E}
    (hJ : HasWeakFDerivOn μ Ω J DJ)
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x (J x) ∂μ = 0) :
    ∀ᵐ x ∂μ.restrict (Ω : Set E), (∑ i, ⟪e i, DJ x (e i)⟫_ℝ) = 0 :=
  ae_weakDivergence_eq_forcing_of_flux_tests e hJ (locallyIntegrableOn_const 0)
    (fun φ => by simpa only [smul_zero, integral_zero, neg_zero] using hweak φ)

abbrev WeakChartPlane := EuclideanSpace ℝ (Fin 2)

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Counterclockwise quarter-turn in the ordered chart basis. -/
def weakChartQuarterTurn : WeakChartPlane →L[ℝ] WeakChartPlane :=
  (innerSL ℝ (e 0)).smulRight (e 1) - (innerSL ℝ (e 1)).smulRight (e 0)

theorem weakChartQuarterTurn_apply (v : WeakChartPlane) :
    weakChartQuarterTurn v = ⟪e 0, v⟫_ℝ • e 1 - ⟪e 1, v⟫_ℝ • e 0 := by
  simp only [weakChartQuarterTurn, sub_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- Mixed distributions of a Sobolev potential commute. The rotated
weak gradient therefore has zero divergence in the tested sense,
without assuming a weak Hessian. -/
theorem integral_weakChartQuarterTurn_gradient_test_eq_zero
    {μ : Measure WeakChartPlane} [μ.IsAddHaarMeasure] {Ω : Opens WeakChartPlane}
    {u : WeakChartPlane → ℝ} {a : WeakChartPlane → WeakChartPlane}
    (hu : HasWeakFDerivOn μ Ω u (fun x => innerSL ℝ (a x)))
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set WeakChartPlane), fderiv ℝ (φ : WeakChartPlane → ℝ) x
      (weakChartQuarterTurn (a x)) ∂μ = 0 := by
  have h0 : HasWeakLineDerivOn μ Ω u (fun x => ⟪a x, e 0⟫_ℝ) (e 0) := hu.hasWeakLineDerivOn (e 0)
  have h1 : HasWeakLineDerivOn μ Ω u (fun x => ⟪a x, e 1⟫_ℝ) (e 1) := hu.hasWeakLineDerivOn (e 1)
  let ψ₀ : 𝓓(Ω, ℝ) := ∂_{e 0} φ
  let ψ₁ : 𝓓(Ω, ℝ) := ∂_{e 1} φ
  have hTx (x : WeakChartPlane) :
      fderiv ℝ (φ : WeakChartPlane → ℝ) x (weakChartQuarterTurn (a x)) =
        ψ₁ x • ⟪a x, e 0⟫_ℝ - ψ₀ x • ⟪a x, e 1⟫_ℝ := by
    have hd := φ.contDiff.differentiable (by simp) x
    simp only [weakChartQuarterTurn_apply, map_sub, map_smul, ψ₀, ψ₁,
      TestFunction.lineDerivOp_apply, hd.lineDeriv_eq_fderiv, smul_eq_mul, real_inner_comm]
    ring
  have hInt₁ := ψ₁.integrable_smul h0.locallyIntegrableOn_deriv
  have hInt₀ := ψ₀.integrable_smul h1.locallyIntegrableOn_deriv
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp_rw [hTx]
    rw [integral_sub hInt₁ hInt₀, sub_eq_zero]
    have hL := h0.integral_lineDeriv_smul_eq_neg_integral_smul ψ₁
    have hR := h1.integral_lineDeriv_smul_eq_neg_integral_smul ψ₀
    apply neg_injective
    rw [← hL, ← hR]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact congrArg (fun t : ℝ => t • u x)
      (TestFunction.lineDeriv_lineDerivOp_comm φ (e 1) (e 0) x)
  · exact fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), zero_apply]

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_weakDivergence_eq_forcing_of_flux_tests
#print axioms PLaplaceGenus.ae_weakDivergence_eq_zero_of_flux_tests
#print axioms PLaplaceGenus.integral_weakChartQuarterTurn_gradient_test_eq_zero
