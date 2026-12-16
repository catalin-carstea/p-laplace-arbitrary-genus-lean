import RegularizedFactoredFluxWeakChainTwoBasis
import WeakChartDivergenceCurl
import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Wkp.Laplacian

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace ContinuousLinearMap
open scoped ENNReal ContDiff Distributions InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2100000 in
/-- The positive regularization with viscosity satisfies its
nondivergence equation almost everywhere once its exact H² jet is known. -/
theorem ae_regularizedFactoredFlux_strong_equation_twoBasis
    (e : OrthonormalBasis (Fin 2) ℝ E)
    {U : Opens E} (u : Wkp Vol U 2 2)
    {A : E → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    {s ε δ : ℝ} (hε : 0 < ε) (hs : s ≤ 0)
    (hweak : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
        (regularizedFactoredFlux s ε δ (A x) (W1p.gradient (Wkp.firstOrder 1 u) x)) = 0) :
    let a := fun x => W1p.gradient (Wkp.firstOrder 1 u) x
    let H := fun x => Wkp.iteratedGradient 1 u x
    let R := regularizedRadialFlux (E := E) s ε
    let B := fun x => (A x).adjoint
    let S := fun x => fderiv ℝ R (A x (a x))
    let P := fun x => (B x ∘L S x ∘L A x) + δ • ContinuousLinearMap.id ℝ E
    let Q := fun x => B x ∘L S x ∘L (ContinuousLinearMap.apply ℝ E (a x)).comp (fderiv ℝ A x) +
        (ContinuousLinearMap.apply ℝ E (R (A x (a x)))).comp (fderiv ℝ B x)
    ∀ᵐ x ∂(Vol).restrict (U : Set E),
      traceCLM ℝ E (P x ∘L H x) + traceCLM ℝ E (Q x) = 0 := by
  intro a H R B S P Q
  have hH : HasWeakFDerivOn Vol U a H := by
    have h := Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    simpa only [a, H, Wkp.gradient_firstOrder_one] using h
  have hJ := twoBasis_hasWeakFDerivOn_regularizedFactoredFlux e hH hA hε hs (δ := δ)
  have hZ := ae_weakDivergence_eq_zero_of_flux_tests e hJ hweak
  filter_upwards [hZ] with x hx
  change (∑ i, ⟪e i, (P x ∘L H x + Q x) (e i)⟫_ℝ) = 0 at hx
  have ht := LinearMap.trace_eq_sum_inner (P x ∘L H x + Q x).toLinearMap e
  have hz : traceCLM ℝ E (P x ∘L H x + Q x) = 0 := ht.trans hx
  rw [map_add] at hz
  exact hz

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_regularizedFactoredFlux_strong_equation_twoBasis
