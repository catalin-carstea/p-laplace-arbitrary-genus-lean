import SurfaceBoundaryNormalRepresentativeLocalization
import NaturalGradientPower

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev F := NormalPlane
local notation "Vol" => (volume : Measure E)
local notation "NVol" => (volume : Measure F)

/-- Read the actual chart Sobolev gradient in normal coordinates on a
window where the transported value has a C¹ representative. -/
theorem ae_boundaryNormal_gradient_of_chart_value
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω V : Opens E} {O : Opens F}
    (hΩV : Ω ≤ V) (hO : (O : Set F) = chartToNormalPlane.symm ⁻¹' (Ω : Set E))
    (u : W1p Vol V p) {v : E → ℝ} {w : F → ℝ}
    (hu : (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (V : Set E)] v)
    (hw : ContDiffOn ℝ 1 w O) (hEq : EqOn (v ∘ chartToNormalPlane.symm) w O) :
    (fun x => chartToNormalPlane (W1p.gradient u (chartToNormalPlane.symm x))) =ᵐ[
      (NVol).restrict (O : Set F)] ∇ w := by
  let j := chartToNormalPlane.symm
  let ρ := j.toAffineIsometryEquiv
  have hOp : (O : Set F) = ρ ⁻¹' (Ω : Set E) := hO
  let u₀ := W1p.restrictL hΩV u
  let u₁ := W1p.compAffineIsometryEquivL ρ hOp u₀
  have hmp := j.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  rw [← hO] at hmp
  have hAE : (W1p.value u₁ : F → ℝ) =ᵐ[(NVol).restrict (O : Set F)] w := by
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae ρ hOp u₀,
      hmp.quasiMeasurePreserving.ae_eq_comp (W1p.value_restrictL_ae hΩV u),
      hmp.quasiMeasurePreserving.ae_eq_comp
        (hu.filter_mono (ae_mono (Measure.restrict_mono_set Vol hΩV))),
      ae_restrict_mem (μ := NVol) O.isOpen.measurableSet] with x hx h₀ h₁ h₂
    rw [show W1p.value u₁ x = W1p.value u₀ (j x) from hx,
      show W1p.value u₀ (j x) = W1p.value u (j x) from h₀,
      show W1p.value u (j x) = v (j x) from h₁]
    exact hEq h₂
  have hGrad := W1p.gradient_ae_eq_of_contDiffOn u₁ hw hAE
  filter_upwards [hGrad, W1p.gradient_compAffineIsometryEquivL_ae ρ hOp u₀,
    hmp.quasiMeasurePreserving.ae_eq_comp (W1p.gradient_restrictL_ae hΩV u)] with x h₀ h₁ h₂
  change W1p.gradient u₁ x = chartToNormalPlane (W1p.gradient u₀ (j x)) at h₁
  change W1p.gradient u₀ (j x) = W1p.gradient u (j x) at h₂
  rw [h₂] at h₁
  exact h₁.symm.trans h₀

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_boundaryNormal_gradient_of_chart_value
