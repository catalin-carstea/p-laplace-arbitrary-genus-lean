import RegularizedFluxIsometry
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Distributions

noncomputable section

namespace PLaplaceGenus

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {U : Opens E} {V : Opens F}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3800000 in
/-- Isometric changes between the flat chart and normal plane preserve
the tested regularized weighted equation. -/
theorem regularizedFactoredWeak_compLinearIsometryEquiv
    (i : E ≃ₗᵢ[ℝ] F) (hUV : (U : Set E) = i ⁻¹' (V : Set F))
    (u : W1p (volume : Measure F) V 2) (s ε δ : ℝ)
    (A : F → F →L[ℝ] F)
    (hweak : ∀ φ : 𝓓(V, ℝ), ∫ x in (V : Set F), fderiv ℝ (φ : F → ℝ) x
      (regularizedFactoredFlux s ε δ (A x) (W1p.gradient u x)) = 0) :
    let v := W1p.compAffineIsometryEquivL i.toAffineIsometryEquiv hUV u
    let B := fun x => i.symm.toContinuousLinearMap ∘L A (i x) ∘L i.toContinuousLinearMap
    ∀ ψ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (ψ : E → ℝ) x
      (regularizedFactoredFlux s ε δ (B x) (W1p.gradient v x)) = 0 := by
  intro v B ψ
  let ν := (volume : Measure E).restrict (U : Set E)
  let μ := (volume : Measure F).restrict (V : Set F)
  have hMP : MeasurePreserving i ν μ := by
    change MeasurePreserving i ((volume : Measure E).restrict (U : Set E)) μ
    rw [hUV]
    exact i.measurePreserving.restrict_preimage V.isOpen.measurableSet
  have hmaps : MapsTo i.toContinuousLinearEquiv U V := fun x hx => show x ∈ i ⁻¹' (V : Set F) from hUV ▸ hx
  let φ := i.toContinuousLinearEquiv.transportTestFunction ℝ hmaps ψ
  let J := fun x => regularizedFactoredFlux s ε δ (A x) (W1p.gradient u x)
  have hgrad := W1p.gradient_compAffineIsometryEquivL_ae (p := 2) i.toAffineIsometryEquiv hUV u
  have hÆ : (fun x => fderiv ℝ (ψ : E → ℝ) x
      (regularizedFactoredFlux s ε δ (B x) (W1p.gradient v x))) =ᵐ[ν]
      (fun y => fderiv ℝ (φ : F → ℝ) y (J y)) ∘ i := by
    filter_upwards [hgrad] with x hx
    have hv : W1p.gradient v x = i.symm (W1p.gradient u (i x)) := hx
    rw [hv, regularizedFactoredFlux_isometry i]
    change (fderiv ℝ (ψ : E → ℝ) x) (i.symm (J (i x))) = (fderiv ℝ (φ : F → ℝ) (i x)) (J (i x))
    rw [ContinuousLinearEquiv.fderiv_transportTestFunction]
    change _ = (fderiv ℝ (ψ : E → ℝ) (i.symm (i x))) (i.symm (J (i x)))
    rw [i.symm_apply_apply]
  exact (integral_congr_ae hÆ).trans
    ((hMP.integral_comp i.toHomeomorph.measurableEmbedding
      (fun y => (fderiv ℝ (φ : F → ℝ) y) (J y))).trans (hweak φ))

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedFactoredWeak_compLinearIsometryEquiv
