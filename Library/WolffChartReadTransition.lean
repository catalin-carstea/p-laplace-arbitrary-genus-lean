import WolffH2ChartPullback

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two L² readings of the same representative agree under a
nonsingular coordinate change on their actual open windows. -/
theorem chartRead_ae_eq_comp_of_coordinateChange
    {M : Type*} (f : M → ℝ) (rU rV : E → M) (u v : E → ℝ)
    {U V : Opens E} (Φ : E → E) (hΦ : ContDiff ℝ ∞ Φ)
    (hInj : InjOn Φ U) (hMaps : MapsTo Φ U V)
    {c : ℝ} (hc : 0 < c) (hDet : ∀ x ∈ (U : Set E), c ≤ |(fderiv ℝ Φ x).det|)
    (hr : EqOn rU (rV ∘ Φ) U)
    (hu : u =ᵐ[(volume : Measure E).restrict U] f ∘ rU)
    (hv : v =ᵐ[(volume : Measure E).restrict V] f ∘ rV) :
    u =ᵐ[(volume : Measure E).restrict U] v ∘ Φ := by
  have hΦd : DifferentiableOn ℝ Φ (U : Set E) :=
    (hΦ.differentiable (by simp)).differentiableOn
  have hMap := map_restrict_le_smul_restrict_of_differentiableOn (volume : Measure E)
    U.isOpen hΦd hInj hMaps hc hDet
  have hV : v ∘ Φ =ᵐ[(volume : Measure E).restrict U] (f ∘ rV) ∘ Φ :=
    ae_comp_of_map_absolutelyContinuous hΦ.continuous.aemeasurable
      (Measure.absolutelyContinuous_of_le_smul hMap) hv
  have hR : f ∘ rU =ᵐ[(volume : Measure E).restrict U] (f ∘ rV) ∘ Φ := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    exact congrArg f (hr hx)
  exact hu.trans (hR.trans hV.symm)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.chartRead_ae_eq_comp_of_coordinateChange
