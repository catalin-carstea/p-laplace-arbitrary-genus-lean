import WeakFactoredPChartInteriorC3
import WeightedChartFluxFactor
import WeightedChartFluxFactorBounds

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped NNReal ENNReal ContDiff Gradient Distributions InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 8000000 in
theorem contDiffOn_three_of_weak_weighted_pChartFlux_offCritical
    {W : Opens E} {p : ℝ} (hp : 1 < p)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    {u : E → ℝ} (hu : ContDiffOn ℝ 1 u W)
    (hweak : ∀ φ : 𝓓(W, ℝ), ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (∇ u x)))) = 0)
    {D : E → M} {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1) (hd : 0 ≤ d)
    (hD : HasWeakFDerivOn Vol W (radialGradientPower ((p - 2) / 2) ∘ ∇ u) D)
    (hN : MemLp (radialGradientPower ((p - 2) / 2) ∘ ∇ u) 2 ((Vol).restrict (W : Set E)))
    (hDLp : MemLp D 2 ((Vol).restrict (W : Set E)))
    (hI : ∀ᵐ x ∂(Vol).restrict (W : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (radialGradientPower ((p - 2) / 2) (∇ u x))‖)
    {z : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall z r ⊆ W)
    (hNonzero : ∀ x ∈ closedBall z (r / 4), ∇ u x ≠ 0) :
    ContDiffOn ℝ 3 u (ball z (r / 128)) := by
  let L := pChartFluxFactor ∘ A
  have hL : ContDiffOn ℝ 3 L W := by
    refine contDiffOn_pChartFluxFactor.comp hA fun x hx => ?_
    exact ⟨(hpos x hx).diag_pos, (hpos x hx).det_pos⟩
  have hK : closedBall z (r / 4) ⊆ W := (closedBall_subset_closedBall (by linarith)).trans hBall
  obtain ⟨m, _, hm, _, hLower⟩ := exists_pChartFluxFactor_positive_bounds
    (isCompact_closedBall z (r / 4)) ⟨z, mem_closedBall_self (by linarith)⟩
    (hA.continuousOn.mono hK) (fun x hx => hpos x (hK hx))
  refine contDiffOn_three_of_weak_factored_pChartFlux_offCritical hp hL hu ?_
    hk hk₁ hd hD hN hDLp hI hr hBall hNonzero hm (fun x hx => (hLower x hx).2)
  intro φ
  refine (integral_congr_ae ?_).trans (hweak φ)
  filter_upwards [ae_restrict_mem (μ := Vol) W.isOpen.measurableSet] with x hx
  rw [show L x = pChartFluxFactor (A x) by rfl,
    factoredGradientFlux_pChartFluxFactor p (hpos x hx)]

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_three_of_weak_weighted_pChartFlux_offCritical
