import ActualBoundaryNaturalGradientW12
import WeightedPChartInteriorRepresentative
import WeakNaturalGradientBeltrami

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Matrix
open scoped ContDiff ENNReal Gradient Distributions Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

/-- The actual natural gradient on a boundary patch has a full (L^2) weak
differential and obeys the weak Beltrami bound once its tangential differential
is square integrable on the patch. Interior regularity is obtained from the
weighted weak equation of the same Sobolev representative. -/
theorem exists_boundary_naturalGradient_jet_of_tangential_derivative
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {U W : Opens E} [IsFiniteMeasure ((Vol).restrict (U : Set E))]
    {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty) (hUK : (U : Set E) ⊆ K) (hKW : K ⊆ W)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    (u : W1p Vol U (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {T : E → E}
    (hT : HasWeakLineDerivOn Vol U (radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u) T (e 1))
    (hN : MemLp (radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u) 2
      ((Vol).restrict (U : Set E)))
    (hTLp : MemLp T 2 ((Vol).restrict (U : Set E))) :
    let N := radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u
    ∃ D : E → E →L[ℝ] E, ∃ κ B : ℝ, 0 ≤ κ ∧ κ < 1 ∧ 0 ≤ B ∧
      HasWeakFDerivOn Vol U N D ∧
      MemLp N 2 ((Vol).restrict (U : Set E)) ∧ MemLp D 2 ((Vol).restrict (U : Set E)) ∧
      ∀ᵐ x ∂(Vol).restrict (U : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
        κ * ‖chartDerivativeZ (D x)‖ + B * ‖conjugateChartIso (N x)‖ := by
  intro N
  have hUW := hUK.trans hKW
  have hA₁ : ContDiffOn ℝ 1 A W := hA.of_le (by norm_num)
  obtain ⟨v, hv, _, hgrad, hv₃⟩ := exists_interior_representative_of_weighted_pChartFlux
    hp (hA.mono hUW) (fun x hx => hpos x (hUW hx)) u hweak
  obtain ⟨D, hD, hNLp, hDLp⟩ := exists_boundary_weakFDerivOn_naturalGradient_of_tangential
    hp hK hKn hUK hKW hA₁ hpos u hweak hv hgrad hv₃ hT hN hTLp
  obtain ⟨κ, B, hκ, hκ₁, hB, hI⟩ := ae_weak_naturalGradient_beltrami_inequality
    hp hK hKn hUK hKW hA₁ hpos u hweak hD hNLp hDLp
  exact ⟨D, κ, B, hκ, hκ₁, hB, hD, hNLp, hDLp, hI⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_boundary_naturalGradient_jet_of_tangential_derivative
