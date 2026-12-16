import BeltramiLocalRegularityGrowthForcing
import WeakNaturalGradientComplexData

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

/-- The near-two planar continuity estimate with additive inhomogeneous
growth. This is the form needed after a target shear and reflection of a
natural-gradient field. -/
theorem exists_local_continuous_of_weakBeltrami_growth_inequality
    {Ω : Opens ℂ} {f a b : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hKΩ : closedBall c R ⊆ Ω)
    (hf : MemWkpLoc 2 Ω 1 f) (hb : MemLpLoc 2 Ω b)
    (hD : HasWeakFDerivOn CMeasure Ω f (fun z => wirtingerPartsCLM (a z) (b z)))
    {κ : ℝ≥0} (hκ : κ < 1) {A : ℝ} (hA : 0 ≤ A)
    (hfM : AEStronglyMeasurable f ((CMeasure).restrict Ω))
    (haM : AEStronglyMeasurable a ((CMeasure).restrict Ω))
    (hbM : AEStronglyMeasurable b ((CMeasure).restrict Ω))
    (hI : ∀ᵐ z ∂(CMeasure).restrict Ω, ‖b z‖ ≤ κ * ‖a z‖ + A * (1 + ‖f z‖)) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ (∞ : ℝ≥0∞) ∧ ∃ S : ℂ → ℂ, Continuous S ∧
      f =ᵐ[(CMeasure).restrict (ball c (R / 2))] S ∧
      MemWkpLoc p (ball c (R / 2)) 1 f := by
  let F := fun z => ((1 + ‖f z‖ : ℝ) : ℂ)
  have hF (z : ℂ) : ‖F z‖ = 1 + ‖f z‖ := by
    rw [show F z = ((1 + ‖f z‖ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hFM : AEStronglyMeasurable F ((CMeasure).restrict Ω) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (aestronglyMeasurable_const.add hfM.norm)
  obtain ⟨m, γ, hm, hγ, hEq⟩ := exists_measurable_beltrami_factors_of_ae_inequality
    hFM haM hbM κ.coe_nonneg hA (hI.mono fun z hz => by rw [hF]; exact hz)
  let j := fun z => γ z * F z
  have hj : AEStronglyMeasurable j ((CMeasure).restrict Ω) := hγ.aestronglyMeasurable.mul hFM
  have hjb : ∀ᵐ z ∂(CMeasure).restrict Ω, ‖j z‖ ≤ A * (1 + ‖f z‖) := by
    filter_upwards [hEq] with z hz
    dsimp only [j]
    rw [norm_mul, hF]
    exact mul_le_mul_of_nonneg_right hz.2.1 (by positivity)
  exact exists_local_continuous_of_weakBeltrami_with_growth_forcing hR hKΩ hf hb hD hκ
    hm.aestronglyMeasurable hj (hEq.mono fun _ hz => hz.1) hjb (hEq.mono fun _ hz => hz.2.2)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_local_continuous_of_weakBeltrami_growth_inequality
