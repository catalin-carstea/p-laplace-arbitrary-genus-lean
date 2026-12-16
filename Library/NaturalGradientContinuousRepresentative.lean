module

public import NaturalGradientPower
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative

public section

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

/-- A continuous representative of the natural gradient recovers the
actual classical gradient of a C¹ representative of the potential,
including exactly at its zeros. -/
theorem exists_contDiffOn_one_of_continuous_naturalGradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω V : Opens E} (hV : V ≤ Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p μ Ω p)
    {s : ℝ} (hs : -1 < s) {N : E → E} (hN : ContinuousOn N V)
    (hNat : (fun x => radialGradientPower s (W1p.gradient u x)) =ᵐ[μ.restrict (V : Set E)] N) :
    ∃ U : E → ℝ, ContDiffOn ℝ 1 U V ∧ (W1p.value u : E → ℝ) =ᵐ[μ.restrict (V : Set E)] U ∧
      ∀ x ∈ V, ∇ U x = radialGradientPower ((s + 1)⁻¹ - 1) (N x) := by
  let F := fun x => radialGradientPower ((s + 1)⁻¹ - 1) (N x)
  have hF : ContinuousOn F V := by
    have h : -1 < (s + 1)⁻¹ - 1 := by
      have h' : 0 < (s + 1)⁻¹ := inv_pos.2 (by linarith)
      linarith
    exact (continuous_radialGradientPower (E := E) h).comp_continuousOn hN
  have hAge : (W1p.gradient u : E → E) =ᵐ[μ.restrict (V : Set E)] F := by
    filter_upwards [hNat] with x hx
    dsimp [F]
    rw [← hx, radialGradientPower_inverse hs]
  have hD : HasWeakFDerivOn μ V (W1p.value u) (fun x => innerSL ℝ (F x)) :=
    ((W1p.hasWeakFDerivOn u).mono hV).congr_ae_deriv
      (hAge.mono fun x h => congrArg (innerSL ℝ) h)
  have hDc : ContinuousOn (fun x => innerSL ℝ (F x)) V :=
    (innerSL ℝ).continuous.comp_continuousOn hF
  obtain ⟨U, hU, hUeq, hUD⟩ := hD.exists_contDiffOn_one_ae_eq hDc
  refine ⟨U, hU, hUeq, fun x hx => ?_⟩
  rw [gradient, (hUD x hx).fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (F x)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_one_of_continuous_naturalGradient
