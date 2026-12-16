import TauCeti.MeasureTheory.Function.Lp.LocalApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Translation
open MeasureTheory Set Filter TauCeti
open scoped ENNReal Topology
namespace PLaplaceGenus
variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {mu : Measure E} [mu.IsAddHaarMeasure] {p : ENNReal} [Fact (1 ≤ p)]
  {s : Set E}

local instance : (mu.restrict (univ : Set E)).IsAddHaarMeasure := by
  rw [Measure.restrict_univ]
  infer_instance

/-- Translation of a zero extension, followed by restriction, converges to the original field. -/
theorem zeroExtension_translate_restrict_tendsto (hp : p ≠ ∞) (hs : MeasurableSet s)
    (f : Lp F p (mu.restrict s)) :
    Tendsto (fun h : E =>
      Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
        simpa only [one_smul] using Measure.restrict_mono_set mu (subset_univ s))
        ((mu.restrict (univ : Set E)).translateLp p h
          (extendByZeroLpₗᵢ ℝ mu hs.nullMeasurableSet (subset_univ s) f))) (𝓝 0) (𝓝 f) := by
  let r : Lp F p (mu.restrict (univ : Set E)) →L[ℝ] Lp F p (mu.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
      simpa only [one_smul] using Measure.restrict_mono_set mu (subset_univ s))
  let e : Lp F p (mu.restrict s) →ₗᵢ[ℝ] Lp F p (mu.restrict (univ : Set E)) := extendByZeroLpₗᵢ ℝ mu hs.nullMeasurableSet (subset_univ s)
  have hre : r (e f) = f := by
    apply Lp.ext
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans
      (coeFn_extendByZeroLpₗᵢ_restrict ℝ hs.nullMeasurableSet (subset_univ s) f)
  have ht0 := (Measure.continuous_translateLp hp (e f)).tendsto (0 : E)
  rw [Measure.translateLp_zero] at ht0
  have ht := (r.continuous.tendsto (e f)).comp ht0
  simpa only [Function.comp_def, map_zero, hre, r, e] using ht

#print axioms zeroExtension_translate_restrict_tendsto
end PLaplaceGenus
