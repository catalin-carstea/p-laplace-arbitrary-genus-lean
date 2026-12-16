import RegularizedFactoredFluxBounds
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The actual regularized, viscosity-augmented flux remains square
integrable when its factors are uniformly bounded. -/
theorem memLp_regularizedFactoredFlux
    {s ε δ M : ℝ} (hε : 0 < ε) (hs : s ≤ 0) (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    {A : X → E →L[ℝ] E} (hA : AEStronglyMeasurable A μ) (hMA : ∀ x, ‖A x‖ ≤ M)
    {u : X → E} (hu : MemLp u 2 μ) :
    MemLp (fun x => regularizedFactoredFlux s ε δ (A x) (u x)) 2 μ := by
  let R := regularizedRadialFlux (E := E) s ε
  have hR : Continuous R := continuous_iff_continuousAt.mpr fun x =>
    (hasFDerivAt_regularizedRadialFlux hε x (s := s)).continuousAt
  have hA' : AEStronglyMeasurable (fun x => (A x).adjoint) μ :=
    (adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable hA
  have heval : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hAu : AEStronglyMeasurable (fun x => A x (u x)) μ :=
    heval.comp_aestronglyMeasurable (hA.prodMk hu.aestronglyMeasurable)
  have hF : AEStronglyMeasurable (fun x => regularizedFactoredFlux s ε δ (A x) (u x)) μ :=
    (heval.comp_aestronglyMeasurable (hA'.prodMk (hR.comp_aestronglyMeasurable hAu))).add
      (hu.aestronglyMeasurable.const_smul δ)
  let C := M ^ 2 * ((1 + 2 * |s|) * ε ^ s) + δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply (hu.const_smul C).mono hF
  filter_upwards [] with x
  have h := regularizedFactoredFlux_norm_sub_le hε hs hδ hM (A x) (hMA x) 0 (u x)
  change ‖regularizedFactoredFlux s ε δ (A x) (u x)‖ ≤ ‖C • u x‖
  simpa only [regularizedFactoredFlux, regularizedRadialFlux, map_zero, smul_zero, add_zero,
    sub_zero, norm_smul, Real.norm_of_nonneg hC] using h

end PLaplaceGenus

#print axioms PLaplaceGenus.memLp_regularizedFactoredFlux
