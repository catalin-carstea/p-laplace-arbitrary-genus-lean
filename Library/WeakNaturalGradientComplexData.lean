import ConjugateChartWirtinger
import BeltramiLocalRegularity
import MeasuredBeltramiFactors
import WirtingerInverse

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Complex
open scoped ENNReal NNReal Topology ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

/-- Almost-everywhere data suffice for the measured coefficient choice. -/
theorem exists_measurable_beltrami_factors_of_ae_inequality
    {X : Type*} [MeasurableSpace X] {ν : Measure X} {f a b : X → ℂ}
    (hf : AEStronglyMeasurable f ν) (ha : AEStronglyMeasurable a ν) (hb : AEStronglyMeasurable b ν)
    {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hI : ∀ᵐ x ∂ν, ‖b x‖ ≤ k * ‖a x‖ + d * ‖f x‖) :
    ∃ m γ : X → ℂ, Measurable m ∧ Measurable γ ∧
      ∀ᵐ x ∂ν, ‖m x‖ ≤ k ∧ ‖γ x‖ ≤ d ∧ b x = m x * a x + γ x * f x := by
  let F := hf.mk f
  let G := ha.mk a
  let H := hb.mk b
  let S := {x | ‖H x‖ ≤ k * ‖G x‖ + d * ‖F x‖}
  have hS : ∀ᵐ x ∂ν, x ∈ S := by
    filter_upwards [hI, hf.ae_eq_mk, ha.ae_eq_mk, hb.ae_eq_mk] with x hx hxF hxG hxH
    change ‖H x‖ ≤ k * ‖G x‖ + d * ‖F x‖
    rw [← (show b x = H x from hxH), ← (show a x = G x from hxG), ← (show f x = F x from hxF)]
    exact hx
  obtain ⟨m, γ, hm, hγ, hEq⟩ := exists_measurable_beltrami_factors_of_measurable_inequality
    (Ω := S) hf.measurable_mk ha.measurable_mk hb.measurable_mk hk hd (fun _ hx => hx)
  refine ⟨m, γ, hm, hγ, ?_⟩
  filter_upwards [hS, hf.ae_eq_mk, ha.ae_eq_mk, hb.ae_eq_mk] with x hx hxF hxG hxH
  rw [hxF, hxG, hxH]
  exact hEq x hx

private def derivativeCoordinate (i : Fin 2) : M →L[ℝ] ℂ :=
  conjugateChartIso.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ E (e i))

private def wirtingerCoordinate (sign : ℂ) : M →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (derivativeCoordinate 0 + sign • derivativeCoordinate 1)

private theorem wirtingerCoordinate_neg (D : M) :
    wirtingerCoordinate (-Complex.I) D = chartDerivativeZ D := by
  change (1 / 2 : ℝ) • (conjugateChartIso (D (e 0)) + (-Complex.I) * conjugateChartIso (D (e 1))) =
    (conjugateChartIso (D (e 0)) - Complex.I * conjugateChartIso (D (e 1))) / 2
  rw [Complex.real_smul]
  push_cast
  ring

private theorem wirtingerCoordinate_pos (D : M) :
    wirtingerCoordinate Complex.I D = chartDerivativeBarZ D := by
  change (1 / 2 : ℝ) • (conjugateChartIso (D (e 0)) + (Complex.I) * conjugateChartIso (D (e 1))) =
    (conjugateChartIso (D (e 0)) + Complex.I * conjugateChartIso (D (e 1))) / 2
  rw [Complex.real_smul]
  push_cast
  ring

/-- Transport of the actual natural-gradient first jet and its two
Wirtinger parts to the complex coordinate preserves all L² data. -/
theorem memLp_two_chartComplex_gradient_jet
    {Ω : Opens E} {N : E → E} {D : E → M}
    (hN : MemLp N 2 ((volume : Measure E).restrict (Ω : Set E)))
    (hD : MemLp D 2 ((volume : Measure E).restrict (Ω : Set E))) :
    let ν := (volume : Measure ℂ).restrict (chartComplexOpens Ω : Set ℂ)
    let f := conjugateChartIso ∘ N ∘ chartComplexIso.symm
    let a := chartDerivativeZ ∘ D ∘ chartComplexIso.symm
    let b := chartDerivativeBarZ ∘ D ∘ chartComplexIso.symm
    let J := conjugateChartDerivative ∘ D ∘ chartComplexIso.symm
    MemLp f 2 ν ∧ MemLp a 2 ν ∧ MemLp b 2 ν ∧ MemLp J 2 ν := by
  intro ν f a b J
  have hT := measurePreserving_chartComplexIso_symm Ω
  let L := ContinuousLinearMap.compL ℝ E E ℂ conjugateChartIso.toContinuousLinearMap
  let R := (ContinuousLinearMap.compL ℝ ℂ E ℂ).flip chartComplexIso.symm.toContinuousLinearMap
  have hf := (conjugateChartIso.toContinuousLinearMap.comp_memLp' hN).comp_measurePreserving hT
  have ha : MemLp (chartDerivativeZ ∘ D) 2 ((volume : Measure E).restrict (Ω : Set E)) :=
    ((wirtingerCoordinate (-Complex.I)).comp_memLp' hD).ae_eq
      (Eventually.of_forall fun x => wirtingerCoordinate_neg (D x))
  have hb : MemLp (chartDerivativeBarZ ∘ D) 2 ((volume : Measure E).restrict (Ω : Set E)) :=
    ((wirtingerCoordinate Complex.I).comp_memLp' hD).ae_eq
      (Eventually.of_forall fun x => wirtingerCoordinate_pos (D x))
  have hJ : MemLp (conjugateChartDerivative ∘ D) 2 ((volume : Measure E).restrict (Ω : Set E)) := by
    change MemLp ((R.comp L) ∘ D) 2 _
    exact (R.comp L).comp_memLp' hD
  exact ⟨hf, ha.comp_measurePreserving hT, hb.comp_measurePreserving hT, hJ.comp_measurePreserving hT⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_measurable_beltrami_factors_of_ae_inequality
#print axioms PLaplaceGenus.memLp_two_chartComplex_gradient_jet
