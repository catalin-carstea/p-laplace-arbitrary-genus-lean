import CriticalSetValueCutoff
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)

private theorem eventually_criticalValueCutoff_comp_eq_zero {Ω : Opens E} {f : E → ℝ}
    (hF : ContinuousOn f Ω) {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ Ω) (hfx : f x = 0) :
    criticalValueCutoff ε ∘ f =ᶠ[𝓝 x] (fun _ => 0) := by
  have hc := ((hF x hx).continuousAt (Ω.isOpen.mem_nhds hx)).abs
  have hh : |f x| < ε := by simpa [hfx] using hε
  filter_upwards [hc.eventually (Iio_mem_nhds hh)] with y hy
  exact criticalValueCutoff_eq_zero hε (show |f y| < ε from hy).le

/-- A continuous real function that is C¹ off its zero set has a C¹
value-cutoff approximation. -/
theorem contDiffOn_criticalValueCutoff_comp {Ω : Opens E} {f : E → ℝ}
    (hF : ContinuousOn f Ω) (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 1 f x)
    {ε : ℝ} (hε : 0 < ε) : ContDiffOn ℝ 1 (criticalValueCutoff ε ∘ f) Ω := by
  intro x hx
  by_cases hfx : f x = 0
  · exact (contDiffAt_const.congr_of_eventuallyEq
      (eventually_criticalValueCutoff_comp_eq_zero hF hε hx hfx)).contDiffWithinAt
  · exact (((contDiff_criticalValueCutoff ε).of_le (by simp)).contDiffAt.comp x
      (hC x hx hfx)).contDiffWithinAt

/-- The cutoff derivative is the exact classical derivative off the
zero set and vanishes near every point of the erased set. -/
theorem fderiv_criticalValueCutoff_comp {Ω : Opens E} {f : E → ℝ}
    (hF : ContinuousOn f Ω) (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 1 f x)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ Ω) :
    fderiv ℝ (criticalValueCutoff ε ∘ f) x =
      deriv (criticalValueCutoff ε) (f x) • {y | f y ≠ 0}.indicator (fderiv ℝ f) x := by
  by_cases hfx : f x = 0
  · rw [(eventually_criticalValueCutoff_comp_eq_zero hF hε hx hfx).fderiv_eq,
      fderiv_const_apply, indicator_of_notMem (show x ∉ {y | f y ≠ 0} from not_not_intro hfx), smul_zero]
  · rw [indicator_of_mem (show x ∈ {y | f y ≠ 0} from hfx)]
    have h := ((contDiff_criticalValueCutoff ε).differentiable (by simp) (f x)).hasDerivAt
    exact (h.comp_hasFDerivAt x ((hC x hx hfx).differentiableAt one_ne_zero).hasFDerivAt).fderiv

set_option maxHeartbeats 4200000 in
/-- Removing the zero set from an integrable classical differential
of a continuous function does not discard a singular derivative.
The displayed extension by zero is the actual weak differential. -/
theorem hasWeakFDerivOn_of_continuousOn_off_zero_integrable
    {Ω : Opens E} {f : E → ℝ}
    (hF : ContinuousOn f Ω) (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 1 f x)
    (hf : IntegrableOn f (Ω : Set E))
    (hD : IntegrableOn ({x | f x ≠ 0}.indicator (fderiv ℝ f)) (Ω : Set E)) :
    HasWeakFDerivOn (volume : Measure E) Ω f ({x | f x ≠ 0}.indicator (fderiv ℝ f)) := by
  let D := {x | f x ≠ 0}.indicator (fderiv ℝ f)
  let ε (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let F := fun n => criticalValueCutoff (ε n) ∘ f
  have hε (n : ℕ) : 0 < ε n := by positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hFc (n : ℕ) : ContDiffOn ℝ 1 (F n) Ω := contDiffOn_criticalValueCutoff_comp hF hC (hε n)
  have hsmall {x : E} (hx : f x ≠ 0) : ∀ᶠ n in atTop, 2 * ε n < |f x| :=
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hε0).eventually
      (Iio_mem_nhds (by simpa using abs_pos.mpr hx))
  have hFpt (x : E) : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : f x = 0
    · exact Eventually.of_forall fun n => by
        change f x = criticalValueCutoff (ε n) (f x)
        rw [hx, criticalValueCutoff_eq_zero (hε n) (by simpa using (hε n).le)]
    · filter_upwards [hsmall hx] with n hn
      exact (criticalValueCutoff_eq_self (hε n) hn).symm
  have hread (n : ℕ) (x : E) (hx : x ∈ Ω) :
      fderiv ℝ (F n) x = deriv (criticalValueCutoff (ε n)) (f x) • D x :=
    fderiv_criticalValueCutoff_comp hF hC (hε n) hx
  have hDpt (x : E) (hx : x ∈ Ω) : Tendsto (fun n => fderiv ℝ (F n) x) atTop (𝓝 (D x)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hz : f x = 0
    · have hDz : D x = 0 := indicator_of_notMem (show x ∉ {y | f y ≠ 0} from not_not_intro hz) _
      exact Eventually.of_forall fun n => by
        change D x = fderiv ℝ (F n) x
        rw [hread n x hx, hDz, smul_zero]
    · filter_upwards [hsmall hz] with n hn
      rw [hread n x hx, deriv_criticalValueCutoff_eq_one (hε n) hn, one_smul]
  have hFconv : Tendsto (fun n => ∫⁻ x in (Ω : Set E), ‖F n x - f x‖ₑ) atTop (𝓝 0) := by
    have h := tendsto_lintegral_norm_of_dominated_convergence (μ := (volume : Measure E).restrict Ω)
      (fun n => (hFc n).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet)
      hf.norm.hasFiniteIntegral (fun n => Eventually.of_forall fun x => by
        simpa only [F, Function.comp_apply, Real.norm_eq_abs] using abs_criticalValueCutoff_le (hε n) (f x))
      (Eventually.of_forall hFpt)
    simpa only [ofReal_norm] using h
  obtain ⟨C, hC1, hCb⟩ := exists_uniform_abs_deriv_criticalValueCutoff_le
  have hDconv : Tendsto (fun n => ∫⁻ x in (Ω : Set E), ‖fderiv ℝ (F n) x - D x‖ₑ)
      atTop (𝓝 0) := by
    have h := tendsto_lintegral_norm_of_dominated_convergence (μ := (volume : Measure E).restrict Ω)
      (fun n => ((hFc n).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).aestronglyMeasurable Ω.isOpen.measurableSet)
      (hD.norm.const_mul C).hasFiniteIntegral
      (fun n => by
        filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) Ω.isOpen.measurableSet] with x hx
        rw [hread n x hx, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hCb (ε n) (hε n) (f x)) (norm_nonneg _))
      ((ae_restrict_mem (μ := (volume : Measure E)) Ω.isOpen.measurableSet).mono hDpt)
    simpa only [ofReal_norm] using h
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub hf.locallyIntegrableOn
    (fun v => IntegrableOn.locallyIntegrableOn (hD.apply_continuousLinearMap v))
    (fun n => (hFc n).hasWeakFDerivOn_fderiv) hFconv hDconv

/-- A finite-area patch admits removal at Sobolev exponent two whenever
the value and the zero-extended classical derivative are square integrable. -/
theorem exists_surfaceChartW12_of_continuousOn_off_zero
    {Ω : Opens E} [IsFiniteMeasure ((volume : Measure E).restrict (Ω : Set E))] {f : E → ℝ}
    (hF : ContinuousOn f Ω) (hC : ∀ x ∈ Ω, f x ≠ 0 → ContDiffAt ℝ 1 f x)
    (hf : MemLp f 2 ((volume : Measure E).restrict (Ω : Set E)))
    (hD : MemLp ({x | f x ≠ 0}.indicator (fderiv ℝ f)) 2
      ((volume : Measure E).restrict (Ω : Set E))) :
    ∃ u : W1p (volume : Measure E) Ω 2,
      W1p.value u =ᵐ[(volume : Measure E).restrict (Ω : Set E)] f ∧
      W1p.gradient u =ᵐ[(volume : Measure E).restrict (Ω : Set E)]
        fun x => (InnerProductSpace.toDual ℝ E).symm
          ({y | f y ≠ 0}.indicator (fderiv ℝ f) x) :=
  W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hf hD
    (hasWeakFDerivOn_of_continuousOn_off_zero_integrable hF hC
      (hf.integrable (by norm_num)) (hD.integrable (by norm_num)))

end PLaplaceGenus

#print axioms PLaplaceGenus.hasWeakFDerivOn_of_continuousOn_off_zero_integrable
#print axioms PLaplaceGenus.exists_surfaceChartW12_of_continuousOn_off_zero
