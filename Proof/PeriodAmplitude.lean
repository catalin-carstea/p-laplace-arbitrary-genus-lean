import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace PLaplaceGenus

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]

/-- Multiplying a nonnegative period density by a localized positive
exponential amplitude can add any prescribed nonnegative mass. -/
theorem exists_period_amplitude (ρ d : C(K, ℝ))
    (hρ : ∀ x, 0 ≤ ρ x) (hd : ∀ x, 0 ≤ d x)
    {x₀ : K} (hx : x₀ ∈ μ.support) (hρx : 0 < ρ x₀) (hdx : 0 < d x₀)
    (b : ℝ) (hb : 0 ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ (∫ x, (Real.exp (t * ρ x) - 1) * d x ∂μ) = b := by
  let w (x : K) := ρ x * d x
  have hw : Continuous w := ρ.continuous.mul d.continuous
  have hw₀ (x : K) : 0 ≤ w x := mul_nonneg (hρ x) (hd x)
  have hwi : Integrable w μ := hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)
  let c := ∫ x, w x ∂μ
  have hc : 0 < c := by
    apply (integral_pos_iff_support_of_nonneg hw₀ hwi).2
    have hset : Function.support w = {x | 0 < w x} := by
      ext x
      change w x ≠ 0 ↔ 0 < w x
      exact ⟨fun h => lt_of_le_of_ne (hw₀ x) h.symm, fun h => h.ne'⟩
    rw [hset]
    exact (Measure.mem_support_iff_forall x₀).mp hx _
      ((isOpen_lt continuous_const hw).mem_nhds (mul_pos hρx hdx))
  let f (t : ℝ) (x : K) := (Real.exp (t * ρ x) - 1) * d x
  let P (t : ℝ) := ∫ x, f t x ∂μ
  have hfc : Continuous (Function.uncurry f) :=
    ((Real.continuous_exp.comp (continuous_fst.mul (ρ.continuous.comp continuous_snd))).sub
      continuous_const).mul (d.continuous.comp continuous_snd)
  have hP : Continuous P := by
    simpa only [P, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ) hfc isCompact_univ)
  have hP₀ : P 0 = 0 := by simp [P,f]
  have hlower (t : ℝ) : t * c ≤ P t := by
    rw [show t*c = ∫ x, t*w x ∂μ by rw [integral_const_mul]]
    have ht : Integrable (t * w ·) μ := hwi.const_mul t
    have hft : Integrable (f t) μ :=
      (hfc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine integral_mono ht hft fun x => ?_
    change t * (ρ x * d x) ≤ (Real.exp (t * ρ x) - 1) * d x
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t * ρ x)]) (hd x)
  let T := b / c
  have hT : 0 ≤ T := div_nonneg hb hc.le
  have hB : b ≤ P T := by
    have h := hlower T
    rwa [div_mul_cancel₀ _ hc.ne'] at h
  obtain ⟨t,ht,htb⟩ := intermediate_value_Icc hT hP.continuousOn
    (show b ∈ Icc (P 0) (P T) by rw [hP₀]; exact ⟨hb,hB⟩)
  exact ⟨t,ht.1,htb⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_period_amplitude
