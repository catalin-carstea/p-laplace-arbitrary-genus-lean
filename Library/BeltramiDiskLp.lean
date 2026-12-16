module

public import BeltramiCoefficientApproximation
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

public section

open Filter Set Function MeasureTheory TopologicalSpace Metric TauCeti
open scoped NNReal ENNReal Topology

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

private theorem ae_norm_le_indicator_of_ae_disk_bounds
    {f : ℂ → ℂ} {c : ℂ} {r : ℝ} {K : ℝ≥0}
    (hK : ∀ᵐ z ∂CMeasure, ‖f z‖ ≤ (K : ℝ))
    (hf : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → f z = 0) :
    ∀ᵐ z ∂CMeasure, ‖f z‖ ≤ (closedBall c r).indicator (fun _ : ℂ => (K : ℝ)) z := by
  filter_upwards [hK, hf] with z hz hz'
  by_cases h : z ∈ closedBall c r
  · rwa [indicator_of_mem h]
  · rw [indicator_of_notMem h, hz' h, norm_zero]

/-- A commonly bounded coefficient supported on one disk has a
uniform finite (L^p) bound. This includes arbitrary a.e. representatives. -/
theorem exists_disk_Lp_bound (c : ℂ) (r : ℝ) (K : ℝ≥0)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℂ → ℂ}, AEStronglyMeasurable f CMeasure →
      (∀ᵐ z ∂CMeasure, ‖f z‖ ≤ (K : ℝ)) →
      (∀ᵐ z ∂CMeasure, z ∉ closedBall c r → f z = 0) →
      ∃ h : MemLp f p CMeasure, ‖h.toLp f‖ ≤ C := by
  let s := closedBall c r
  let B := s.indicator (fun _ : ℂ => (K : ℝ))
  have hB : MemLp B p CMeasure := memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet _
    (Or.inr (isCompact_closedBall c r).measure_lt_top.ne)
  refine ⟨(eLpNorm B p CMeasure).toReal, ENNReal.toReal_nonneg, fun {f} hfM hfK hfS => ?_⟩
  have h := ae_norm_le_indicator_of_ae_disk_bounds hfK hfS
  have hf := hB.mono' hfM h
  exact ⟨hf, (Lp.norm_toLp f hf).trans_le
    (ENNReal.toReal_mono hB.eLpNorm_ne_top (eLpNorm_mono_ae_real hfM h))⟩

/-- Commonly supported a.e. ellipticity-bounded approximations converge
strongly in every common finite Lebesgue exponent. -/
theorem tendsto_toLp_of_ae_disk_bounded
    {p : ℝ≥0∞} (hpTop : p ≠ ∞) [Fact (1 ≤ p)]
    {f : ℕ → ℂ → ℂ} {f₀ : ℂ → ℂ} {c : ℂ} {r : ℝ} {K : ℝ≥0}
    (hf : ∀ n, MemLp (f n) p CMeasure) (hf₀ : MemLp f₀ p CMeasure)
    (hfK : ∀ n, ∀ᵐ z ∂CMeasure, ‖f n z‖ ≤ (K : ℝ))
    (hf₀K : ∀ᵐ z ∂CMeasure, ‖f₀ z‖ ≤ (K : ℝ))
    (hfS : ∀ n, ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → f n z = 0)
    (hf₀S : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → f₀ z = 0)
    (hae : ∀ᵐ z ∂CMeasure, Tendsto (fun n => f n z) atTop (𝓝 (f₀ z))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hf₀.toLp f₀)) := by
  let S := closedBall c r
  let B := S.indicator (fun _ : ℂ => (1 : ℝ))
  have hB : MemLp B p CMeasure := memLp_indicator_const _ isClosed_closedBall.measurableSet.nullMeasurableSet _
    (Or.inr (isCompact_closedBall c r).measure_lt_top.ne)
  have hBound (n : ℕ) : ∀ᵐ z ∂CMeasure, ‖f n z - f₀ z‖ₑ ≤ ↑(2 * K) * ‖B z‖ₑ := by
    filter_upwards [hfK n, hf₀K, hfS n, hf₀S] with z hK h0K hS h0S
    by_cases h : z ∈ S
    · rw [show B z = 1 from indicator_of_mem h _, eNorm_one, mul_one]
      exact_mod_cast (norm_sub_le _ _).trans (by linarith : ‖f n z‖ + ‖f₀ z‖ ≤ 2 * (K : ℝ))
    · rw [show B z = 0 from indicator_of_notMem h _, hS h, h0S h, sub_self, eNorm_zero, eNorm_zero, mul_zero]
  have ht := tendsto_eLpNorm_sub_of_ae_tendsto (m := CMeasure) hpTop
    (Eventually.of_forall fun n => (hf n).aestronglyMeasurable) hB (Eventually.of_forall hBound) hae
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  refine ht.congr fun n => eLpNorm_congr_ae ?_
  exact ((hf n).coeFn_toLp.sub hf₀.coeFn_toLp).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_disk_Lp_bound
#print axioms PLaplaceGenus.tendsto_toLp_of_ae_disk_bounded
