import WolffDivergenceTestFormat
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem memLp_boundedCoefficientOn_mul
    {Ω : Set E} (hΩ : MeasurableSet Ω) {a w : E → ℝ} (ha : Continuous a)
    (hW : MemLp w 2 ((volume : Measure E).restrict Ω)) (B : ℝ)
    (hB : ∀ x ∈ Ω, |a x| ≤ B) :
    MemLp (fun x => a x * w x) 2 ((volume : Measure E).restrict Ω) ∧
      eLpNorm (fun x => a x * w x) 2 ((volume : Measure E).restrict Ω) ≤
        ENNReal.ofReal B * eLpNorm w 2 ((volume : Measure E).restrict Ω) := by
  have hmeas : AEStronglyMeasurable (fun x => a x * w x) ((volume : Measure E).restrict Ω) :=
    ha.aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hAE : ∀ᵐ x ∂((volume : Measure E).restrict Ω), ‖a x * w x‖ ≤ B * ‖w x‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hΩ] with x hx
    rw [norm_mul, Real.norm_eq_abs (a x)]
    exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
  exact ⟨hW.of_le_mul hmeas hAE, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hAE 2⟩

private theorem continuous_coordinateDivergence_of_contDiff {b : E → E}
    (hb : ContDiff ℝ ∞ b) : Continuous (coordinateDivergence b) := by
  change Continuous (fun x => coordinateDivergence b x)
  simp_rw [coordinateDivergence_eq_sum]
  exact continuous_finsetSum Finset.univ fun i _ =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)).continuous.comp
      (((EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff.comp hb).continuous_fderiv (by simp))

/-- The three mixed-source data have whole-space L² representatives after
zero extension. Their norms are bounded by the original local L² data and
the supplied bounded drift and zeroth-order coefficient. -/
theorem exists_L2_zeroExtendedMixedData
    {Ω : Opens E} {b : E → E} {c w H : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (hc : Continuous c)
    (hW : MemLp w 2 ((volume : Measure E).restrict Ω))
    (hH : MemLp H 2 ((volume : Measure E).restrict Ω))
    (Czero Cdrift : ℝ) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift)
    (hD₀ : ∀ x ∈ (Ω : Set E), |coordinateDivergence b x - c x| ≤ Czero)
    (hD₁ : ∀ i : Fin 2, ∀ x ∈ (Ω : Set E), |b x i| ≤ Cdrift) :
    let ν := (volume : Measure E).restrict Ω
    ∃ (u F : Lp ℝ 2 (volume : Measure E)) (G : Fin 2 → Lp ℝ 2 (volume : Measure E)),
      (u : E → ℝ) =ᵐ[volume] (Ω : Set E).indicator w ∧
      (F : E → ℝ) =ᵐ[volume] (Ω : Set E).indicator
        (fun x => H x + (coordinateDivergence b x - c x) * w x) ∧
      (∀ i, (G i : E → ℝ) =ᵐ[volume] (Ω : Set E).indicator (fun x => -(b x i) * w x)) ∧
      ‖u‖ = (eLpNorm w 2 ν).toReal ∧
      ‖F‖ ≤ (eLpNorm H 2 ν).toReal + Czero * (eLpNorm w 2 ν).toReal ∧
      (∀ i, ‖G i‖ ≤ Cdrift * (eLpNorm w 2 ν).toReal) := by
  intro ν
  let z (x : E) := coordinateDivergence b x - c x
  let f (x : E) := H x + z x * w x
  let g (i : Fin 2) (x : E) := -(b x i) * w x
  let U := (Ω : Set E).indicator w
  let F₀ := (Ω : Set E).indicator f
  let S (i : Fin 2) := (Ω : Set E).indicator (g i)
  have hΩ := Ω.isOpen.measurableSet
  have hz : Continuous z := (continuous_coordinateDivergence_of_contDiff hb).sub hc
  obtain ⟨hzMem, hzNorm⟩ := memLp_boundedCoefficientOn_mul hΩ hz hW Czero hD₀
  have hgm (i : Fin 2) : MemLp (g i) 2 ν ∧
      eLpNorm (g i) 2 ν ≤ ENNReal.ofReal Cdrift * eLpNorm w 2 ν := by
    have hc' : Continuous (fun x => -(b x i)) :=
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp hb.continuous).neg
    exact memLp_boundedCoefficientOn_mul hΩ hc' hW Cdrift fun x hx => by
      rw [abs_neg]
      exact hD₁ i x hx
  have hf : MemLp f 2 ν := hH.add hzMem
  have hUM : MemLp U 2 (volume : Measure E) :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hW
  have hFM : MemLp F₀ 2 (volume : Measure E) :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hf
  have hGM (i : Fin 2) : MemLp (S i) 2 (volume : Measure E) :=
    (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (hgm i).1
  refine ⟨hUM.toLp U, hFM.toLp F₀, (fun i => (hGM i).toLp (S i)),
    hUM.coeFn_toLp, hFM.coeFn_toLp, (fun i => (hGM i).coeFn_toLp), ?_, ?_, ?_⟩
  · rw [Lp.norm_toLp, show U = (Ω : Set E).indicator w from rfl,
      eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
  · have hFn : eLpNorm f 2 ν ≤ eLpNorm H 2 ν + ENNReal.ofReal Czero * eLpNorm w 2 ν := by
      calc
        _ ≤ eLpNorm H 2 ν + eLpNorm (fun x => z x * w x) 2 ν :=
          eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
        _ ≤ _ := add_le_add le_rfl hzNorm
    have hfin : eLpNorm H 2 ν + ENNReal.ofReal Czero * eLpNorm w 2 ν ≠ ⊤ :=
      (ENNReal.add_lt_top.mpr ⟨hH.eLpNorm_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW.eLpNorm_lt_top⟩).ne
    rw [Lp.norm_toLp, show F₀ = (Ω : Set E).indicator f from rfl,
      eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
    have hn := ENNReal.toReal_mono hfin hFn
    rwa [ENNReal.toReal_add hH.eLpNorm_lt_top.ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW.eLpNorm_lt_top).ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hZero] at hn
  · intro i
    rw [Lp.norm_toLp, show S i = (Ω : Set E).indicator (g i) from rfl,
      eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet]
    have hn := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW.eLpNorm_lt_top).ne
      (hgm i).2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDrift] at hn

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_L2_zeroExtendedMixedData
