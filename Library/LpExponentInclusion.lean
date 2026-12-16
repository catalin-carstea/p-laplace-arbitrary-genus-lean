module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace LpExponent
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

def inclusionLinear (hpq : p ≤ q) : Lp E q μ →ₗ[ℝ] Lp E p μ where
  toFun f := ⟨f.1, Lp.antitone hpq f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] in
lemma inclusionLinear_coe (hpq : p ≤ q) (f : Lp E q μ) :
    inclusionLinear hpq f =ᵐ[μ] f := Filter.Eventually.of_forall fun _ => rfl

lemma exponent_nonneg (hpq : p ≤ q) : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
  by_cases hq : q = ∞
  · simp [hq, ENNReal.toReal_nonneg]
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hp_top : p ≠ ∞ := ne_of_lt (lt_of_le_of_lt hpq (lt_top_iff_ne_top.mpr hq))
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hqr : 0 < q.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q))) hq
  have hle : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  exact sub_nonneg.mpr (by simpa only [one_div] using (inv_le_inv₀ hqr hpr).2 hle)

lemma inclusionLinear_norm_le (hpq : p ≤ q) (f : Lp E q μ) :
    ‖inclusionLinear hpq f‖ ≤ (μ Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal * ‖f‖ := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq (Lp.aestronglyMeasurable f)
  have hfin : eLpNorm f q μ * μ Set.univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
      (ENNReal.rpow_ne_top_of_nonneg (exponent_nonneg hpq) (by finiteness))
  have hh := ENNReal.toReal_mono hfin h
  simpa [Lp.norm_def, inclusionLinear, ENNReal.toReal_mul, mul_comm] using hh

def inclusion (hpq : p ≤ q) : Lp E q μ →L[ℝ] Lp E p μ :=
  (inclusionLinear hpq).mkContinuous _ (inclusionLinear_norm_le hpq)

lemma inclusion_coe (hpq : p ≤ q) (f : Lp E q μ) :
    inclusion hpq f =ᵐ[μ] f := inclusionLinear_coe hpq f

lemma inclusion_norm_le (hpq : p ≤ q) :
    ‖inclusion (E := E) (μ := μ) hpq‖ ≤
      (μ Set.univ ^ (1 / p.toReal - 1 / q.toReal)).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg (inclusionLinear_norm_le hpq)
end LpExponent
#print axioms LpExponent.inclusion
#print axioms LpExponent.inclusion_coe
#print axioms LpExponent.inclusion_norm_le
