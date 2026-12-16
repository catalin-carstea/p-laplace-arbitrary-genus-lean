import LocalPoincare
import Mathlib.MeasureTheory.Integral.Average
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

namespace PLaplaceGenus

variable {Ω : Opens ChartPlane}
  [IsFiniteMeasure ((volume : Measure ChartPlane).restrict (Ω : Set ChartPlane))]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "Vol" => (volume : Measure ChartPlane)

private def subtractStreamAverage (u : W1p Vol Ω p) : W1p Vol Ω p :=
  u - W1p.const (⨍ x in (Ω : Set ChartPlane), W1p.value u x ∂Vol)

private theorem gradient_subtractStreamAverage (u : W1p Vol Ω p) :
    W1p.gradient (subtractStreamAverage u) = W1p.gradient u := by
  rw [subtractStreamAverage, map_sub, W1p.gradient_const, sub_zero]

private theorem subtractStreamAverage_sub (u v : W1p Vol Ω p) :
    subtractStreamAverage (u - v) = subtractStreamAverage u - subtractStreamAverage v := by
  let ν := (Vol).restrict (Ω : Set ChartPlane)
  have hv₁ : Integrable (W1p.value v : ChartPlane → ℝ) ν := (Lp.memLp _).integrable Fact.out
  have hu₁ : Integrable (W1p.value u : ChartPlane → ℝ) ν := (Lp.memLp _).integrable Fact.out
  have hvae := W1p.value_sub_ae u v
  have hAvg : (⨍ x, W1p.value (u - v) x ∂ν) =
      (⨍ x, W1p.value u x ∂ν) - ⨍ x, W1p.value v x ∂ν :=
    (average_congr hvae).trans (average_sub hu₁ hv₁)
  unfold subtractStreamAverage
  rw [hAvg]
  have hConst (a b : ℝ) : (W1p.const (a - b) : W1p Vol Ω p) =
      W1p.const a - W1p.const b := by
    rw [← W1p_smul_const_one (a - b), ← W1p_smul_const_one a, ← W1p_smul_const_one b]
    exact sub_smul a b (W1p.const 1 : W1p Vol Ω p)
  rw [hConst]
  abel

set_option linter.unusedVariables false in
private theorem exists_norm_subtractStreamAverage_le (hp : p ≠ ∞)
    (hconv : Convex ℝ (Ω : Set ChartPlane)) (hbd : Bornology.IsBounded (Ω : Set ChartPlane))
    (hν₀ : (Vol) (Ω : Set ChartPlane) ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : W1p Vol Ω p,
      ‖subtractStreamAverage u‖ ≤ C * ‖W1p.gradient u‖ := by
  let ν := (Vol).restrict (Ω : Set ChartPlane)
  let C := (Vol).real (Metric.ball (0 : ChartPlane) 1) *
    Metric.diam (Ω : Set ChartPlane) ^ (Module.finrank ℝ ChartPlane + 1) / (Vol).real (Ω : Set ChartPlane)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C + 1, by positivity, fun u => ?_⟩
  let m := ⨍ x in (Ω : Set ChartPlane), W1p.value u x ∂Vol
  let w := subtractStreamAverage u
  have hvae : W1p.value w =ᵐ[ν] fun x => W1p.value u x - m := by
    filter_upwards [W1p.value_sub_ae u (W1p.const m : W1p Vol Ω p),
      value_const_ae (U := Ω) (p := p) m] with x hx hm
    simp only [w, subtractStreamAverage, m, hx, Pi.sub_apply, hm]
  have hbase := W1p.eLpNorm_value_sub_setAverage_le_of_convex (S := (Ω : Set ChartPlane))
    hconv hbd subset_rfl hν₀ u
  have hbound : eLpNorm (W1p.value w) p ν ≤ ENNReal.ofReal C * ‖W1p.gradient u‖ₑ := by
    rw [eLpNorm_congr_ae hvae]
    exact hbase
  have hreal : ‖W1p.value w‖ ≤ C * ‖W1p.gradient u‖ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by rw [Lp.eNorm_def]; exact Lp.eLpNorm_ne_top _)) hbound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, toReal_eNorm] at h
    exact h
  calc
    ‖w‖ ≤ ‖W1p.value w‖ + ‖W1p.gradient w‖ := W1p.norm_le_norm_value_add_norm_gradient w
    _ ≤ C * ‖W1p.gradient u‖ + ‖W1p.gradient u‖ :=
      add_le_add hreal (le_of_eq (congrArg norm (gradient_subtractStreamAverage u)))
    _ = _ := by ring

/-- A strong Lp limit of gradients on a bounded convex open chart is
the gradient of a W¹p potential. The constants are fixed by subtracting
the mean before taking the complete Sobolev-space limit. -/
theorem exists_W1p_gradient_eq_of_tendsto_gradients (hp : p ≠ ∞)
    (hconv : Convex ℝ (Ω : Set ChartPlane)) (hbd : Bornology.IsBounded (Ω : Set ChartPlane))
    (hν₀ : (Vol) (Ω : Set ChartPlane) ≠ 0)
    {u : ℕ → W1p Vol Ω p} {G : Lp ChartPlane p ((Vol).restrict (Ω : Set ChartPlane))}
    (hG : Tendsto (fun n => W1p.gradient (u n)) atTop (𝓝 G)) :
    ∃ v : W1p Vol Ω p, W1p.gradient v = G := by
  let v := fun n => subtractStreamAverage (u n)
  obtain ⟨C, hC, hNorm⟩ := exists_norm_subtractStreamAverage_le (Ω := Ω) (p := p) hp hconv hbd hν₀
  have hd (n m : ℕ) : dist (v n) (v m) ≤ C * dist (W1p.gradient (u n)) (W1p.gradient (u m)) := by
    simp only [v, dist_eq_norm, ← subtractStreamAverage_sub]
    rw [← map_sub]
    exact hNorm (u n - u m)
  have hCauchy : CauchySeq v := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    have hCp : 0 < C + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hG.cauchySeq (ε / (C + 1)) (div_pos hε hCp)
    refine ⟨N, fun n hn m hm => (hd n m).trans_lt ?_⟩
    have hdist := (lt_div_iff₀ hCp).1 (hN n hn m hm)
    linarith [dist_nonneg (x := W1p.gradient (u n)) (y := W1p.gradient (u m))]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hCauchy
  have ht : Tendsto (fun n => W1p.gradientL (v n)) atTop (𝓝 (W1p.gradientL w)) :=
    W1p.gradientL.continuous.continuousAt.tendsto.comp hw
  simp only [v, W1p.gradientL_apply, gradient_subtractStreamAverage] at ht
  exact ⟨w, tendsto_nhds_unique ht hG⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_W1p_gradient_eq_of_tendsto_gradients
