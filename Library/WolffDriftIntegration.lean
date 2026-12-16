import WolffClassicalMixedEquation
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

noncomputable section
set_option maxHeartbeats 2200000

open ContinuousLinearMap MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions InnerProductSpace Gradient ENNReal NNReal

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

/-- The product of a Sobolev value and a smooth drift has the expected
weak divergence. This is the integration by parts needed to move the
mixed drift datum to the right-hand side of the principal energy equation. -/
theorem integral_inner_drift_mul_gradient_eq_neg
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (u : W1p μ Ω 2) {b : E → E} (hb : ContDiff ℝ 1 b)
    (φ : 𝓓(Ω, ℝ)) :
    (∫ x, ⟪W1p.value u x • b x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ) =
      -(∫ x, φ x * (⟪b x, W1p.gradient u x⟫_ℝ +
        W1p.value u x * LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap) ∂μ) := by
  let B : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  let D x := B.precompL E (innerSL ℝ (W1p.gradient u x)) (b x) +
    B.precompR E (W1p.value u x) (fderiv ℝ b x)
  have huLoc (K : Set E) (_ : IsCompact K) (hK : K ⊆ (Ω : Set E)) :
      MemLp (W1p.value u : E → ℝ) 2 (μ.restrict K) :=
    (Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono_set μ hK)
  have hULoc (K : Set E) (_ : IsCompact K) (hK : K ⊆ (Ω : Set E)) :
      MemLp (fun x => innerSL ℝ (W1p.gradient u x)) 2 (μ.restrict K) :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' (Lp.memLp (W1p.gradient u))).mono_measure
      (Measure.restrict_mono_set μ hK)
  have hBLoc (K : Set E) (hK : IsCompact K) (_ : K ⊆ (Ω : Set E)) : MemLp b 2 (μ.restrict K) :=
    hb.continuous.continuousOn.memLp_restrict_of_subset_isCompact hK hK.measurableSet subset_rfl 2
  have hDBLoc (K : Set E) (hK : IsCompact K) (_ : K ⊆ (Ω : Set E)) :
      MemLp (fderiv ℝ b) 2 (μ.restrict K) :=
    (hb.continuous_fderiv one_ne_zero).continuousOn.memLp_restrict_of_subset_isCompact hK
      hK.measurableSet subset_rfl 2
  have hbW : HasWeakFDerivOn μ Ω b (fderiv ℝ b) := hb.contDiffOn.hasWeakFDerivOn_fderiv
  have hHalf : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 1 := by
    simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞)).le
  have hBW : HasWeakFDerivOn μ Ω (fun x => W1p.value u x • b x) D :=
    (W1p.hasWeakFDerivOn u).bilin_of_memLp B
      (p := 2) (p' := 2) (q := 2) (q' := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hHalf hHalf hHalf hbW huLoc hULoc hBLoc hDBLoc
  have hTrace (x : E) : LinearMap.trace ℝ E (D x).toLinearMap =
      ⟪b x, W1p.gradient u x⟫_ℝ + W1p.value u x * LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner _ e, LinearMap.trace_eq_sum_inner _ e]
    have hD (i : ι) : (D x).toLinearMap (e i) =
        ⟪e i, W1p.gradient u x⟫_ℝ • b x + W1p.value u x • fderiv ℝ b x (e i) := by
      change D x (e i) = _
      simp only [D, B, add_apply, precompL_apply, precompR_apply, compL_apply, ContinuousLinearMap.comp_apply, lsmul_apply,
        innerSL_apply_apply, real_inner_comm (e i) (W1p.gradient u x)]
    simp_rw [hD, inner_add_right, inner_smul_right, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hB : (∑ i, ⟪e i, W1p.gradient u x⟫_ℝ * ⟪e i, b x⟫_ℝ) =
        ⟪b x, W1p.gradient u x⟫_ℝ := by
      rw [← (e).sum_inner_mul_inner (b x) (W1p.gradient u x)]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (b x), mul_comm]
    rw [hB]
    rfl
  have hInt := hBW.integral_inner_gradient_eq_neg_integral_smul_trace φ
  simp_rw [hTrace, smul_eq_mul] at hInt
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)).trans hInt

#print axioms integral_inner_drift_mul_gradient_eq_neg

end PLaplaceGenus.Wolff
