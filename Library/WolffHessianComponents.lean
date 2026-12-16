import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

noncomputable section

open ContinuousLinearMap MeasureTheory TauCeti TopologicalSpace Filter
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

/-- An orthonormal-basis sum bounds the operator norm of a Hessian. -/
theorem norm_clm_le_sum_abs_components {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E) :
    ‖T‖ ≤ ∑ i, ∑ j, |⟪T (e i), e j⟫_ℝ| := by
  have hT (i : ι) : ‖T (e i)‖ ≤ ∑ j, |⟪T (e i), e j⟫_ℝ| := by
    nth_rw 1 [← e.sum_repr' (T (e i))]
    exact (norm_sum_le _ _).trans (by simp [norm_smul, e.norm_eq_one, real_inner_comm])
  refine opNorm_le_bound _ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) ?_
  intro x
  calc
    ‖T x‖ = ‖∑ i, ⟪e i, x⟫_ℝ • T (e i)‖ := by
      simp_rw [← map_smul]
      rw [← map_sum, e.sum_repr']
    _ ≤ ∑ i, |⟪e i, x⟫_ℝ| * ‖T (e i)‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le Finset.univ
        (fun i => ⟪e i, x⟫_ℝ • T (e i))
    _ ≤ ∑ i, ‖x‖ * (∑ j, |⟪T (e i), e j⟫_ℝ|) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (hT i) (norm_nonneg _) (norm_nonneg _)
      simpa only [e.norm_eq_one, one_mul] using abs_real_inner_le_norm (e i) x
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- Convert the checked weak derivatives of gradient components into the
canonical second-order Sobolev field, retaining a quantitative norm bound. -/
theorem exists_W2p_of_component_derivatives {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} (e : OrthonormalBasis ι ℝ E) (u : W1p μ Ω 2)
    (G : ι → ι → Lp ℝ 2 (μ.restrict Ω))
    (hG : ∀ i j, HasWeakLineDerivOn μ Ω (fun x => ⟪W1p.gradient u x, e j⟫_ℝ) (G i j) (e i)) :
    ∃ U : Wkp μ Ω 2 2, Wkp.lowerOrder 1 U = u ∧
      ‖Wkp.iteratedGradient 1 U‖ ≤ ∑ i, ∑ j, ‖G i j‖ := by
  classical
  obtain ⟨U, hU⟩ := W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn u e
    (fun i j => ⟨G i j, hG i j⟩)
  refine ⟨U, hU, ?_⟩
  let T := Wkp.iteratedGradient 1 U
  have hA (i j : ι) : (fun x => ⟪T x (e i), e j⟫_ℝ) =ᵐ[μ.restrict Ω] G i j := by
    have hD := ((Wkp.hasWeakFDerivOn_iteratedGradient 0 U).clm_comp
      (innerSL ℝ (e j))).hasWeakLineDerivOn (e i)
    have he : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 U) = W1p.gradient u := by
      rw [← Wkp.gradient_firstOrder_one, Wkp.firstOrder_one, hU]
    have hD' : HasWeakLineDerivOn μ Ω (fun x => ⟪W1p.gradient u x, e j⟫_ℝ)
        (fun x => ⟪T x (e i), e j⟫_ℝ) (e i) := by
      simpa only [he, T, ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm (e j)] using hD
    exact hD'.ae_eq (hG i j)
  have hAE : ∀ᵐ x ∂μ.restrict Ω, ∀ i j, ⟪T x (e i), e j⟫_ℝ = G i j x := by
    exact ae_all_iff.2 fun i => ae_all_iff.2 fun j => hA i j
  let q (i j : ι) (x : E) := ‖G i j x‖
  have hCmp : eLpNorm (T : E → E →L[ℝ] E) 2 (μ.restrict Ω) ≤
      eLpNorm (fun x => ∑ i, ∑ j, q i j x) 2 (μ.restrict Ω) := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable T) ?_
    filter_upwards [hAE] with x hx
    have h := norm_clm_le_sum_abs_components e (T x)
    simp_rw [hx] at h
    exact h.trans (le_abs_self _)
  have hSumᵢ (i : ι) : eLpNorm (fun x => ∑ j, q i j x) 2 (μ.restrict Ω) ≤
      ∑ j, ‖G i j‖ₑ := by
    have h := eLpNorm_sum_le (f := q i) (s := Finset.univ) (μ := μ.restrict Ω)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hq (j : ι) : eLpNorm (q i j) 2 (μ.restrict Ω) = ‖G i j‖ₑ := by
      rw [Lp.eNorm_def]
      exact eLpNorm_norm _ (Lp.aestronglyMeasurable _)
    rw [show (fun x => ∑ j, q i j x) = ∑ j, q i j by ext x; simp only [Finset.sum_apply]]
    exact h.trans_eq (Finset.sum_congr rfl fun j _ => hq j)
  have hSum : eLpNorm (fun x => ∑ i, ∑ j, q i j x) 2 (μ.restrict Ω) ≤
      ∑ i, ∑ j, ‖G i j‖ₑ := by
    let v (i : ι) (x : E) := ∑ j, q i j x
    have h := eLpNorm_sum_le (f := v) (s := Finset.univ) (μ := μ.restrict Ω)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [show (fun x => ∑ i, ∑ j, q i j x) = ∑ i, v i by ext x; simp only [Finset.sum_apply, v]]
    exact h.trans (Finset.sum_le_sum fun i _ => hSumᵢ i)
  have hFin : ∀ i : ι, (∑ j, ‖G i j‖ₑ) ≠ ⊤ :=
    fun i => (ENNReal.sum_lt_top.2 fun j _ => eNorm_ne_top.lt_top).ne
  have hR := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => hFin i) (hCmp.trans hSum)
  rw [← Lp.eNorm_def, toReal_eNorm, ENNReal.toReal_sum (fun i _ => hFin i)] at hR
  simpa only [ENNReal.toReal_sum (fun j _ => eNorm_ne_top), toReal_eNorm, T] using hR

#print axioms norm_clm_le_sum_abs_components
#print axioms exists_W2p_of_component_derivatives

end PLaplaceGenus.Wolff
