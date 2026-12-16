import WeakHessianDirichletIntegrationByParts
import L2PointwiseProductEstimate
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal Distributions ContDiff Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_sq_cutoff_exact {η : E → ℝ} (hη : ContDiff ℝ (∞ : ℕ∞ω) η) (x : E) :
    ∇ (fun y => (η y)^2) x = (2 * η x) • ∇ η x := by
  have hx := ((hη.differentiable (by simp)) x).hasFDerivAt.pow 2
  simp only [gradient, hx.fderiv, Nat.reduceSub, pow_one, two_nsmul, ← two_mul, map_smul]

set_option maxHeartbeats 6500000 in
/-- One integration by parts controls the weighted gradient of a
Dirichlet remainder in terms of the Hessian trace of its squared cutoff. -/
theorem weighted_gradient_norm_sq_le
    (v : W1p μ Ω 2) (hv : v ∈ w1p0Submodule μ Ω 2)
    (w : Wkp μ Ω 2 2) {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hw : (Wkp.value 2 w : E → ℝ) =ᵐ[μ.restrict (Ω : Set E)] fun x => η x ^ 2 * W1p.value v x)
    {B : ℝ} (hB : 0 ≤ B) (hgrad : ∀ x, ‖∇ η x‖ ≤ B) :
    let ν := μ.restrict (Ω : Set E)
    let G := (eLpNorm (fun x => η x • W1p.gradient v x) 2 ν).toReal
    let T := (eLpNorm (fun x => traceCLM ℝ E (Wkp.iteratedGradient 1 w x)) 2 ν).toReal
    G ^ 2 ≤ ‖W1p.value v‖ * T + 2 * B * ‖W1p.value v‖ * G := by
  intro ν G T
  let g := (W1p.gradient v : E → E)
  let f := (W1p.value v : E → ℝ)
  let a := fun x => η x • g x
  let t := fun x => traceCLM ℝ E (Wkp.iteratedGradient 1 w x)
  let z := fun x => η x ^ 2
  have hz : ContDiff ℝ ∞ z := hη.pow 2
  have hzc : HasCompactSupport z := hηc.of_isClosed_subset isClosed_closure
    (closure_mono fun x hx he => hx (by simp [z, he]))
  obtain ⟨M, hM, hzM, hgzM⟩ :=
    ((hz.of_le (by simp) : ContDiff ℝ 1 z).exists_abs_le_and_norm_gradient_le hzc)
  let v₁ := W1p.contDiffSMul z hz hM (fun x _ => hzM x) (fun x _ => hgzM x) v
  have hw₁ : Wkp.firstOrder 1 w = v₁ := by
    apply W1p.ext_value
    apply Lp.ext
    rw [Wkp.value_firstOrder]
    have h : (W1p.value v₁ : E → ℝ) =ᵐ[ν] fun x => z x * f x := by
      filter_upwards [W1p.value_contDiffSMul_ae hz hM (fun x _ => hzM x)
        (fun x _ => hgzM x) v] with x hx
      exact hx
    exact hw.trans h.symm
  have hgv₁ := W1p.gradient_contDiffSMul_ae hz hM (fun x _ => hzM x) (fun x _ => hgzM x) v
  have hae : (W1p.gradient (Wkp.firstOrder 1 w) : E → E) =ᵐ[ν] fun x =>
      η x ^ 2 • g x + f x • ((2 * η x) • ∇ η x) := by
    rw [hw₁]
    filter_upwards [hgv₁] with x hx
    rw [show W1p.gradient v₁ x = z x • g x + f x • ∇ z x from hx, gradient_sq_cutoff_exact hη]
  have he := integral_gradient_inner_eq_neg_weakHessian_trace w v hv
  change (∫ x, ⟪g x, W1p.gradient (Wkp.firstOrder 1 w) x⟫_ℝ ∂ν) = -(∫ x, f x * t x ∂ν) at he
  let R := fun x => 2 * f x * ⟪a x, ∇ η x⟫_ℝ
  have hInner : (fun x => ⟪g x, W1p.gradient (Wkp.firstOrder 1 w) x⟫_ℝ) =ᵐ[ν]
      fun x => ‖a x‖ ^ 2 + R x := by
    filter_upwards [hae] with x hx
    rw [hx, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [R, a, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [integral_congr_ae hInner] at he
  have hT : MemLp t 2 ν := (traceCLM ℝ E).comp_memLp' (Lp.memLp (Wkp.iteratedGradient 1 w))
  have hF : MemLp f 2 ν := Lp.memLp _
  have hG : MemLp g 2 ν := Lp.memLp _
  obtain ⟨C, hC, hηC, _⟩ :=
    ((hη.of_le (by simp) : ContDiff ℝ 1 η).exists_abs_le_and_norm_gradient_le hηc)
  have hA : MemLp a 2 ν := by
    refine hG.of_le_mul (c := C) ((hη.continuous.aestronglyMeasurable).smul hG.aestronglyMeasurable) ?_
    filter_upwards [] with x
    change ‖η x • g x‖ ≤ C * ‖g x‖
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hηC x) (norm_nonneg _)
  have hRle (x : E) : ‖R x‖ ≤ (2 * B) * (‖f x‖ * ‖a x‖) := by
    dsimp only [R]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ ≤ (2 * ‖f x‖) * (‖a x‖ * ‖∇ η x‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
      _ ≤ (2 * ‖f x‖) * (‖a x‖ * B) := by gcongr; exact hgrad x
      _ = _ := by ring
  have hGradContinuous : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hη.continuous_fderiv (by simp))
  have hRm : AEStronglyMeasurable R ν :=
    ((hF.aestronglyMeasurable.const_smul (2 : ℝ)).mul
      (hA.aestronglyMeasurable.inner hGradContinuous.aestronglyMeasurable))
  have hProd := (hF.norm.integrable_mul hA.norm).const_mul (2 * B)
  have hR : Integrable R ν := hProd.mono' hRm (Eventually.of_forall hRle)
  have hAint : Integrable (fun x => ‖a x‖ ^ 2) ν := hA.integrable_norm_pow (by simp)
  rw [integral_add hAint hR] at he
  have hSq : (∫ x, ‖a x‖ ^ 2 ∂ν) = G ^ 2 := by
    let w₂ := hA.toLp a
    have hEq : ‖w₂‖ ^ 2 = ∫ x, ‖a x‖ ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hA.coeFn_toLp] with x hx
      rw [show w₂ x = a x from hx, real_inner_self_eq_norm_sq]
    have hN : ‖w₂‖ = G := Lp.norm_toLp _ _
    exact hEq.symm.trans (congrArg (fun r : ℝ => r ^ 2) hN)
  have hI₀ : -(∫ x, f x * t x ∂ν) ≤ ‖W1p.value v‖ * T := by
    have h := integral_norm_mul_le_L2 hF hT
    rw [← Lp.norm_def] at h
    have hInt : |∫ x, f x * t x ∂ν| ≤ ∫ x, ‖f x‖ * ‖t x‖ ∂ν := by
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x => f x * t x) (μ := ν)
    exact (neg_le_abs _).trans (hInt.trans h)
  have hI₁ : -(∫ x, R x ∂ν) ≤ 2 * B * ‖W1p.value v‖ * G := by
    have h := integral_norm_mul_le_L2 hF hA
    rw [← Lp.norm_def] at h
    have hn := integral_mono_ae hR.norm hProd (Eventually.of_forall hRle)
    rw [integral_const_mul] at hn
    have h' : (2 * B) * ∫ x, ‖f x‖ * ‖a x‖ ∂ν ≤ 2 * B * ‖W1p.value v‖ * G := by
      calc
        _ ≤ (2 * B) * (‖W1p.value v‖ * G) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    exact (neg_le_abs _).trans ((norm_integral_le_integral_norm _).trans (hn.trans h'))
  linarith only [he, hSq, hI₀, hI₁]

end PLaplaceGenus

#print axioms PLaplaceGenus.weighted_gradient_norm_sq_le
