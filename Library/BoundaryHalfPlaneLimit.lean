import BoundaryHalfPlaneStream
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open MeasureTheory Set Filter Complex
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- The physical half-plane extension has its prescribed inverse Fourier
trace, uniformly along the boundary when the spectral amplitude is integrable. -/
theorem halfPlaneExtension_tendstoUniformly_trace {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g) :
    TendstoUniformly (fun T S => halfPlaneExtension a b c g S T)
      (angularFourierIntegral g) (𝓝[Ioi 0] 0) := by
  let A : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹
  let e := fun (T ξ : ℝ) => Complex.exp (-halfPlaneDecay a b c ξ * (T : ℂ))
  let E := fun (T ξ : ℝ) => ‖e T ξ - 1‖ * ‖g ξ‖
  have he₀ (ξ : ℝ) : e 0 ξ = 1 := by simp [e]
  have he (T : ℝ) : Measurable (e T) := by
    have hl : Measurable (halfPlaneDecay a b c) := by unfold halfPlaneDecay; fun_prop
    exact Complex.continuous_exp.measurable.comp (hl.neg.mul_const _)
  have he_norm (ξ : ℝ) {T : ℝ} (hT : 0 ≤ T) : ‖e T ξ‖ ≤ 1 := by
    dsimp [e]
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, halfPlaneDecay_re, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by unfold halfPlaneDetFactor; positivity)) hT
  have he_bound (ξ : ℝ) {T : ℝ} (hT : 0 ≤ T) : ‖e T ξ - 1‖ ≤ 2 := calc
    _ ≤ ‖e T ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_one]; linarith [he_norm ξ hT]
  have hmeas (T : ℝ) : AEStronglyMeasurable (E T) volume :=
    (((he T).sub_const _).norm.aestronglyMeasurable).mul hg.norm.1
  have hEbound {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ) : ‖E T ξ‖ ≤ 2 * ‖g ξ‖ := by
    rw [Real.norm_of_nonneg (show 0 ≤ E T ξ from mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (he_bound ξ hT) (norm_nonneg _)
  have hmem : ∀ᶠ T : ℝ in 𝓝[Ioi 0] 0, T ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  have hI : Tendsto (fun T => ∫ ξ, E T ξ) (𝓝[Ioi 0] 0) (𝓝 0) := by
    have hlim : ∀ ξ : ℝ, Tendsto (fun T : ℝ => E T ξ) (𝓝[Ioi 0] 0) (𝓝 (E 0 ξ)) := by
      intro ξ
      have hcont : Continuous (fun T => E T ξ) := by unfold E e; fun_prop
      exact hcont.continuousAt.continuousWithinAt
    have hI := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[Ioi 0] (0 : ℝ)) (F := E) (f := E 0)
      (fun ξ => 2 * ‖g ξ‖) (Eventually.of_forall hmeas)
      (hmem.mono fun T hT => Eventually.of_forall (hEbound (le_of_lt hT)))
      (hg.norm.const_mul _) (Eventually.of_forall hlim)
    simpa only [E, he₀, sub_self, norm_zero, zero_mul, integral_zero] using hI
  have hI' : Tendsto (fun T => ‖A‖ * ∫ ξ, E T ξ) (𝓝[Ioi 0] 0) (𝓝 0) := by
    simpa only [mul_zero] using hI.const_mul ‖A‖
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hI'.eventually (gt_mem_nhds hε), hmem] with T hT hTpos
  intro S
  let k := fun ξ : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (S : ℂ))
  have hk : Measurable k := by unfold k; fun_prop
  have hk_norm (ξ : ℝ) : ‖k ξ‖ = 1 := by simp [k, Complex.norm_exp, Complex.mul_re]
  have hintK {f : ℝ → ℂ} (hf : Integrable f) : Integrable (fun ξ => k ξ * f ξ) :=
    hf.norm.mono' (hk.aestronglyMeasurable.mul hf.1)
      (Eventually.of_forall fun ξ => by simp only [Pi.mul_apply, norm_mul, hk_norm, one_mul, le_refl])
  have hTpos' : 0 ≤ T := le_of_lt hTpos
  have hmode := integrable_halfPlaneMode (a := a) (b := b) hc hg hTpos'
  have hintE : Integrable (E T) := (hg.norm.const_mul 2).mono' (hmeas T)
    (Eventually.of_forall (hEbound hTpos'))
  refine lt_of_le_of_lt ?_ hT
  rw [dist_comm, dist_eq_norm, halfPlaneExtension, angularFourierIntegral, angularFourierIntegral,
    ← mul_sub, norm_mul, ← integral_sub (hintK hmode) (hintK hg)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg A)
  apply norm_integral_le_of_norm_le hintE
  exact Eventually.of_forall fun ξ => by
    have heq : k ξ * halfPlaneMode a b c ξ (g ξ) T - k ξ * g ξ =
        k ξ * ((e T ξ - 1) * g ξ) := by simp only [halfPlaneMode, e, sub_mul, one_mul, mul_sub]
    rw [heq, norm_mul, norm_mul, hk_norm, one_mul]

/-- The normal component in outward orientation has the angular
`sqrt(det) |ξ|` trace, uniformly along the flat boundary. -/
theorem halfPlaneExtensionFlux_outward_tendstoUniformly {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ)) :
    TendstoUniformly (fun T S => -(halfPlaneExtensionFlux a b c g S T).2)
      (angularFourierIntegral (fun ξ => ((halfPlaneDetFactor a b c * |ξ| : ℝ) : ℂ) * g ξ))
      (𝓝[Ioi 0] 0) := by
  let f := fun ξ : ℝ => ((halfPlaneDetFactor a b c * |ξ| : ℝ) : ℂ) * g ξ
  have hf : Integrable f := by
    have hf₀ : Measurable (fun ξ : ℝ => ((halfPlaneDetFactor a b c * |ξ| : ℝ) : ℂ)) := by
      fun_prop
    have hfₘ : AEStronglyMeasurable f volume := hf₀.aestronglyMeasurable.mul hg.1
    refine (hgS.norm.const_mul (halfPlaneDetFactor a b c)).mono' hfₘ
      (Eventually.of_forall fun ξ => ?_)
    have hd : 0 ≤ halfPlaneDetFactor a b c := Real.sqrt_nonneg _
    simp only [f, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_abs, one_mul]
    rw [abs_of_nonneg hd, mul_assoc]
  have hu := halfPlaneExtension_tendstoUniformly_trace (a := a) (b := b) hc hf
  rw [Metric.tendstoUniformly_iff] at hu ⊢
  intro ε hε
  filter_upwards [hu ε hε, eventually_mem_nhdsWithin] with T hT hpos
  intro S
  rw [halfPlaneExtensionFlux_outward hc hg hgS hgT S hpos]
  exact hT S

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlaneExtension_tendstoUniformly_trace
#print axioms PLaplaceGenus.halfPlaneExtensionFlux_outward_tendstoUniformly
