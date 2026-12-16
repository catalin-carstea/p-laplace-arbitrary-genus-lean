import BoundaryHalfPlaneTestedBounds

open MeasureTheory Set Filter Complex
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- The closed physical half-plane in the normal-first coordinate order. -/
def closedPhysicalHalfPlane : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1}

/-- Joint continuity up to the face of the inverse Fourier extension, under L¹
spectral data. -/
theorem continuousOn_halfPlaneExtension {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g) :
    ContinuousOn (fun q : ℝ × ℝ => halfPlaneExtension a b c g q.2 q.1)
      closedPhysicalHalfPlane := by
  let M := fun (q : ℝ × ℝ) (ξ : ℝ) =>
    Complex.exp (Complex.I * (ξ : ℂ) * (q.2 : ℂ)) *
      (Complex.exp (-halfPlaneDecay a b c ξ * (q.1 : ℂ)) * g ξ)
  let A : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)⁻¹
  intro q hq
  have hm (q : ℝ × ℝ) : AEStronglyMeasurable (M q) volume := by
    have hl : Measurable (halfPlaneDecay a b c) := by unfold halfPlaneDecay; fun_prop
    have h₁ : Measurable (fun ξ : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (q.2 : ℂ))) := by
      fun_prop
    have h₂ := Complex.continuous_exp.measurable.comp (hl.neg.mul_const (q.1 : ℂ))
    exact h₁.aestronglyMeasurable.mul (h₂.aestronglyMeasurable.mul hg.1)
  have hp (ξ : ℝ) : Continuous (fun q => M q ξ) := by unfold M; fun_prop
  have hbound (q' : ℝ × ℝ) (hq' : q' ∈ closedPhysicalHalfPlane) (ξ : ℝ) :
      ‖M q' ξ‖ ≤ ‖g ξ‖ := by
    have ht : 0 ≤ q'.1 := hq'
    have hE : ‖Complex.exp (-halfPlaneDecay a b c ξ * (q'.1 : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, halfPlaneDecay_re, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by unfold halfPlaneDetFactor; positivity)) ht
    have hS : ‖Complex.exp (Complex.I * (ξ : ℂ) * (q'.2 : ℂ))‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    simp only [M, norm_mul, hS, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hE
  have hI := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝[closedPhysicalHalfPlane] q) (F := M) (f := M q)
    (fun ξ => ‖g ξ‖) (Eventually.of_forall hm)
    (eventually_mem_nhdsWithin.mono fun q' hq' => Eventually.of_forall (hbound q' hq'))
    hg.norm (Eventually.of_forall fun ξ => (hp ξ).continuousAt.continuousWithinAt)
  change Tendsto (fun q' => A * ∫ ξ, M q' ξ) (𝓝[closedPhysicalHalfPlane] q)
    (𝓝 (A * ∫ ξ, M q ξ))
  exact hI.const_mul A

/-- Smooth cutoff followed by the physical potential remains continuous up to
the flat boundary. -/
theorem continuousOn_halfPlaneCutoffExtension {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g) (R : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => halfPlaneCutoffExtension a b c g R q.2 q.1)
      closedPhysicalHalfPlane :=
  (Complex.continuous_ofReal.comp (contDiff_halfPlaneCutoff R).continuous).continuousOn.mul
    (continuousOn_halfPlaneExtension hc hg)

/-- A continuous extension of the first derivative of the cutoff potential.
For the inward direction, this also defines its value at the face. -/
def halfPlaneCutoffDerivativeTrace (a b c : ℝ) (g : ℝ → ℂ) (R : ℝ) (tangent : Bool)
    (q : ℝ × ℝ) : ℂ :=
  let m := fun ξ : ℝ => if tangent then (Complex.I * (ξ : ℂ)) * g ξ
    else -halfPlaneDecay a b c ξ * g ξ
  (halfPlaneCutoffPartial R tangent q : ℂ) * halfPlaneExtension a b c g q.2 q.1 +
    (halfPlaneCutoff R q : ℂ) * halfPlaneExtension a b c m q.2 q.1

theorem continuousOn_halfPlaneCutoffDerivativeTrace {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (R : ℝ) (tangent : Bool) :
    ContinuousOn (halfPlaneCutoffDerivativeTrace a b c g R tangent) closedPhysicalHalfPlane := by
  have h1 := (Complex.continuous_ofReal.comp (continuous_halfPlaneCutoffPartial R tangent)).continuousOn
      |>.mul (continuousOn_halfPlaneExtension (a := a) (b := b) hc hg)
  have hm : Integrable (fun ξ : ℝ => if tangent then (Complex.I * (ξ : ℂ)) * g ξ
      else -halfPlaneDecay a b c ξ * g ξ) := by cases tangent; exact hgT; exact hgS
  have h2 := (Complex.continuous_ofReal.comp (contDiff_halfPlaneCutoff R).continuous).continuousOn
      |>.mul (continuousOn_halfPlaneExtension (a := a) (b := b) hc hm)
  exact h1.add h2

theorem halfPlaneCutoffDerivativeTrace_tangent_eq {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (R : ℝ) {q : ℝ × ℝ} (hq : q ∈ closedPhysicalHalfPlane) :
    halfPlaneCutoffDerivativeTrace a b c g R true q =
      deriv (fun S => halfPlaneCutoffExtension a b c g R S q.1) q.2 :=
  ((hasDerivAt_halfPlaneCutoffExtension_tangent hc hg hgS R q.2 hq).deriv).symm

theorem halfPlaneCutoffDerivativeTrace_inward_eq {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (R : ℝ) {q : ℝ × ℝ} (hq : 0 < q.1) :
    halfPlaneCutoffDerivativeTrace a b c g R false q =
      deriv (fun T => halfPlaneCutoffExtension a b c g R q.2 T) q.1 :=
  ((hasDerivAt_halfPlaneCutoffExtension_inward hc hg hgT R q.2 hq).deriv).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.continuousOn_halfPlaneExtension
#print axioms PLaplaceGenus.continuousOn_halfPlaneCutoffDerivativeTrace
