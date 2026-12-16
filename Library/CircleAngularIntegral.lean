import Proof.CircleWinding
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Complex Filter Set MeasureTheory unitInterval
open scoped Topology

namespace PLaplaceGenus

/-- The derivative of a smooth path on the unit circle is its angular
speed times the positively oriented unit tangent. -/
theorem unitCircle_deriv_eq_angularRate_of_eventually {f : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hu : ∀ᶠ x in 𝓝 t, ‖f x‖ = 1) :
    deriv f t = ((star (f t) * deriv f t).im : ℂ) * Complex.I * f t := by
  let v := deriv f t
  have hre : HasDerivAt (fun x => (f x).re) v.re t := by
    have h := Complex.reCLM.hasFDerivAt.comp t hf.hasDerivAt.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, Function.comp_def, v, Complex.reCLM_apply, Complex.imCLM_apply] using h.hasDerivAt
  have him : HasDerivAt (fun x => (f x).im) v.im t := by
    have h := Complex.imCLM.hasFDerivAt.comp t hf.hasDerivAt.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, Function.comp_def, v, Complex.reCLM_apply, Complex.imCLM_apply] using h.hasDerivAt
  have hs : (fun x => (f x).re * (f x).re + (f x).im * (f x).im) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [hu] with x hx
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hx, one_pow]
  have horth₀ := (hre.mul hre).add (him.mul him)
  change HasDerivAt (fun x => (f x).re * (f x).re + (f x).im * (f x).im) _ t at horth₀
  have hconst := horth₀.congr_of_eventuallyEq hs.symm
  have horth : (f t).re * v.re + (f t).im * v.im = 0 := by
    have h := hconst.unique (hasDerivAt_const t (1 : ℝ))
    linarith
  have hstar : (star (f t) * v).re = 0 := by
    simpa only [mul_re, star_def, conj_re, conj_im, neg_mul, sub_neg_eq_add] using horth
  have hreal : star (f t) * v = ((star (f t) * v).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa using hstar
    · simp
  have he : f t * star (f t) = 1 := by
    rw [mul_comm, star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu.self_of_nhds, one_pow, ofReal_one]
  change v = _ * f t
  rw [mul_comm _ (f t), show deriv f t = v from rfl, ← hreal, ← mul_assoc, he, one_mul]

theorem unitCircle_deriv_eq_angularRate {f : ℝ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hu : ∀ x, ‖f x‖ = 1) :
    deriv f t = ((star (f t) * deriv f t).im : ℂ) * Complex.I * f t :=
  unitCircle_deriv_eq_angularRate_of_eventually hf (Eventually.of_forall hu)

/-- For a continuously differentiable circle loop, winding is the
integral of its angular speed divided by the full-turn angle. -/
theorem circleWinding_eq_integral_angularRate
    (F : ℝ → Circle) (hF : ContDiff ℝ 1 (fun t => (F t : ℂ)))
    {z : Circle} (γ : Path z z)
    (hγ : ∀ t : I, γ t = F t) :
    (circleWinding γ : ℝ) =
      (∫ t in (0 : ℝ)..1, (star (F t : ℂ) * deriv (fun x => (F x : ℂ)) t).im) /
        (2 * Real.pi) := by
  let f (t : ℝ) : ℂ := F t
  let ω (t : ℝ) : ℝ := (star (f t) * deriv f t).im
  have hf : ContDiff ℝ 1 f := hF
  have hω : Continuous ω :=
    Complex.continuous_im.comp (hf.continuous.star.mul (hf.continuous_deriv le_rfl))
  let θ (x : ℝ) := ∫ t in (0 : ℝ)..x, ω t
  have hd (x : ℝ) : HasDerivAt θ (ω x) x :=
    intervalIntegral.integral_hasDerivAt_right (hω.intervalIntegrable 0 x)
      hω.aestronglyMeasurable.stronglyMeasurableAtFilter hω.continuousAt
  let e (x : ℝ) : ℂ := Complex.exp ((-θ x : ℝ) * Complex.I)
  have hphase (x : ℝ) : HasDerivAt e (e x * (- (ω x : ℂ) * Complex.I)) x := by
    have hl : HasDerivAt (fun t : ℝ => ((-θ t : ℝ) : ℂ) * Complex.I)
        (-(ω x : ℂ) * Complex.I) x := by
      simpa only [Complex.ofReal_neg, Pi.neg_apply] using ((hd x).neg.ofReal_comp.mul_const Complex.I)
    have he := (((Complex.hasDerivAt_exp (((-θ x : ℝ) : ℂ) * Complex.I)).hasFDerivAt).restrictScalars ℝ)
    have hp := (he.comp x hl.hasFDerivAt).hasDerivAt
    simpa only [e, Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, smul_eq_mul, mul_comm] using hp
  let Q (x : ℝ) := e x * f x
  have hQ (x : ℝ) : HasDerivAt Q 0 x := by
    have hfx := (hf.differentiable one_ne_zero x).hasDerivAt
    have h := (hphase x).mul hfx
    rw [unitCircle_deriv_eq_angularRate (hf.differentiable one_ne_zero x) (fun y => (F y).norm_coe)] at h
    have heq : (e x * (-(ω x : ℂ) * Complex.I)) * f x + e x * ((ω x : ℂ) * Complex.I * f x) = 0 := by
      ring
    exact heq ▸ h
  have hconst (x : ℝ) : Q x = Q 0 :=
    is_const_of_fderiv_eq_zero (fun y => (hQ y).differentiableAt)
      (fun y => by rw [(hQ y).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_zero]) x 0
  obtain ⟨a, ha⟩ := Circle.exp_surjective (F 0)
  have hrepresentation (x : ℝ) : Circle.exp (θ x + a) = F x := by
    apply Subtype.ext
    have h0 : e 0 = 1 := by simp [e, θ]
    have he : Complex.exp ((θ x : ℂ) * Complex.I) * e x = 1 := by
      simp only [e, ofReal_neg, neg_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hfx : f x = Complex.exp ((θ x : ℂ) * Complex.I) * f 0 := by
      have h := congrArg (fun v : ℂ => Complex.exp ((θ x : ℂ) * Complex.I) * v) (hconst x)
      simpa only [Q, ← mul_assoc, he, h0, one_mul, mul_one] using h
    rw [Circle.exp_add, Circle.coe_mul, ha, Circle.coe_exp]
    exact hfx.symm
  have hθ : Continuous θ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  let lift' : C(I, ℝ) := ⟨fun t => θ t + a, (hθ.comp continuous_subtype_val).add continuous_const⟩
  have hlift : Circle.exp ∘ lift' = γ := funext fun t => (hrepresentation t).trans (hγ t).symm
  rw [circleWinding_eq_increment γ lift' hlift]
  change (θ 1 + a - (θ 0 + a)) / (2 * Real.pi) = θ 1 / (2 * Real.pi)
  rw [show θ 0 = 0 by simp [θ], zero_add, add_sub_cancel_right]

#print axioms unitCircle_deriv_eq_angularRate
#print axioms circleWinding_eq_integral_angularRate

end PLaplaceGenus
