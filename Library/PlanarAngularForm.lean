import PlanarAnnulusStokes
import CircleAngularIntegral
noncomputable section
open Complex TauCeti
open scoped ContDiff
namespace PLaplaceGenus

private def realPartForm : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ 0 Complex.reCLM
private def imagPartForm : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ 0 Complex.imCLM

/-- The standard angular form `(x dy - y dx)/(x²+y²)`, defined also at zero. -/
def planarAngularForm (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
  (-z.im / Complex.normSq z) • realPartForm + (z.re / Complex.normSq z) • imagPartForm

theorem planarAngularForm_apply (z v : ℂ) :
    planarAngularForm z (fun _ => v) = (z.re * v.im - z.im * v.re) / Complex.normSq z := by
  simp [planarAngularForm, realPartForm, imagPartForm,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  ring

theorem planarAngularForm_contDiffAt {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ planarAngularForm z := by
  have hn : Complex.normSq z ≠ 0 := fun h => hz (Complex.normSq_eq_zero.mp h)
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hs : ContDiff ℝ ∞ Complex.normSq := by
    have he : (Complex.normSq : ℂ → ℝ) = fun x => x.re * x.re + x.im * x.im := by
      funext x
      exact Complex.normSq_apply x
    rw [he]
    exact (hr.mul hr).add (hi.mul hi)
  exact ((hi.contDiffAt.neg.div hs.contDiffAt hn).smul contDiffAt_const).add
    ((hr.contDiffAt.div hs.contDiffAt hn).smul contDiffAt_const)

/-- On the unit circle, the angular one-form evaluates to the angular rate. -/
theorem planarAngularForm_unit_apply (z : Circle) (v : ℂ) :
    planarAngularForm z (fun _ => v) = (star (z : ℂ) * v).im := by
  rw [planarAngularForm_apply]
  have hn : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, z.norm_coe]
    norm_num
  simp only [hn, div_one, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- A smooth unit-circle loop has winding equal to its angular one-form integral. -/
theorem circleWinding_eq_integral_planarAngularForm
    (F : ℝ → Circle) (hF : ContDiff ℝ 1 (fun t => (F t : ℂ)))
    {z : Circle} (γ : Path z z) (hγ : ∀ t : ↥unitInterval, γ t = F t) :
    (circleWinding γ : ℝ) =
      (∫ t in (0 : ℝ)..1, planarAngularForm (F t)
        (fun _ => deriv (fun x => (F x : ℂ)) t)) / (2 * Real.pi) := by
  rw [circleWinding_eq_integral_angularRate F hF γ hγ]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  exact (planarAngularForm_unit_apply (F t) _).symm

/-- The angular one-form is closed on the punctured plane. -/
theorem planarAngularForm_closed {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    extDeriv planarAngularForm z ![v, w] = 0 := by
  have hn : Complex.normSq z ≠ 0 := fun h => hz (Complex.normSq_eq_zero.mp h)
  have hr := (Complex.reCLM.hasFDerivAt (x := z))
  have hi := (Complex.imCLM.hasFDerivAt (x := z))
  have hs0 := (hr.mul hr).add (hi.mul hi)
  have he : (fun q : ℂ => Complex.normSq q) =
      (fun q => Complex.reCLM q * Complex.reCLM q + Complex.imCLM q * Complex.imCLM q) := by
    funext q
    exact Complex.normSq_apply q
  change HasFDerivAt (fun q : ℂ => Complex.reCLM q * Complex.reCLM q + Complex.imCLM q * Complex.imCLM q) _ z at hs0
  rw [← he] at hs0
  have hs := hs0
  have hsinv := (hasFDerivAt_inv hn).comp z hs
  have hv := ((hr.mul_const v.im).sub (hi.mul_const v.re)).mul hsinv
  have hw := ((hr.mul_const w.im).sub (hi.mul_const w.re)).mul hsinv
  change HasFDerivAt (fun q : ℂ => (q.re * v.im - q.im * v.re) * (Complex.normSq q)⁻¹) _ z at hv
  change HasFDerivAt (fun q : ℂ => (q.re * w.im - q.im * w.re) * (Complex.normSq q)⁻¹) _ z at hw
  have hev (u : ℂ) : (fun q => planarAngularForm q (fun _ => u)) =
      (fun q : ℂ => (q.re * u.im - q.im * u.re) * (Complex.normSq q)⁻¹) := by
    funext q
    simpa only [div_eq_mul_inv] using planarAngularForm_apply q u
  rw [extDeriv_apply_pair_of_differentiableAt ((planarAngularForm_contDiffAt hz).differentiableAt (by simp)),
    hev, hev, hw.fderiv, hv.fderiv]
  simp only [sub_apply, add_apply,
    smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, Pi.sub_apply,
    smul_eq_mul]
  field_simp
  rw [Complex.normSq_apply]
  ring

theorem planarAngularForm_extDeriv_eq_zero {z : ℂ} (hz : z ≠ 0) :
    extDeriv planarAngularForm z = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  simpa using planarAngularForm_closed hz (v 0) (v 1)

/-- Radial rescaling does not change the angular form along a curve. -/
theorem planarAngularForm_radial_invariant (z v : ℂ) (r dr : ℝ) (hz : z ≠ 0) (hr : r ≠ 0) :
    planarAngularForm ((r : ℂ) * z) (fun _ => (dr : ℂ) * z + (r : ℂ) * v) =
      planarAngularForm z (fun _ => v) := by
  rw [planarAngularForm_apply, planarAngularForm_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, Complex.normSq_apply]
  have hn : z.re * z.re + z.im * z.im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact fun h => hz (Complex.normSq_eq_zero.mp h)
  have hden : r * z.re * (r * z.re) + r * z.im * (r * z.im) = r^2 * (z.re*z.re + z.im*z.im) := by ring
  rw [hden]
  field_simp
  ring

/-- The angular integral of a nonzero curve agrees with the winding of its
unit normalization, when its positive radial factor is differentiable. -/
theorem circleWinding_eq_integral_radialCurve
    (c : ℝ → ℂ) (r : ℝ → ℝ) (F : ℝ → Circle)
    (hr : Differentiable ℝ r) (hr0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, r t ≠ 0)
    (hF : ContDiff ℝ 1 (fun t => (F t : ℂ)))
    (hc : ∀ t, c t = (r t : ℂ) * (F t : ℂ))
    {z : Circle} (γ : Path z z) (hγ : ∀ t : ↥unitInterval, γ t = F t) :
    (circleWinding γ : ℝ) =
      (∫ t in (0 : ℝ)..1, planarAngularForm (c t) (fun _ => deriv c t)) / (2 * Real.pi) := by
  rw [circleWinding_eq_integral_planarAngularForm F hF γ hγ]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have hd := ((hr t).hasDerivAt.ofReal_comp.mul (hF.differentiable (by simp) t).hasDerivAt)
  have hd' : HasDerivAt c
      (((deriv r t : ℝ) : ℂ) * (F t : ℂ) + (r t : ℂ) * deriv (fun u => (F u : ℂ)) t) t := by
    convert hd using 1
    funext u
    exact hc u
  have hn : (F t : ℂ) ≠ 0 := by
    intro h
    have hz := (F t).norm_coe
    rw [h, norm_zero] at hz
    norm_num at hz
  change planarAngularForm (F t) (fun _ => deriv (fun u => (F u : ℂ)) t) =
    planarAngularForm (c t) (fun _ => deriv c t)
  rw [hc t, hd'.deriv]
  exact (planarAngularForm_radial_invariant (F t) (deriv (fun u => (F u : ℂ)) t)
    (r t) (deriv r t) hn (hr0 t ht)).symm

/-- Reparametrizing a complex curve from `[-π,π]` to `[0,1]` preserves its
positively oriented angular circulation. -/
theorem planarAngularForm_integral_fullTurn_reparam
    (c : ℝ → ℂ) (hc : Differentiable ℝ c) :
    (∫ t in (0 : ℝ)..1, planarAngularForm (c ((2 * Real.pi) * t - Real.pi))
      (fun _ => deriv (fun u => c ((2 * Real.pi) * u - Real.pi)) t)) =
    ∫ t in -Real.pi..Real.pi, planarAngularForm (c t) (fun _ => deriv c t) := by
  let A : ℝ := 2 * Real.pi
  let g (t : ℝ) := planarAngularForm (c t) (fun _ => deriv c t)
  have hder (t : ℝ) : deriv (fun u => c (A * u - Real.pi)) t = A • deriv c (A*t-Real.pi) := by
    have hp : HasDerivAt (fun u : ℝ => A * u - Real.pi) A t := by
      simpa using ((hasDerivAt_id t).const_mul A).sub_const Real.pi
    have hh := (hc (A*t-Real.pi)).hasDerivAt.scomp t hp
    exact hh.deriv
  have hpoint (t : ℝ) : planarAngularForm (c (A*t-Real.pi))
      (fun _ => deriv (fun u => c (A*u-Real.pi)) t) = A * g (A*t-Real.pi) := by
    change planarAngularForm (c (A*t-Real.pi))
      (fun _ => deriv (fun u => c (A*u-Real.pi)) t) =
        A * planarAngularForm (c (A*t-Real.pi)) (fun _ => deriv c (A*t-Real.pi))
    rw [hder, planarAngularForm_apply, planarAngularForm_apply]
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  calc
    _ = ∫ t in (0 : ℝ)..1, A * g (A*t-Real.pi) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hpoint t
    _ = A * ∫ t in (0 : ℝ)..1, g (A*t-Real.pi) := by rw [intervalIntegral.integral_const_mul]
    _ = ∫ t in -Real.pi..Real.pi, g t := by
      have h := intervalIntegral.smul_integral_comp_mul_sub g A Real.pi (a := 0) (b := 1)
      have hp : 2 * Real.pi - Real.pi = Real.pi := by ring
      simpa only [smul_eq_mul, mul_zero, zero_sub, mul_one, A, hp] using h

/-- The counterclockwise angular circulation in the annulus Stokes theorem
is `2π` times the winding of the normalized local curve. -/
theorem circleWinding_eq_local_angular_circulation
    (c : ℝ → ℂ) (hc : Differentiable ℝ c) (r : ℝ → ℝ) (F : ℝ → Circle)
    (hr : Differentiable ℝ r) (hr0 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, r t ≠ 0)
    (hF : ContDiff ℝ 1 (fun t => (F t : ℂ)))
    (hpolar : ∀ t, c ((2 * Real.pi) * t - Real.pi) = (r t : ℂ) * (F t : ℂ))
    {z : Circle} (γ : Path z z) (hγ : ∀ t : ↥unitInterval, γ t = F t) :
    (∫ t in -Real.pi..Real.pi, planarAngularForm (c t) (fun _ => deriv c t)) =
      (2 * Real.pi) * (circleWinding γ : ℝ) := by
  have h := circleWinding_eq_integral_radialCurve (fun t => c ((2 * Real.pi) * t - Real.pi))
    r F hr hr0 hF hpolar γ hγ
  rw [planarAngularForm_integral_fullTurn_reparam c hc] at h
  simpa only [mul_comm] using ((eq_div_iff (by positivity : (2 * Real.pi) ≠ 0)).mp h).symm

#print axioms planarAngularForm_apply
#print axioms planarAngularForm_contDiffAt
#print axioms planarAngularForm_unit_apply
#print axioms circleWinding_eq_integral_planarAngularForm
#print axioms planarAngularForm_closed
#print axioms planarAngularForm_extDeriv_eq_zero
#print axioms planarAngularForm_radial_invariant
#print axioms circleWinding_eq_integral_radialCurve
#print axioms planarAngularForm_integral_fullTurn_reparam
#print axioms circleWinding_eq_local_angular_circulation
end PLaplaceGenus
