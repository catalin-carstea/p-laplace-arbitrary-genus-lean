import BeltramiDistortion
import ChartStrongWeakDivergence
import WeightedChartPFluxRegularity

open Complex Filter Set MeasureTheory
open scoped ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

/-- A primitive of the Jacobian of two real coordinate components. -/
def chartJacobianCurrent (f : E → ℂ) (x : E) : E :=
  WithLp.toLp 2 ![(f x).re * (fderiv ℝ f x (e 1)).im,
    - ((f x).re * (fderiv ℝ f x (e 0)).im)]

theorem contDiffOn_chartJacobianCurrent {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContDiffOn ℝ 2 f Ω) : ContDiffOn ℝ 1 (chartJacobianCurrent f) Ω := by
  have hR : ContDiffOn ℝ 1 (fun x => (f x).re) Ω :=
    Complex.reCLM.contDiff.comp_contDiffOn (hf.of_le (by norm_num))
  have hI (i : Fin 2) : ContDiffOn ℝ 1 (fun x => (fderiv ℝ f x (e i)).im) Ω :=
    Complex.imCLM.contDiff.comp_contDiffOn ((hf.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const)
  apply contDiffOn_piLp'
  intro i
  fin_cases i
  · exact hR.mul (hI 1)
  · exact (hR.mul (hI 0)).neg

theorem coordinateDivergence_chartJacobianCurrent {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContDiffOn ℝ 2 f Ω) {x : E} (hx : x ∈ Ω) :
    coordinateDivergence (chartJacobianCurrent f) x = beltramiChartComplexJacobian f x := by
  let u := fun x => (f x).re
  let v := fun x => (f x).im
  have hu : ContDiffOn ℝ 2 u Ω := Complex.reCLM.contDiff.comp_contDiffOn hf
  have hv : ContDiffOn ℝ 2 v Ω := Complex.imCLM.contDiff.comp_contDiffOn hf
  have read (q : E) (hq : q ∈ Ω) (i : Fin 2) : fderiv ℝ v q (e i) = (fderiv ℝ f q (e i)).im := by
    have hd := (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)
    have h := (Complex.imCLM.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] ℝ => L (e i)) h
  have readR (i : Fin 2) : fderiv ℝ u x (e i) = (fderiv ℝ f x (e i)).re := by
    have hd := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
    have h := (Complex.reCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] ℝ => L (e i)) h
  have hv_i (i : Fin 2) : DifferentiableAt ℝ (fun q => fderiv ℝ v q (e i)) x :=
    ((hv.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const
      |>.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have h0 : (fun q => chartJacobianCurrent f q 0) =ᶠ[𝓝 x] (fun q => u q * fderiv ℝ v q (e 1)) := by
    filter_upwards [hΩ.mem_nhds hx] with q hq
    change u q * (fderiv ℝ f q (e 1)).im = _
    rw [read q hq]
  have h1 : (fun q => chartJacobianCurrent f q 1) =ᶠ[𝓝 x] (fun q => -(u q * fderiv ℝ v q (e 0))) := by
    filter_upwards [hΩ.mem_nhds hx] with q hq
    change -(u q * (fderiv ℝ f q (e 0)).im) = _
    rw [read q hq]
  have hdu := (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hdd := ((hv.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num)) (e 0) (e 1)
  have hessian (i j : Fin 2) :
      fderiv ℝ (fun q => fderiv ℝ v q (e i)) x (e j) = fderiv ℝ (fderiv ℝ v) x (e j) (e i) := by
    have h := (((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt).comp x
      ((hv.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
        |>.contDiffAt (hΩ.mem_nhds hx) |>.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    exact congrArg (fun L : E →L[ℝ] ℝ => L (e j)) h
  rw [coordinateDivergence_eq_sum, Fin.sum_univ_two, h0.fderiv_eq, h1.fderiv_eq]
  rw [fderiv_fun_neg, fderiv_fun_mul hdu (hv_i 1), fderiv_fun_mul hdu (hv_i 0)]
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]
  rw [hessian, hessian, hdd, readR, readR, read x hx, read x hx]
  unfold beltramiChartComplexJacobian
  ring

/-- Compactly tested Jacobian integration by parts in the actual chart
orientation. -/
theorem setIntegral_mul_chartComplexJacobian {Ω : Set E} (hΩ : IsOpen Ω)
    {f : E → ℂ} (hf : ContDiffOn ℝ 2 f Ω) {φ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, φ x * beltramiChartComplexJacobian f x) =
      -(∫ x in Ω, fderiv ℝ φ x (chartJacobianCurrent f x)) := by
  have hJ := contDiffOn_chartJacobianCurrent hΩ hf
  have hc := continuousOn_coordinateDivergence_of_contDiffOn hΩ hJ
  have hd := hJ.differentiableOn one_ne_zero
  have hEq := setIntegral_fderiv_eq_neg_mul_of_coordinateDivergence hΩ hd hc
    (fun _ _ => rfl) hφ hφc hφs
  have hD : (∫ x in Ω, φ x * coordinateDivergence (chartJacobianCurrent f) x) =
      ∫ x in Ω, φ x * beltramiChartComplexJacobian f x := by
    apply setIntegral_congr_fun hΩ.measurableSet
    intro x hx
    change φ x * coordinateDivergence (chartJacobianCurrent f) x = φ x * beltramiChartComplexJacobian f x
    rw [coordinateDivergence_chartJacobianCurrent hΩ hf hx]
  rw [hD] at hEq
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.coordinateDivergence_chartJacobianCurrent
#print axioms PLaplaceGenus.setIntegral_mul_chartComplexJacobian
