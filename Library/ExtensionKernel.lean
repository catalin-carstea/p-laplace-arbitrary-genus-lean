import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Function MeasureTheory Set

namespace PLaplaceGenus

private noncomputable def extensionBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- A smooth unit-mass kernel supported strictly between the endpoints. -/
noncomputable def boundaryExtensionKernel : ℝ → ℝ := extensionBump.normed volume

theorem boundaryExtensionKernel_nonneg (s : ℝ) : 0 ≤ boundaryExtensionKernel s :=
  extensionBump.nonneg_normed s

theorem boundaryExtensionKernel_contDiff {n : ℕ∞} : ContDiff ℝ n boundaryExtensionKernel :=
  extensionBump.contDiff_normed

theorem boundaryExtensionKernel_tsupport :
    tsupport boundaryExtensionKernel ⊆ Ioo (0 : ℝ) 1 := by
  unfold boundaryExtensionKernel
  rw [extensionBump.tsupport_normed_eq]
  intro s hs
  change dist s (1 / 2 : ℝ) ≤ 1 / 4 at hs
  rw [Real.dist_eq, abs_le] at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

theorem boundaryExtensionKernel_integral :
    (∫ s in Ioo (0 : ℝ) 1, boundaryExtensionKernel s) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact extensionBump.integral_normed
  · exact fun s hs => image_eq_zero_of_notMem_tsupport (fun h => hs (boundaryExtensionKernel_tsupport h))

private theorem setIntegral_deriv_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Ioo (0 : ℝ) 1) :
    (∫ s in Ioo (0 : ℝ) 1, deriv g s) = 0 := by
  have h0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => lt_irrefl _ (hs h).1)
  have h1 : g 1 = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => lt_irrefl _ (hs h).2)
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_deriv_eq_sub (fun s _ => hg.differentiable one_ne_zero s)
      (hg.continuous_deriv_one.intervalIntegrable _ _), h0, h1, sub_self]

/-- The kernel in the tangential derivative annihilates constant data. -/
theorem boundaryExtensionKernel_integral_deriv :
    (∫ s in Ioo (0 : ℝ) 1, deriv boundaryExtensionKernel s) = 0 :=
  setIntegral_deriv_eq_zero boundaryExtensionKernel_contDiff boundaryExtensionKernel_tsupport

/-- The kernel in the height derivative also annihilates constant data. -/
theorem boundaryExtensionKernel_integral_height :
    (∫ s in Ioo (0 : ℝ) 1, boundaryExtensionKernel s + s * deriv boundaryExtensionKernel s) = 0 := by
  have hs : tsupport (fun s => s * boundaryExtensionKernel s) ⊆ Ioo (0 : ℝ) 1 :=
    (closure_mono (support_mul_subset_right (f := id) (g := boundaryExtensionKernel))).trans
      boundaryExtensionKernel_tsupport
  have hderiv (s : ℝ) : deriv (fun z => z * boundaryExtensionKernel z) s =
      boundaryExtensionKernel s + s * deriv boundaryExtensionKernel s := by
    change deriv (id * boundaryExtensionKernel) s = _
    simpa using ((hasDerivAt_id s).mul
      ((boundaryExtensionKernel_contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt).deriv
  simp_rw [← hderiv]
  exact setIntegral_deriv_eq_zero (contDiff_id.mul boundaryExtensionKernel_contDiff) hs

/-- Boundary data averaged at positive height using the normalized kernel. -/
noncomputable def boundaryMollify (f : ℝ → ℝ) (t y : ℝ) : ℝ :=
  ∫ s in Ioo (0 : ℝ) 1, boundaryExtensionKernel s * f (y + t * s)

/-- Change variables from a unit-scale kernel to its translate and dilation. -/
theorem kernel_affine_integral (k f : ℝ → ℝ) (hk : tsupport k ⊆ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ s in Ioo (0 : ℝ) 1, k s * f (y + t * s)) =
      ∫ x : ℝ, t⁻¹ * k ((x - y) / t) * f x := by
  let K : ℝ → ℝ := fun x => t⁻¹ * k ((x - y) / t) * f x
  have hcut (x : ℝ) (hx : x ∉ Ioo y (y + t)) : K x = 0 := by
    have hk' : k ((x - y) / t) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have h' := hk h
      exact hx ⟨by linarith [(lt_div_iff₀ ht).1 h'.1],
        by linarith [(div_lt_iff₀ ht).1 h'.2]⟩
    simp [K, hk']
  have hcomp (s : ℝ) : t * K (y + t * s) = k s * f (y + t * s) := by
    have hs : (y + t * s - y) / t = s := by field_simp; ring
    dsimp [K]
    rw [hs]
    simp [← mul_assoc, ht.ne']
  change _ = ∫ x : ℝ, K x
  conv_rhs =>
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcut, restrict_Ioo_eq_restrict_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : y ≤ y + t)]
  calc
    _ = (∫ s in (0 : ℝ)..1, t * K (y + t * s)) := by
      simp only [hcomp, intervalIntegral.integral_of_le zero_le_one,
        restrict_Ioo_eq_restrict_Ioc]
    _ = t * (∫ s in (0 : ℝ)..1, K (y + t * s)) := intervalIntegral.integral_const_mul _ _
    _ = _ := by
      simpa only [mul_zero, mul_one, add_zero] using
        (intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := 1) (f := K) t y)

/-- At positive height the average is a moving and dilating kernel against
fixed boundary data. This form differentiates without differentiating the data. -/
theorem boundaryMollify_eq_integral (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    boundaryMollify f t y =
      ∫ x : ℝ, t⁻¹ * boundaryExtensionKernel ((x - y) / t) * f x :=
  kernel_affine_integral boundaryExtensionKernel f boundaryExtensionKernel_tsupport ht y

theorem hasDerivAt_boundaryKernel_tangential (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun w => t⁻¹ * boundaryExtensionKernel ((x - w) / t))
      (-(t ^ 2)⁻¹ * deriv boundaryExtensionKernel ((x - y) / t)) y := by
  have hi := ((hasDerivAt_id y).const_sub x).div_const t
  have hk := (boundaryExtensionKernel_contDiff (n := 1)).differentiable one_ne_zero
    ((x - y) / t)
  have h := (hk.hasDerivAt.comp y hi).const_mul t⁻¹
  convert h using 1 <;> try rfl
  field_simp [ht.ne']

theorem hasDerivAt_boundaryKernel_height (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun w => w⁻¹ * boundaryExtensionKernel ((x - y) / w))
      (-(t ^ 2)⁻¹ * (boundaryExtensionKernel ((x - y) / t) +
        (x - y) / t * deriv boundaryExtensionKernel ((x - y) / t))) t := by
  have hi := (hasDerivAt_inv ht.ne').const_mul (x - y)
  have hk := (boundaryExtensionKernel_contDiff (n := 1)).differentiable one_ne_zero
    ((x - y) * t⁻¹)
  have h := (hasDerivAt_inv ht.ne').mul (hk.hasDerivAt.comp t hi)
  simp only [← div_eq_mul_inv] at h
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply]
  field_simp [ht.ne']
  ring

end PLaplaceGenus
