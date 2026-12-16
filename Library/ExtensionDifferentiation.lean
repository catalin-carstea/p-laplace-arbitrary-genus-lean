import ExtensionKernel
import FractionalExtensionEstimate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Function MeasureTheory Set Filter
open scoped Topology ENNReal

namespace PLaplaceGenus

/-- Differentiation of a parameter-dependent kernel against locally
integrable data, with a common compact interval containing the supports. -/
private theorem hasDerivAt_integral_mul_of_compact
    {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {a b c d z : ℝ} (hz : z ∈ Ioo a b) {K D : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (Icc a b ×ˢ Icc c d))
    (hD : ContinuousOn D (Icc a b ×ˢ Icc c d))
    (hderiv : ∀ w ∈ Ioo a b, ∀ x ∈ Icc c d, HasDerivAt (fun u => K (u, x)) (D (w, x)) w)
    (hzero : ∀ w ∈ Ioo a b, ∀ x ∉ Icc c d, K (w, x) = 0 ∧ D (w, x) = 0) :
    HasDerivAt (fun w => ∫ x, K (w, x) * f x) (∫ x, D (z, x) * f x) z := by
  let ν : Measure ℝ := volume.restrict (Icc c d)
  have hfi : IntegrableOn f (Icc c d) volume := hf.integrableOn_isCompact isCompact_Icc
  have hs : Ioo a b ∈ 𝓝 z := isOpen_Ioo.mem_nhds hz
  have hslice {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc c d))
      {w : ℝ} (hw : w ∈ Ioo a b) : ContinuousOn (fun x => F (w, x)) (Icc c d) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨Ioo_subset_Icc_self hw, hx⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hD
  have hbound : ∀ᵐ x ∂ν, ∀ w ∈ Ioo a b, ‖D (w, x) * f x‖ ≤ C * ‖f x‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc c d) measurableSet_Icc] with x hx
    intro w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (w, x) ⟨Ioo_subset_Icc_self hw, hx⟩) (norm_nonneg _)
  have hlocal : HasDerivAt (fun w => ∫ x, K (w, x) * f x ∂ν)
      (∫ x, D (z, x) * f x ∂ν) z := by
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w x => K (w, x) * f x)
      (F' := fun w x => D (w, x) * f x) hs ?_ ?_ ?_ hbound (hfi.norm.const_mul C) ?_).2
    · filter_upwards [hs] with w hw
      exact ((hslice hK hw).aestronglyMeasurable measurableSet_Icc).mul hfi.aestronglyMeasurable
    · exact IntegrableOn.continuousOn_mul (hslice hK hz) hfi isCompact_Icc
    · exact ((hslice hD hz).aestronglyMeasurable measurableSet_Icc).mul hfi.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Icc c d) measurableSet_Icc] with x hx
      exact fun w hw => (hderiv w hw x hx).mul_const (f x)
  have heq (w : ℝ) (hw : w ∈ Ioo a b) :
      (∫ x, K (w, x) * f x ∂ν) = ∫ x, K (w, x) * f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [(hzero w hw x hx).1, zero_mul]
  have hD_eq : (∫ x, D (z, x) * f x ∂ν) = ∫ x, D (z, x) * f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [(hzero z hz x hx).2, zero_mul]
  rw [hD_eq] at hlocal
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hs] with w hw
  exact (heq w hw).symm

private theorem eq_zero_outside_affine_interval {k : ℝ → ℝ} (hk : tsupport k ⊆ Ioo (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) {x y a b : ℝ} (ha : a ≤ y) (hb : y + t ≤ b) (hx : x ∉ Icc a b) :
    k ((x - y) / t) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hs := hk h
  have hleft := (lt_div_iff₀ ht).1 hs.1
  have hright := (div_lt_iff₀ ht).1 hs.2
  exact hx ⟨by linarith, by linarith⟩

private theorem tsupport_boundaryExtensionKernel_deriv :
    tsupport (deriv boundaryExtensionKernel) ⊆ Ioo (0 : ℝ) 1 :=
  tsupport_deriv_subset.trans boundaryExtensionKernel_tsupport

private theorem continuous_boundaryExtensionKernel_height :
    Continuous (fun s => boundaryExtensionKernel s + s * deriv boundaryExtensionKernel s) :=
  (boundaryExtensionKernel_contDiff (n := 1)).continuous.add
    (continuous_id.mul (boundaryExtensionKernel_contDiff (n := 1)).continuous_deriv_one)

private theorem tsupport_boundaryExtensionKernel_height :
    tsupport (fun s => boundaryExtensionKernel s + s * deriv boundaryExtensionKernel s) ⊆
      Ioo (0 : ℝ) 1 := by
  have hmul : tsupport (fun s => s * deriv boundaryExtensionKernel s) ⊆ Ioo (0 : ℝ) 1 :=
    (closure_mono (support_mul_subset_right (f := id) (g := deriv boundaryExtensionKernel))).trans
      tsupport_boundaryExtensionKernel_deriv
  apply (tsupport_add (f := boundaryExtensionKernel)
    (g := fun s => s * deriv boundaryExtensionKernel s)).trans
  exact union_subset boundaryExtensionKernel_tsupport hmul

private theorem integrableOn_unit_mul_affine {k f : ℝ → ℝ} (hk : Continuous k)
    (hf : LocallyIntegrable f volume) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    IntegrableOn (fun s => k s * f (y + t * s)) (Ioo (0 : ℝ) 1) := by
  have hfint : IntervalIntegrable f volume y (y + t) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
      (hf.integrableOn_isCompact isCompact_Icc)
  have hadd : IntervalIntegrable (fun z => f (y + z)) volume 0 t := by
    simpa using hfint.comp_add_left y
  have hmul : IntervalIntegrable (fun s => f (y + t * s)) volume 0 1 := by
    simpa [ht.ne'] using hadd.comp_mul_left (c := t)
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1
    (hmul.continuousOn_mul hk.continuousOn)).mono_set Ioo_subset_Icc_self

theorem boundaryMollify_add {f g : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    boundaryMollify (f + g) t y = boundaryMollify f t y + boundaryMollify g t y := by
  have hρ := (boundaryExtensionKernel_contDiff (n := 1)).continuous
  simp only [boundaryMollify, Pi.add_apply, mul_add]
  exact integral_add (integrableOn_unit_mul_affine hρ hf ht y)
    (integrableOn_unit_mul_affine hρ hg ht y)

theorem boundaryMollify_smul (c : ℝ) (f : ℝ → ℝ) (t y : ℝ) :
    boundaryMollify (c • f) t y = c * boundaryMollify f t y := by
  calc
    _ = ∫ s in Ioo (0 : ℝ) 1, c * (boundaryExtensionKernel s * f (y + t * s)) := by
      unfold boundaryMollify
      apply integral_congr_ae
      exact Eventually.of_forall fun s => by simp [mul_left_comm]
    _ = _ := integral_const_mul _ _

theorem boundaryMollify_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) {t : ℝ} (ht : 0 < t)
    (y : ℝ) : boundaryMollify f t y = boundaryMollify g t y := by
  rw [boundaryMollify_eq_integral f ht, boundaryMollify_eq_integral g ht]
  apply integral_congr_ae
  filter_upwards [h] with s hs
  rw [hs]

private theorem integrableOn_unit_kernel_difference {k f : ℝ → ℝ} (hk : Continuous k)
    (hf : LocallyIntegrable f volume) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    IntegrableOn (fun s => k s * ((f (y + t * s) - f y) / t)) (Ioo (0 : ℝ) 1) := by
  have hi := (integrableOn_unit_mul_affine hk hf ht y).sub
    ((hk.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self |>.mul_const (f y))
  simpa only [IntegrableOn, Pi.sub_apply, mul_sub, ← mul_div_assoc] using hi.div_const t

private theorem kernel_cancel_integral {k f : ℝ → ℝ} (hk : tsupport k ⊆ Ioo (0 : ℝ) 1)
    (hkc : Continuous k) (hf : LocallyIntegrable f volume)
    {t : ℝ} (ht : 0 < t) (y : ℝ)
    (hzero : (∫ s in Ioo (0 : ℝ) 1, k s) = 0) :
    (∫ x : ℝ, -(t ^ 2)⁻¹ * k ((x - y) / t) * f x) =
      - ∫ s in Ioo (0 : ℝ) 1, k s * ((f (y + t * s) - f y) / t) := by
  have hki : IntegrableOn k (Ioo (0 : ℝ) 1) := hkc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hfi := integrableOn_unit_mul_affine hkc hf ht y
  have hdiv : (fun s : ℝ => k s * ((f (y + t * s) - f y) / t)) =
      fun s => t⁻¹ * (k s * f (y + t * s) - k s * f y) := by
    funext s
    simp only [div_eq_mul_inv]
    ring
  have hl : (fun x : ℝ => -(t ^ 2)⁻¹ * k ((x - y) / t) * f x) =
      fun x => -t⁻¹ * (t⁻¹ * k ((x - y) / t) * f x) := by
    funext x
    rw [← inv_pow]
    ring
  rw [hl, integral_const_mul, ← kernel_affine_integral k f hk ht y,
    hdiv, integral_const_mul, integral_sub hfi (hki.mul_const _), integral_mul_const, hzero]
  simp

/-- The tangent derivative of the averaged extension at positive height. -/
theorem hasDerivAt_boundaryMollify_tangential {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (boundaryMollify f t)
      (∫ x : ℝ, -(t ^ 2)⁻¹ * deriv boundaryExtensionKernel ((x - y) / t) * f x) y := by
  let K : ℝ × ℝ → ℝ := fun z => t⁻¹ * boundaryExtensionKernel ((z.2 - z.1) / t)
  let D : ℝ × ℝ → ℝ := fun z => -(t ^ 2)⁻¹ * deriv boundaryExtensionKernel ((z.2 - z.1) / t)
  have hparam : y ∈ Ioo (y - 1) (y + 1) := ⟨by linarith, by linarith⟩
  have hcK : Continuous K := continuous_const.mul
    ((boundaryExtensionKernel_contDiff (n := 1)).continuous.comp
      ((continuous_snd.sub continuous_fst).div_const t))
  have hcD : Continuous D := continuous_const.mul
    ((boundaryExtensionKernel_contDiff (n := 1)).continuous_deriv_one.comp
      ((continuous_snd.sub continuous_fst).div_const t))
  have h : HasDerivAt (fun w => ∫ x, K (w, x) * f x) (∫ x, D (y, x) * f x) y := by
    refine hasDerivAt_integral_mul_of_compact (c := y - 1) (d := y + 1 + t)
      hf hparam hcK.continuousOn hcD.continuousOn ?_ ?_
    · exact fun w _ x _ => hasDerivAt_boundaryKernel_tangential x w ht
    · intro w hw x hx
      have hleft := hw.1.le
      have hright : w + t ≤ y + 1 + t := by linarith [hw.2]
      have h0 := eq_zero_outside_affine_interval boundaryExtensionKernel_tsupport ht hleft hright hx
      have h1 := eq_zero_outside_affine_interval tsupport_boundaryExtensionKernel_deriv ht hleft hright hx
      exact ⟨by simp [K, h0], by simp [D, h1]⟩
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun w => boundaryMollify_eq_integral f ht w)

/-- The height derivative of the averaged extension at positive height. -/
theorem hasDerivAt_boundaryMollify_height {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun w => boundaryMollify f w y)
      (∫ x : ℝ, -(t ^ 2)⁻¹ * (boundaryExtensionKernel ((x - y) / t) +
        (x - y) / t * deriv boundaryExtensionKernel ((x - y) / t)) * f x) t := by
  let K : ℝ × ℝ → ℝ := fun z => z.1⁻¹ * boundaryExtensionKernel ((z.2 - y) / z.1)
  let D : ℝ × ℝ → ℝ := fun z => -(z.1 ^ 2)⁻¹ * (boundaryExtensionKernel ((z.2 - y) / z.1) +
    (z.2 - y) / z.1 * deriv boundaryExtensionKernel ((z.2 - y) / z.1))
  let S := Icc (t / 2) (t + 1) ×ˢ Icc y (y + (t + 1))
  have hparam : t ∈ Ioo (t / 2) (t + 1) := ⟨by linarith, by linarith⟩
  have hs (z : ℝ × ℝ) (hz : z ∈ S) : z.1 ≠ 0 := ne_of_gt (by linarith [hz.1.1])
  have harg : ContinuousOn (fun z : ℝ × ℝ => (z.2 - y) / z.1) S :=
    (continuous_snd.sub continuous_const).continuousOn.div continuous_fst.continuousOn hs
  have hk : ContinuousOn (fun z : ℝ × ℝ => boundaryExtensionKernel ((z.2 - y) / z.1)) S :=
    (boundaryExtensionKernel_contDiff (n := 1)).continuous.comp_continuousOn harg
  have hd : ContinuousOn (fun z : ℝ × ℝ => deriv boundaryExtensionKernel ((z.2 - y) / z.1)) S :=
    (boundaryExtensionKernel_contDiff (n := 1)).continuous_deriv_one.comp_continuousOn harg
  have hcK : ContinuousOn K S := (continuous_fst.continuousOn.inv₀ hs).mul hk
  have hcD : ContinuousOn D S := (((continuous_fst.pow 2).continuousOn.inv₀
    (fun z hz => pow_ne_zero _ (hs z hz))).neg).mul (hk.add (harg.mul hd))
  have h : HasDerivAt (fun w => ∫ x, K (w, x) * f x) (∫ x, D (t, x) * f x) t := by
    refine hasDerivAt_integral_mul_of_compact hf hparam hcK hcD ?_ ?_
    · intro w hw x _
      have hwpos : 0 < w := by linarith [hw.1]
      exact hasDerivAt_boundaryKernel_height x y hwpos
    · intro w hw x hx
      have hwpos : 0 < w := by linarith [hw.1]
      have hright : y + w ≤ y + (t + 1) := by linarith [hw.2]
      have h0 := eq_zero_outside_affine_interval boundaryExtensionKernel_tsupport
        hwpos le_rfl hright hx
      have h1 := eq_zero_outside_affine_interval tsupport_boundaryExtensionKernel_deriv
        hwpos le_rfl hright hx
      exact ⟨by simp [K, h0], by simp [D, h0, h1]⟩
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with w hw
  exact boundaryMollify_eq_integral f hw y

/-- The tangent derivative written as a bounded kernel times a difference quotient. -/
theorem hasDerivAt_boundaryMollify_tangential_difference {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (boundaryMollify f t)
      (- ∫ s in Ioo (0 : ℝ) 1, deriv boundaryExtensionKernel s *
        ((f (y + t * s) - f y) / t)) y := by
  rw [← kernel_cancel_integral tsupport_boundaryExtensionKernel_deriv
    (boundaryExtensionKernel_contDiff (n := 1)).continuous_deriv_one hf ht y
    boundaryExtensionKernel_integral_deriv]
  exact hasDerivAt_boundaryMollify_tangential hf ht y

/-- The height derivative written as a bounded kernel times a difference quotient. -/
theorem hasDerivAt_boundaryMollify_height_difference {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun w => boundaryMollify f w y)
      (- ∫ s in Ioo (0 : ℝ) 1, (boundaryExtensionKernel s + s * deriv boundaryExtensionKernel s) *
        ((f (y + t * s) - f y) / t)) t := by
  rw [← kernel_cancel_integral tsupport_boundaryExtensionKernel_height
    continuous_boundaryExtensionKernel_height hf ht y boundaryExtensionKernel_integral_height]
  exact hasDerivAt_boundaryMollify_height hf ht y

/-- The powered bulk norm of a cancellation integral is controlled by
the powered boundary seminorm. Both partial derivatives have this form. -/
theorem lintegral_kernel_difference_le {p : ℝ} (hp : 1 < p) {k f : ℝ → ℝ}
    (hk : Continuous k) (hf : Measurable f) (hfl : LocallyIntegrable f volume) {M : ℝ}
    (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |k s| ≤ M) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal
      |∫ s in Ioo (0 : ℝ) 1, k s * ((f (y + t * s) - f y) / t)| ^ p) ≤
      (ENNReal.ofReal M) ^ p * boundaryDifferenceIntegral p f := by
  have hpoint {t : ℝ} (ht : 0 < t) (y : ℝ) :
      ENNReal.ofReal |∫ s in Ioo (0 : ℝ) 1, k s * ((f (y + t * s) - f y) / t)| ≤
        ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal |k s| *
          ENNReal.ofReal (|f (y + t * s) - f y| / t) := by
    let q : ℝ → ℝ := fun s => k s * ((f (y + t * s) - f y) / t)
    have hq : IntegrableOn q (Ioo (0 : ℝ) 1) := integrableOn_unit_kernel_difference hk hfl ht y
    calc
      _ ≤ ENNReal.ofReal (∫ s in Ioo (0 : ℝ) 1, ‖q s‖) :=
        ENNReal.ofReal_le_ofReal (by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (μ := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) q)
      _ = _ := by
        rw [ofReal_integral_eq_lintegral_ofReal hq.norm
          (Eventually.of_forall fun _ => norm_nonneg _)]
        apply lintegral_congr
        intro s
        rw [← ENNReal.ofReal_mul (abs_nonneg (k s))]
        simp [q, Real.norm_eq_abs, abs_of_pos ht]
  refine le_trans ?_ (lintegral_weighted_boundaryDifference_le hp hf ENNReal.ofReal_ne_top
    (fun s hs => ENNReal.ofReal_le_ofReal (hM s hs)))
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  apply lintegral_mono
  intro y
  simpa only [mul_comm t] using ENNReal.rpow_le_rpow (hpoint ht y) (zero_lt_one.trans hp).le

/-- Both derivatives of the averaged extension have powered bulk norm
bounded by the same constant times the powered boundary seminorm. -/
theorem boundaryMollify_derivatives_le {p : ℝ} (hp : 1 < p) :
    ∃ M : ℝ, ∀ {f : ℝ → ℝ}, Measurable f → LocallyIntegrable f volume →
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
        ENNReal.ofReal |deriv (boundaryMollify f t) y| ^ p) ≤
          ENNReal.ofReal M ^ p * boundaryDifferenceIntegral p f ∧
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ,
        ENNReal.ofReal |deriv (fun w => boundaryMollify f w y) t| ^ p) ≤
          ENNReal.ofReal M ^ p * boundaryDifferenceIntegral p f := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (boundaryExtensionKernel_contDiff (n := 1)).continuous_deriv_one.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    continuous_boundaryExtensionKernel_height.continuousOn
  refine ⟨max A B, fun {f} hf hfl => ⟨?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (lintegral_kernel_difference_le hp
      (boundaryExtensionKernel_contDiff (n := 1)).continuous_deriv_one hf hfl
      (fun s hs => by simpa only [Real.norm_eq_abs] using
        (hA s (Ioo_subset_Icc_self hs)).trans (le_max_left A B)))
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    apply lintegral_congr
    intro y
    rw [(hasDerivAt_boundaryMollify_tangential_difference hfl ht y).deriv, abs_neg]
  · refine le_trans (le_of_eq ?_) (lintegral_kernel_difference_le hp
      continuous_boundaryExtensionKernel_height hf hfl
      (fun s hs => by simpa only [Real.norm_eq_abs] using
        (hB s (Ioo_subset_Icc_self hs)).trans (le_max_right A B)))
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    apply lintegral_congr
    intro y
    rw [(hasDerivAt_boundaryMollify_height_difference hfl ht y).deriv, abs_neg]

private theorem differentiableAt_integral_mul_of_compact
    {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {s P : Set (ℝ × ℝ)} {J : Set ℝ} {z : ℝ × ℝ} (hs : s ∈ 𝓝 z) (hsP : s ⊆ P)
    (hP : IsCompact P) (hJ : IsCompact J)
    {K : (ℝ × ℝ) × ℝ → ℝ} {D : (ℝ × ℝ) × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hK : ContinuousOn K (P ×ˢ J)) (hD : ContinuousOn D (P ×ˢ J))
    (hderiv : ∀ w ∈ s, ∀ x ∈ J, HasFDerivAt (fun u => K (u, x)) (D (w, x)) w)
    (hzero : ∀ w ∈ s, ∀ x ∉ J, K (w, x) = 0) :
    DifferentiableAt ℝ (fun w => ∫ x, K (w, x) * f x) z := by
  let ν : Measure ℝ := volume.restrict J
  have hfi : IntegrableOn f J volume := hf.integrableOn_isCompact hJ
  have hz : z ∈ s := mem_of_mem_nhds hs
  have hslice {V : Type} [TopologicalSpace V] {F : (ℝ × ℝ) × ℝ → V}
      (hF : ContinuousOn F (P ×ˢ J)) {w : ℝ × ℝ} (hw : w ∈ s) :
      ContinuousOn (fun x => F (w, x)) J :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hsP hw, hx⟩)
  obtain ⟨C, hC⟩ := (hP.prod hJ).exists_bound_of_continuousOn hD
  have hbound : ∀ᵐ x ∂ν, ∀ w ∈ s, ‖f x • D (w, x)‖ ≤ C * ‖f x‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) hJ.measurableSet] with x hx
    intro w hw
    rw [norm_smul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (w, x) ⟨hsP hw, hx⟩) (norm_nonneg _)
  have hlocal : HasFDerivAt (fun w => ∫ x, K (w, x) * f x ∂ν)
      (∫ x, f x • D (z, x) ∂ν) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun w x => K (w, x) * f x) (F' := fun w x => f x • D (w, x))
      hs ?_ ?_ ?_ hbound (hfi.norm.const_mul C) ?_
    · filter_upwards [hs] with w hw
      exact ((hslice hK hw).aestronglyMeasurable hJ.measurableSet).mul hfi.aestronglyMeasurable
    · exact IntegrableOn.continuousOn_mul (hslice hK hz) hfi hJ
    · exact hfi.aestronglyMeasurable.smul ((hslice hD hz).aestronglyMeasurable hJ.measurableSet)
    · filter_upwards [ae_restrict_mem (μ := volume) hJ.measurableSet] with x hx
      intro w hw
      have heq : (f x • fun u => K (u, x)) = fun u => K (u, x) * f x := by
        funext u
        exact mul_comm _ _
      rw [← heq]
      exact (hderiv w hw x hx).const_smul (f x)
  apply HasFDerivAt.differentiableAt
      (f' := ∫ x, f x • D (z, x) ∂ν)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hs] with w hw
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hzero w hw x hx, zero_mul]

/-- The averaged extension is jointly Fréchet differentiable at positive heights. -/
theorem differentiableAt_boundaryMollify {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {z : ℝ × ℝ} (hz : 0 < z.1) :
    DifferentiableAt ℝ (uncurry (boundaryMollify f)) z := by
  let V : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ univ
  let K : (ℝ × ℝ) × ℝ → ℝ :=
    fun q => q.1.1⁻¹ * boundaryExtensionKernel ((q.2 - q.1.2) / q.1.1)
  let D : (ℝ × ℝ) × ℝ → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun q => (fderiv ℝ K q).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)
  have hV : IsOpen (V ×ˢ (univ : Set ℝ)) := (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  have hpos (q : (ℝ × ℝ) × ℝ) (hq : q ∈ V ×ˢ (univ : Set ℝ)) : q.1.1 ≠ 0 :=
    ne_of_gt hq.1.1
  have hscale : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ => q.1.1) (V ×ˢ (univ : Set ℝ)) :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hdiff : ContDiffOn ℝ 1 (fun q : (ℝ × ℝ) × ℝ => q.2 - q.1.2) (V ×ˢ (univ : Set ℝ)) :=
    (contDiff_snd.sub (contDiff_snd.comp contDiff_fst)).contDiffOn
  have hK : ContDiffOn ℝ 1 K (V ×ˢ (univ : Set ℝ)) :=
    (hscale.inv hpos).mul
      ((boundaryExtensionKernel_contDiff (n := 1)).comp_contDiffOn (hdiff.div hscale hpos))
  have hD : ContinuousOn D (V ×ˢ (univ : Set ℝ)) :=
    (hK.continuousOn_fderiv_of_isOpen hV le_rfl).clm_comp continuousOn_const
  let P : Set (ℝ × ℝ) := Icc (z.1 / 2) (z.1 + 1) ×ˢ Icc (z.2 - 1) (z.2 + 1)
  let s : Set (ℝ × ℝ) := Ioo (z.1 / 2) (z.1 + 1) ×ˢ Ioo (z.2 - 1) (z.2 + 1)
  let J : Set ℝ := Icc (z.2 - 1) (z.2 + 1 + (z.1 + 1))
  have hs : s ∈ 𝓝 z := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsP : s ⊆ P := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hPJ : P ×ˢ J ⊆ V ×ˢ (univ : Set ℝ) := by
    intro q hq
    exact ⟨⟨lt_of_lt_of_le (by positivity : 0 < z.1 / 2) hq.1.1.1, mem_univ _⟩, mem_univ _⟩
  have h : DifferentiableAt ℝ (fun w => ∫ x, K (w, x) * f x) z := by
    refine differentiableAt_integral_mul_of_compact hf hs hsP (isCompact_Icc.prod isCompact_Icc)
      isCompact_Icc (hK.continuousOn.mono hPJ) (hD.mono hPJ) ?_ ?_
    · intro w hw x hx
      have hmem : (w, x) ∈ V ×ˢ (univ : Set ℝ) := hPJ ⟨hsP hw, hx⟩
      have hAt := (hK.differentiableOn one_ne_zero _ hmem).differentiableAt (hV.mem_nhds hmem)
      have hleft : HasFDerivAt (fun u : ℝ × ℝ => (u, x))
          (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) w :=
        hasFDerivAt_prodMk_left w x
      exact hAt.hasFDerivAt.comp w hleft
    · intro w hw x hx
      have hwpos : 0 < w.1 := by linarith [hw.1.1]
      have hl : z.2 - 1 ≤ w.2 := hw.2.1.le
      have hr : w.2 + w.1 ≤ z.2 + 1 + (z.1 + 1) := by linarith [hw.1.2, hw.2.2]
      simp only [K, eq_zero_outside_affine_interval boundaryExtensionKernel_tsupport hwpos hl hr hx,
        mul_zero]
  apply h.congr_of_eventuallyEq
  filter_upwards [hs] with w hw
  exact boundaryMollify_eq_integral f (by linarith [hw.1.1]) w.2

/-- Values of the joint derivative on the two coordinate vectors. -/
theorem fderiv_boundaryMollify_axes {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {z : ℝ × ℝ} (hz : 0 < z.1) :
    fderiv ℝ (uncurry (boundaryMollify f)) z (1, 0) =
      deriv (fun t => boundaryMollify f t z.2) z.1 ∧
    fderiv ℝ (uncurry (boundaryMollify f)) z (0, 1) =
      deriv (boundaryMollify f z.1) z.2 := by
  let D := fderiv ℝ (uncurry (boundaryMollify f)) z
  have hD : HasFDerivAt (uncurry (boundaryMollify f)) D (z.1, z.2) :=
    (differentiableAt_boundaryMollify hf hz).hasFDerivAt
  have hleft : HasFDerivAt (fun t : ℝ => (t, z.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ) z.1 :=
    hasFDerivAt_prodMk_left z.1 z.2
  have hright : HasFDerivAt (fun y : ℝ => (z.1, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have h₁ : D (1, 0) = deriv (fun t => boundaryMollify f t z.2) z.1 := by
    have h := (hD.comp z.1 hleft).hasDerivAt.deriv.symm
    exact h
  have h₂ : D (0, 1) = deriv (boundaryMollify f z.1) z.2 := by
    have h := (hD.comp z.2 hright).hasDerivAt.deriv.symm
    exact h
  exact ⟨h₁, h₂⟩

/-- The operator norm of the joint derivative is controlled by the
two scalar partial derivatives. -/
theorem norm_fderiv_boundaryMollify_le {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {z : ℝ × ℝ} (hz : 0 < z.1) :
    ‖fderiv ℝ (uncurry (boundaryMollify f)) z‖ ≤
      |deriv (fun t => boundaryMollify f t z.2) z.1| + |deriv (boundaryMollify f z.1) z.2| := by
  let D := fderiv ℝ (uncurry (boundaryMollify f)) z
  obtain ⟨h₁, h₂⟩ := fderiv_boundaryMollify_axes hf hz
  change D (1, 0) = _ at h₁
  change D (0, 1) = _ at h₂
  rw [← h₁, ← h₂]
  refine D.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    ‖D v‖ = |v.1 * D (1, 0) + v.2 * D (0, 1)| := by
      rw [Real.norm_eq_abs]
      apply congrArg abs
      calc
        D v = D (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg D hv
        _ = _ := by rw [map_add, map_smul, map_smul]; rfl
    _ ≤ (|D (1, 0)| + |D (0, 1)|) * ‖v‖ := by
      calc
        _ ≤ |v.1 * D (1, 0)| + |v.2 * D (0, 1)| := abs_add_le _ _
        _ = |D (1, 0)| * |v.1| + |D (0, 1)| * |v.2| := by
          simp only [abs_mul]
          ring
        _ ≤ _ := by
          rw [add_mul]
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _

end PLaplaceGenus


