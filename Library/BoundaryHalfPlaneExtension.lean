import BoundaryHalfPlanePlancherel
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

open MeasureTheory Set Filter FourierTransform Complex
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

theorem hasDerivAt_halfPlaneMode (a b c ξ : ℝ) (z : ℂ) (T : ℝ) :
    HasDerivAt (halfPlaneMode a b c ξ z)
      (-halfPlaneDecay a b c ξ * halfPlaneMode a b c ξ z T) T := by
  let lam := -halfPlaneDecay a b c ξ
  have h := (((hasDerivAt_id (T : ℂ)).const_mul lam).cexp.mul_const z).comp_ofReal
  unfold halfPlaneMode
  rw [hasDerivAt_iff_isLittleO]
  simpa only [lam, id_eq, mul_one, mul_assoc, mul_left_comm, Complex.real_smul] using h.isLittleO

private theorem integral_fourierInv_smul_eq_integrable {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, g x • 𝓕⁻ f x) = ∫ y, 𝓕⁻ g y • f y := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := -(innerSL ℝ)
  have hL : Continuous fun p : ℝ × ℝ => L p.1 p.2 := by
    change Continuous fun p : ℝ × ℝ => -(inner ℝ p.1 p.2)
    fun_prop
  have he := Real.continuous_fourierChar
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L.toLinearMap₁₂) he hL hg hf
  have hF (q : ℝ → ℂ) (w : ℝ) :
      VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂ q w =
        𝓕⁻ q w := by
    rw [Real.fourierInv_eq]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change Real.fourierChar (-(-inner ℝ x w)) • q x = Real.fourierChar (inner ℝ x w) • q x
      rw [neg_neg]
  have hF' (q : ℝ → ℂ) (w : ℝ) :
      VectorFourier.fourierIntegral Real.fourierChar volume L.toLinearMap₁₂.flip q w =
        𝓕⁻ q w := by
    rw [← hF]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change Real.fourierChar (-(-inner ℝ w x)) • q x =
        Real.fourierChar (-(-inner ℝ x w)) • q x
      rw [real_inner_comm w x]
  simp_rw [hF, hF'] at H
  simpa only [smul_eq_mul, mul_comm] using H.symm

/-- For integrable L² data, the inverse Fourier integral represents the
Hilbert-space inverse Fourier transform almost everywhere. -/
theorem ae_fourierInv_toLp_eq {f : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    (𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ f := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.2 hf)]
    exact (Real.Lp.fourierTransformInv (memLp_one_iff_integrable.2 hf).toLp).continuous.locallyIntegrable
  intro v hv hvc
  have hvc' : HasCompactSupport (Complex.ofRealCLM ∘ v) := hvc.comp_left rfl
  have hv' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ v) := by fun_prop
  let ψ := hvc'.toSchwartzMap hv'
  have hψ (x : ℝ) (z : ℂ) : ψ x • z = v x • z := rfl
  have hpre := congrArg (fun F : TemperedDistribution ℝ ℂ => F ψ)
    (Lp.fourierInv_toTemperedDistribution_eq (hf₂.toLp f))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hpre
  calc
    _ = ∫ x, ψ x • (𝓕⁻ (hf₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x := by simp only [hψ]
    _ = ∫ x, (𝓕⁻ ψ) x • (hf₂.toLp f : ℝ → ℂ) x := by exact hpre.symm
    _ = ∫ x, (𝓕⁻ ψ) x • f x := by exact integral_congr_ae (hf₂.coeFn_toLp.mono fun x hx => congrArg ((𝓕⁻ ψ) x • ·) hx)
    _ = ∫ x, ψ x • 𝓕⁻ f x := by
      have hΨ := SchwartzMap.fourierInv_coe ψ
      exact (congrArg (fun k : ℝ → ℂ => ∫ x, k x • f x) hΨ).trans
        (integral_fourierInv_smul_eq_integrable hf ψ.integrable).symm
    _ = _ := by simp only [hψ]

/-- Inverse Fourier integral with unitary angular-frequency normalization. -/
def angularFourierIntegral (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ

theorem fourierInv_scaledFrequency_eq (g : ℝ → ℂ) :
    𝓕⁻ (scaledFrequency (2 * Real.pi) g) = angularFourierIntegral g := by
  ext x : 1
  let s := 2 * Real.pi
  let F := fun ξ : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hs).ne'
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsq : (Real.sqrt s : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
  rw [Real.fourierInv_eq']
  change (∫ ν : ℝ, Complex.exp ((s * (x * ν) : ℝ) * Complex.I) *
    ((Real.sqrt s : ℂ) * g (s * ν))) = (Real.sqrt s : ℂ)⁻¹ * ∫ ξ, F ξ
  have hfi (ν : ℝ) : Complex.exp ((s * (x * ν) : ℝ) * Complex.I) *
      ((Real.sqrt s : ℂ) * g (s * ν)) = (Real.sqrt s : ℂ) * F (s * ν) := by
    dsimp [F]
    push_cast
    ring_nf
  simp_rw [hfi, integral_const_mul]
  rw [Measure.integral_comp_mul_left F s, abs_of_nonneg (inv_nonneg.mpr hs.le),
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]
  congr 1
  field_simp
  linear_combination hsq

theorem ae_angularFourierInverse_eq_integral (g : ℝ → ℂ) (hg : Measurable g)
    (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume) :
    angularFourierInverse g hg hg₂ =ᵐ[volume] angularFourierIntegral g := by
  let s := 2 * Real.pi
  have hs : 0 < s := by dsimp [s]; positivity
  have hgscaled : Integrable (scaledFrequency s g) :=
    ((integrable_comp_mul_left_iff g hs.ne').2 hg₁).const_mul _
  let h := memLp_scaledFrequency hs hg hg₂
  change (𝓕⁻ (h.toLp (scaledFrequency s g)) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] _
  rw [← fourierInv_scaledFrequency_eq g]
  exact ae_fourierInv_toLp_eq hgscaled h

private theorem hasDerivAt_cexp_mul_real (v z : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (v * y) * z) (v * (Complex.exp (v * x) * z)) x := by
  have h := (((hasDerivAt_id (x : ℂ)).const_mul v).cexp.mul_const z).comp_ofReal
  rw [hasDerivAt_iff_isLittleO]
  simpa only [id_eq, mul_one, mul_assoc, mul_left_comm, Complex.real_smul] using h.isLittleO

private theorem hasDerivAt_integral_cexp_mul {v g : ℝ → ℂ}
    (hv : Measurable v) (hg : Integrable g) (hvg : Integrable (fun ξ => v ξ * g ξ))
    {U : Set ℝ} {x : ℝ} (hU : U ∈ 𝓝 x)
    (hexp : ∀ ξ ⦃y⦄, y ∈ U → ‖Complex.exp (v ξ * (y : ℂ))‖ ≤ 1) :
    HasDerivAt (fun y : ℝ => ∫ ξ, Complex.exp (v ξ * (y : ℂ)) * g ξ)
      (∫ ξ, Complex.exp (v ξ * (x : ℂ)) * (v ξ * g ξ)) x := by
  have hm (y : ℝ) : AEStronglyMeasurable (fun ξ => Complex.exp (v ξ * (y : ℂ))) volume :=
    (Complex.continuous_exp.measurable.comp (hv.mul_const _)).aestronglyMeasurable
  have hxm : x ∈ U := mem_of_mem_nhds hU
  have hf : Integrable (fun ξ => Complex.exp (v ξ * (x : ℂ)) * g ξ) :=
    hg.norm.mono' ((hm x).mul hg.1) (Eventually.of_forall fun ξ => by
      simpa only [norm_mul, one_mul] using
        mul_le_mul_of_nonneg_right (hexp ξ hxm) (norm_nonneg (g ξ)))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (y ξ : ℝ) => Complex.exp (v ξ * (y : ℂ)) * (v ξ * g ξ)) hU
    (Eventually.of_forall fun y => (hm y).mul hg.1) hf ((hm x).mul hvg.1)
    (Eventually.of_forall fun ξ y hy => ?_) hvg.norm
    (Eventually.of_forall fun ξ y _ => ?_)).2
  · simpa only [norm_mul, one_mul] using
      mul_le_mul_of_nonneg_right (hexp ξ hy) (norm_nonneg (v ξ * g ξ))
  · rw [hasDerivAt_iff_isLittleO]
    simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, Complex.real_smul] using
      (hasDerivAt_cexp_mul_real (v ξ) (g ξ) y).isLittleO

private theorem measurable_halfPlaneDecay (a b c : ℝ) : Measurable (halfPlaneDecay a b c) := by
  unfold halfPlaneDecay
  fun_prop

private theorem norm_cexp_halfPlaneDecay_le_one {a b c : ℝ} (hc : 0 < c) (ξ : ℝ)
    {T : ℝ} (hT : 0 ≤ T) : ‖Complex.exp (-halfPlaneDecay a b c ξ * (T : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, halfPlaneDecay_re, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by unfold halfPlaneDetFactor; positivity)) hT

private theorem norm_cexp_tangent (ξ S : ℝ) :
    ‖Complex.exp (Complex.I * (ξ : ℂ) * (S : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re]

/-- The physical potential defined by the decaying characteristic mode. -/
def halfPlaneExtension (a b c : ℝ) (g : ℝ → ℂ) (S T : ℝ) : ℂ :=
  angularFourierIntegral (fun ξ => halfPlaneMode a b c ξ (g ξ) T) S

theorem halfPlaneExtension_at_zero (a b c : ℝ) (g : ℝ → ℂ) (S : ℝ) :
    halfPlaneExtension a b c g S 0 = angularFourierIntegral g S := by
  simp only [halfPlaneExtension, halfPlaneMode_at_zero]

theorem hasDerivAt_halfPlaneExtension_tangent {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (S : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun s => halfPlaneExtension a b c g s T)
      (halfPlaneExtension a b c (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ) S T) S := by
  let m := fun ξ => Complex.exp (-halfPlaneDecay a b c ξ * (T : ℂ))
  have hm : Measurable m :=
    Complex.continuous_exp.measurable.comp ((measurable_halfPlaneDecay a b c).neg.mul_const _)
  have hmul {f : ℝ → ℂ} (hf : Integrable f) : Integrable (fun ξ => m ξ * f ξ) :=
    hf.norm.mono' (hm.aestronglyMeasurable.mul hf.1) (Eventually.of_forall fun ξ => by
      simpa only [Pi.mul_apply, norm_mul, one_mul] using
        mul_le_mul_of_nonneg_right (norm_cexp_halfPlaneDecay_le_one (a := a) (b := b) hc ξ hT) (norm_nonneg (f ξ)))
  have hvg : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * (m ξ * g ξ)) := by
    simpa only [mul_assoc, mul_left_comm] using hmul hgS
  have h := hasDerivAt_integral_cexp_mul (v := fun ξ => Complex.I * (ξ : ℂ))
    (Complex.continuous_ofReal.measurable.const_mul _) (hmul hg) hvg
    (univ_mem (f := 𝓝 S)) (fun ξ {y} _ => (norm_cexp_tangent ξ y).le)
  have h' := h.const_mul ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)
  simpa only [halfPlaneExtension, angularFourierIntegral, halfPlaneMode, m, mul_assoc, mul_left_comm]
    using h'

theorem hasDerivAt_halfPlaneExtension_inward {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (S : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => halfPlaneExtension a b c g S t)
      (halfPlaneExtension a b c (fun ξ => -halfPlaneDecay a b c ξ * g ξ) S T) T := by
  let m := fun ξ : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (S : ℂ))
  have hm : Measurable m := by
    dsimp [m]
    fun_prop
  have hmul {f : ℝ → ℂ} (hf : Integrable f) : Integrable (fun ξ => m ξ * f ξ) :=
    hf.norm.mono' (hm.aestronglyMeasurable.mul hf.1) (Eventually.of_forall fun ξ => by
      simp only [Pi.mul_apply, norm_mul, m, norm_cexp_tangent, one_mul, le_refl])
  have hvg : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * (m ξ * g ξ)) := by
    simpa only [mul_assoc, mul_left_comm] using hmul hgT
  have h := hasDerivAt_integral_cexp_mul (v := fun ξ => -halfPlaneDecay a b c ξ)
    (measurable_halfPlaneDecay a b c).neg (hmul hg) hvg (Ioi_mem_nhds hT)
    (fun ξ {_} hy => norm_cexp_halfPlaneDecay_le_one hc ξ (le_of_lt hy))
  have h' := h.const_mul ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹)
  simp only [halfPlaneExtension, angularFourierIntegral, halfPlaneMode, mul_assoc, mul_left_comm]
  rw [hasDerivAt_iff_isLittleO]
  simpa only [m, mul_assoc, mul_left_comm, Complex.real_smul] using h'.isLittleO

theorem integrable_halfPlaneMode {a b c : ℝ} (hc : 0 < c) {g : ℝ → ℂ}
    (hg : Integrable g) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ξ => halfPlaneMode a b c ξ (g ξ) T) := by
  have hm := Complex.continuous_exp.measurable.comp
    ((measurable_halfPlaneDecay a b c).neg.mul_const (T : ℂ))
  refine hg.norm.mono' (hm.aestronglyMeasurable.mul hg.1) (Eventually.of_forall fun ξ => ?_)
  simpa only [halfPlaneMode, norm_mul, one_mul] using
    mul_le_mul_of_nonneg_right (norm_cexp_halfPlaneDecay_le_one (a := a) (b := b) hc ξ hT)
      (norm_nonneg (g ξ))

theorem halfPlaneExtension_const_mul (a b c : ℝ) (z : ℂ) (g : ℝ → ℂ) (S T : ℝ) :
    halfPlaneExtension a b c (fun ξ => z * g ξ) S T =
      z * halfPlaneExtension a b c g S T := by
  unfold halfPlaneExtension angularFourierIntegral halfPlaneMode
  have h (ξ : ℝ) : Complex.exp (Complex.I * (ξ : ℂ) * (S : ℂ)) *
        (Complex.exp (-halfPlaneDecay a b c ξ * (T : ℂ)) * (z * g ξ)) =
      z * (Complex.exp (Complex.I * (ξ : ℂ) * (S : ℂ)) *
        (Complex.exp (-halfPlaneDecay a b c ξ * (T : ℂ)) * g ξ)) := by ring
  simp_rw [h, integral_const_mul, mul_left_comm _ z]

theorem halfPlaneExtension_add {a b c : ℝ} (hc : 0 < c) {g k : ℝ → ℂ}
    (hg : Integrable g) (hk : Integrable k) (S : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    halfPlaneExtension a b c (fun ξ => g ξ + k ξ) S T =
      halfPlaneExtension a b c g S T + halfPlaneExtension a b c k S T := by
  let m := fun ξ : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (S : ℂ))
  have hm : Measurable m := by
    dsimp [m]
    fun_prop
  have hint {f : ℝ → ℂ} (hf : Integrable f) :
      Integrable (fun ξ => m ξ * halfPlaneMode a b c ξ (f ξ) T) := by
    have hn := integrable_halfPlaneMode hc hf hT (a := a) (b := b)
    refine hn.norm.mono' (hm.aestronglyMeasurable.mul hn.1) <| Eventually.of_forall fun ξ => ?_
    simp only [norm_mul, m, norm_cexp_tangent, one_mul, le_refl]
  unfold halfPlaneExtension angularFourierIntegral
  change (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
    ∫ ξ, m ξ * halfPlaneMode a b c ξ (g ξ + k ξ) T = _
  have hadd (ξ : ℝ) : m ξ * halfPlaneMode a b c ξ (g ξ + k ξ) T =
      m ξ * halfPlaneMode a b c ξ (g ξ) T + m ξ * halfPlaneMode a b c ξ (k ξ) T := by
    simp only [halfPlaneMode, mul_add]
  simp_rw [hadd]
  rw [integral_add (hint hg) (hint hk), mul_add]

/-- The completed-square component of the physical gradient in the given direction. -/
def halfPlaneCompletedDerivative (a b c : ℝ) (g : ℝ → ℂ) (tangent : Bool) (S T : ℝ) : ℂ :=
  let dS := deriv (fun s => halfPlaneExtension a b c g s T) S
  let dT := deriv (fun t => halfPlaneExtension a b c g S t) T
  if tangent then ((halfPlaneDetFactor a b c / Real.sqrt c : ℝ) : ℂ) * dS
    else (Real.sqrt c : ℂ) * (dT + ((b / c : ℝ) : ℂ) * dS)

private theorem halfPlaneCompletedDerivative_eq {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (tangent : Bool) (S : ℝ) {T : ℝ} (hT : 0 < T) :
    halfPlaneCompletedDerivative a b c g tangent S T =
      halfPlaneExtension a b c (fun ξ => halfPlaneEnergyWeight a b c ξ tangent * g ξ) S T := by
  unfold halfPlaneCompletedDerivative
  rw [(hasDerivAt_halfPlaneExtension_tangent (a := a) (b := b) hc hg hgS S hT.le).deriv,
    (hasDerivAt_halfPlaneExtension_inward hc hg hgT S hT).deriv]
  cases tangent
  · simp only [Bool.false_eq_true, ite_false]
    rw [← halfPlaneExtension_const_mul, ← halfPlaneExtension_add hc hgT (hgS.const_mul _) S hT.le,
      ← halfPlaneExtension_const_mul]
    congr 1
    funext ξ
    rw [halfPlaneEnergyWeight_normal hc, halfPlaneGradientSymbol]
    ring
  · simp only [ite_true, halfPlaneEnergyWeight_tangent, halfPlaneGradientSymbol]
    rw [← halfPlaneExtension_const_mul]
    congr 1
    funext ξ
    ring

private theorem integrable_halfPlaneEnergyWeightedAmplitude {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ}
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (tangent : Bool) :
    Integrable (fun ξ => halfPlaneEnergyWeight a b c ξ tangent * g ξ) := by
  cases tangent
  · convert (hgT.add (hgS.const_mul ((b / c : ℝ) : ℂ))).const_mul (Real.sqrt c : ℂ) using 1
    funext ξ
    rw [halfPlaneEnergyWeight_normal hc, halfPlaneGradientSymbol]
    simp only [Pi.add_apply]
    ring
  · convert hgS.const_mul ((halfPlaneDetFactor a b c / Real.sqrt c : ℝ) : ℂ) using 1
    funext ξ
    rw [halfPlaneEnergyWeight_tangent, halfPlaneGradientSymbol]
    ring

theorem ae_halfPlanePhysicalEnergySlice_eq_completedDerivative {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)) volume)
    (tangent : Bool) {T : ℝ} (hT : 0 < T) :
    halfPlanePhysicalEnergySlice hc hd g hg hfin tangent T =ᵐ[volume]
      fun S => halfPlaneCompletedDerivative a b c g tangent S T := by
  have hz : Integrable (halfPlaneEnergySlice a b c g tangent T) := by
    convert integrable_halfPlaneMode hc
      (integrable_halfPlaneEnergyWeightedAmplitude hc hgS hgT tangent) hT.le using 1
    funext ξ
    unfold halfPlaneEnergySlice halfPlaneMode
    ring
  simp only [halfPlanePhysicalEnergySlice, dite_eq_left hT]
  filter_upwards [ae_angularFourierInverse_eq_integral _
    (measurable_halfPlaneEnergySlice a b c hg tangent T) hz
    (memLp_halfPlaneEnergySlice hc hd hg hfin tangent hT)] with S hS
  rw [hS, halfPlaneCompletedDerivative_eq hc hg₁ hgS hgT tangent S hT]
  unfold halfPlaneExtension
  congr 1
  funext ξ
  unfold halfPlaneEnergySlice halfPlaneMode
  ring

private theorem norm_Lp_sq_eq_integral_ae {u : Lp ℂ 2 (volume : Measure ℝ)} {f : ℝ → ℂ}
    (h : u =ᵐ[volume] f) : ‖u‖ ^ (2 : ℕ) = ∫ S, ‖f S‖ ^ (2 : ℕ) := by
  have hn : ‖u‖ ^ (2 : ℕ) = ∫ S : ℝ, ‖u S‖ ^ (2 : ℕ) := by
    simp only [← Real.rpow_natCast]
    simpa only [ENNReal.toReal_ofNat, Nat.cast_ofNat] using
      (norm_Lp_rpow_eq_integral u (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ⊤))
  exact hn.trans (integral_congr_ae (h.mono fun S hS => congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) hS))

/-- The integrated physical gradient energy of the actual half-plane extension.
Its two square terms are obtained by completing the square in the SPD matrix. -/
theorem halfPlaneExtension_energy_integral {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)) volume) :
    let E := fun T => ∫ S : ℝ, ‖halfPlaneCompletedDerivative a b c g true S T‖ ^ (2 : ℕ) +
      ‖halfPlaneCompletedDerivative a b c g false S T‖ ^ (2 : ℕ)
    IntegrableOn E (Ioi 0) ∧
      (∫ T in Ioi 0, E T) =
        halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
  intro E
  have hphys := halfPlane_physicalL2Energy_integral hc hd g hg hfin
  have hEq : (fun T => ‖halfPlanePhysicalEnergySlice hc hd g hg hfin true T‖ ^ (2 : ℕ) +
      ‖halfPlanePhysicalEnergySlice hc hd g hg hfin false T‖ ^ (2 : ℕ)) =ᵐ[volume.restrict (Ioi 0)] E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    have h (tangent : Bool) := ae_halfPlanePhysicalEnergySlice_eq_completedDerivative
      hc hd hg hg₁ hgS hgT hfin tangent hT
    have hInt (tangent : Bool) :
        Integrable (fun S => ‖halfPlaneCompletedDerivative a b c g tangent S T‖ ^ (2 : ℕ)) :=
      (memLp_two_iff_integrable_sq_norm ((Lp.memLp _).aestronglyMeasurable.congr (h tangent))).1
        ((Lp.memLp _).ae_eq (h tangent))
    dsimp [E]
    rw [norm_Lp_sq_eq_integral_ae (h true), norm_Lp_sq_eq_integral_ae (h false),
      integral_add (hInt true) (hInt false)]
  exact ⟨hphys.1.congr hEq, (integral_congr_ae hEq.symm).trans hphys.2⟩

theorem angularFourierIntegral_conj_eq {g : ℝ → ℂ}
    (hg : ∀ ξ, g (-ξ) = conj (g ξ)) (S : ℝ) :
    conj (angularFourierIntegral g S) = angularFourierIntegral g S := by
  unfold angularFourierIntegral
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  let f := fun ξ : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (S : ℂ)) * g ξ
  have hf (ξ : ℝ) : conj (f ξ) = f (-ξ) := by
    dsimp [f]
    simp [map_mul, ← Complex.exp_conj, hg]
  change (∫ ξ, conj (f ξ)) = ∫ ξ, f ξ
  simp_rw [hf]
  exact integral_neg_eq_self f volume

theorem halfPlaneExtension_conj_eq (a b c : ℝ) {g : ℝ → ℂ}
    (hg : ∀ ξ, g (-ξ) = conj (g ξ)) (S T : ℝ) :
    conj (halfPlaneExtension a b c g S T) = halfPlaneExtension a b c g S T := by
  apply angularFourierIntegral_conj_eq
  intro ξ
  rw [hg, halfPlaneMode_neg_frequency]

theorem norm_halfPlaneDecay_le {a b c : ℝ} (hc : 0 < c) (ξ : ℝ) :
    ‖halfPlaneDecay a b c ξ‖ ≤ ((halfPlaneDetFactor a b c + |b|) / c) * |ξ| := by
  rw [halfPlaneDecay, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  apply (div_le_iff₀ hc).2
  calc
    _ ≤ ‖((halfPlaneDetFactor a b c * |ξ| : ℝ) : ℂ)‖ + ‖Complex.I * (b * ξ : ℝ)‖ :=
      norm_add_le _ _
    _ = _ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_abs]
      rw [abs_of_nonneg (show 0 ≤ halfPlaneDetFactor a b c by unfold halfPlaneDetFactor; positivity)]
      field_simp

private def angularFrequencyScale : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi : ℝ) (by positivity))

private theorem angularFrequencyScale_symm (ξ : ℝ) :
    angularFrequencyScale.symm ξ = (2 * Real.pi)⁻¹ * ξ := rfl

/-- The angular Fourier data of a Schwartz boundary value, obtained from
the Mathlib transform by the inverse unitary frequency change. -/
def angularSchwartzFourier (η : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ angularFrequencyScale.symm (𝓕 η)

theorem angularSchwartzFourier_apply (η : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    angularSchwartzFourier η ξ =
      (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (𝓕 η) ((2 * Real.pi)⁻¹ * ξ) := by
  simp [angularSchwartzFourier, angularFrequencyScale_symm, smul_eq_mul]

theorem scaledFrequency_angularSchwartzFourier (η : SchwartzMap ℝ ℂ) :
    scaledFrequency (2 * Real.pi) (angularSchwartzFourier η) = ((𝓕 η : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
  funext ξ
  have hs : 0 < 2 * Real.pi := by positivity
  have hsr : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hs).ne'
  rw [scaledFrequency, angularSchwartzFourier_apply, inv_mul_cancel_left₀ hs.ne',
    ← mul_assoc, mul_inv_cancel₀ hsr, one_mul]

theorem angularFourierIntegral_angularSchwartzFourier (η : SchwartzMap ℝ ℂ) :
    angularFourierIntegral (angularSchwartzFourier η) = η := by
  rw [← fourierInv_scaledFrequency_eq, scaledFrequency_angularSchwartzFourier,
    ← SchwartzMap.fourierInv_coe, fourierInv_fourier_eq]

theorem halfPlaneExtension_hasSchwartzTrace (a b c : ℝ) (η : SchwartzMap ℝ ℂ) (S : ℝ) :
    halfPlaneExtension a b c (angularSchwartzFourier η) S 0 = η S := by
  rw [halfPlaneExtension_at_zero, angularFourierIntegral_angularSchwartzFourier]

theorem halfPlaneExtension_energy_integral_schwartz {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (η : SchwartzMap ℝ ℂ) :
    let g := angularSchwartzFourier η
    let E := fun T => ∫ S : ℝ, ‖halfPlaneCompletedDerivative a b c g true S T‖ ^ (2 : ℕ) +
      ‖halfPlaneCompletedDerivative a b c g false S T‖ ^ (2 : ℕ)
    IntegrableOn E (Ioi 0) ∧
      (∫ T in Ioi 0, E T) =
        halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
  intro g E
  refine halfPlaneExtension_energy_integral hc hd g.continuous.measurable g.integrable ?_ ?_ ?_
  · have hi := g.integrable_pow_mul (volume : Measure ℝ) 1
    refine hi.mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact ((Complex.continuous_ofReal.measurable.const_mul _).mul
        g.continuous.measurable).aestronglyMeasurable
    · simp [Complex.norm_real]
  · have hi := (g.integrable_pow_mul (volume : Measure ℝ) 1).const_mul
      ((halfPlaneDetFactor a b c + |b|) / c)
    refine hi.mono' (((measurable_halfPlaneDecay a b c).neg.mul
      g.continuous.measurable).aestronglyMeasurable) (Eventually.of_forall fun ξ => ?_)
    simpa only [norm_mul, norm_neg, Real.norm_eq_abs, pow_one, mul_assoc] using
      mul_le_mul_of_nonneg_right (norm_halfPlaneDecay_le (a := a) (b := b) hc ξ) (norm_nonneg (g ξ))
  · have hi := (g.integrable_pow_mul (volume : Measure ℝ) 1).const_mul
      (SchwartzMap.seminorm ℝ 0 0 g)
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    have h := mul_le_mul_of_nonneg_right (g.norm_le_seminorm ℝ ξ)
      (show 0 ≤ |ξ| * ‖g ξ‖ by positivity)
    simpa only [Real.norm_eq_abs, pow_one, pow_two, Real.norm_of_nonneg (by positivity : 0 ≤
      |ξ| * (‖g ξ‖ * ‖g ξ‖)), mul_assoc, mul_left_comm, mul_comm] using h

end PLaplaceGenus

#print axioms PLaplaceGenus.hasDerivAt_halfPlaneMode
#print axioms PLaplaceGenus.ae_fourierInv_toLp_eq

#print axioms PLaplaceGenus.ae_angularFourierInverse_eq_integral

#print axioms PLaplaceGenus.hasDerivAt_halfPlaneExtension_tangent
#print axioms PLaplaceGenus.hasDerivAt_halfPlaneExtension_inward

#print axioms PLaplaceGenus.halfPlaneExtension_energy_integral

#print axioms PLaplaceGenus.halfPlaneExtension_hasSchwartzTrace
#print axioms PLaplaceGenus.halfPlaneExtension_energy_integral_schwartz
