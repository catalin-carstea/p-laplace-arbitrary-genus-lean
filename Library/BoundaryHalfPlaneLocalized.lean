import BoundaryHalfPlaneCutoffFunction

open MeasureTheory Set Filter Complex
open scoped Topology

noncomputable section

namespace PLaplaceGenus

def halfPlaneMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)

private theorem ae_halfPlane_positive_height :
    ∀ᵐ q ∂halfPlaneMeasure, 0 < q.1 := by
  change ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)),
    q.1 ∈ Ioi (0 : ℝ)
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => Eventually.of_forall fun _ => h)

private theorem norm_toLp_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ (2 : ℕ) = ∫ q, ‖f q‖ ^ (2 : ℕ) ∂μ := by
  have hn : ‖hf.toLp f‖ ^ (2 : ℕ) = ∫ q, ‖hf.toLp f q‖ ^ (2 : ℕ) ∂μ := by
    simp only [← Real.rpow_natCast]
    simpa only [ENNReal.toReal_ofNat, Nat.cast_ofNat] using
      norm_Lp_rpow_eq_integral (hf.toLp f) (by norm_num) (by norm_num)
  exact hn.trans (integral_congr_ae (hf.coeFn_toLp.mono fun q hq =>
    congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) hq))

private theorem tendsto_integral_norm_sq_of_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℝ → α → ℂ} {f : α → ℂ} (hf : MemLp f 2 μ)
    (hF : ∀ᶠ R in atTop, MemLp (F R) 2 μ)
    (h0 : Tendsto (fun R => ∫ q, ‖F R q - f q‖ ^ (2 : ℕ) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ q, ‖F R q‖ ^ (2 : ℕ) ∂μ) atTop
      (𝓝 (∫ q, ‖f q‖ ^ (2 : ℕ) ∂μ)) := by
  classical
  let u := hf.toLp f
  let U := fun R => if hp : MemLp (F R) 2 μ then hp.toLp (F R) else 0
  have hdiff : (fun R => ‖U R - u‖ ^ (2 : ℕ)) =ᶠ[atTop]
      fun R => ∫ q, ‖F R q - f q‖ ^ (2 : ℕ) ∂μ := by
    filter_upwards [hF] with R hR
    simp only [U, u, dite_eq_left hR, ← MemLp.toLp_sub, norm_toLp_sq, Pi.sub_apply]
  have hnorm := h0.congr' hdiff.symm
  have hzero : Tendsto (fun R => ‖U R - u‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hnorm.sqrt
  have hU : Tendsto U atTop (𝓝 u) := tendsto_iff_norm_sub_tendsto_zero.2 hzero
  have hconv := hU.norm.pow 2
  have hu : ‖u‖ ^ (2 : ℕ) = ∫ q, ‖f q‖ ^ (2 : ℕ) ∂μ := norm_toLp_sq hf
  rw [hu] at hconv
  apply hconv.congr'
  filter_upwards [hF] with R hR
  simp only [U, dite_eq_left hR, norm_toLp_sq]

/-- Compactly supported product of the half-plane extension and the scaled
cutoff. The arguments are tangent coordinate and height, in manuscript order. -/
def halfPlaneCutoffExtension (a b c : ℝ) (g : ℝ → ℂ) (R S T : ℝ) : ℂ :=
  (halfPlaneCutoff R (T, S) : ℂ) * halfPlaneExtension a b c g S T

theorem hasCompactSupport_halfPlaneCutoffExtension {R : ℝ} (hR : 0 < R)
    (a b c : ℝ) (g : ℝ → ℂ) :
    HasCompactSupport (fun q : ℝ × ℝ => halfPlaneCutoffExtension a b c g R q.2 q.1) := by
  have h : HasCompactSupport (fun q => (halfPlaneCutoff R q : ℂ)) :=
    (hasCompactSupport_halfPlaneCutoff hR).comp_left Complex.ofReal_zero
  change HasCompactSupport
    ((fun q : ℝ × ℝ => (halfPlaneCutoff R q : ℂ)) *
      (fun q : ℝ × ℝ => halfPlaneExtension a b c g q.2 q.1))
  exact h.mul_right

theorem halfPlaneCutoffExtension_at_zero_of_support {R : ℝ} (hR : 0 < R)
    (a b c : ℝ) (η : SchwartzMap ℝ ℂ) (hη : ∀ S, R < |S| → η S = 0) (S : ℝ) :
    halfPlaneCutoffExtension a b c (angularSchwartzFourier η) R S 0 = η S := by
  rw [halfPlaneCutoffExtension, halfPlaneExtension_hasSchwartzTrace]
  by_cases h : |S| ≤ R
  · rw [halfPlaneCutoff_eq_one hR (by simpa only [abs_zero] using hR.le) h,
      Complex.ofReal_one, one_mul]
  · rw [hη S (lt_of_not_ge h), mul_zero]

theorem hasDerivAt_halfPlaneCutoffExtension_tangent {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (R S : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun s => halfPlaneCutoffExtension a b c g R s T)
      ((halfPlaneCutoffPartial R true (T, S) : ℂ) * halfPlaneExtension a b c g S T +
        (halfPlaneCutoff R (T, S) : ℂ) *
          halfPlaneExtension a b c (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ) S T) S := by
  have h := (hasDerivAt_halfPlaneCutoff_tangent R T S).smul
    (hasDerivAt_halfPlaneExtension_tangent (a := a) (b := b) hc hg hgS S hT)
  have hh : HasDerivAt (fun s => halfPlaneCutoff R (T, s) • halfPlaneExtension a b c g s T)
      (halfPlaneCutoff R (T, S) •
        halfPlaneExtension a b c (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ) S T +
        halfPlaneCutoffPartial R true (T, S) • halfPlaneExtension a b c g S T) S := h
  simp only [halfPlaneCutoffExtension, hasDerivAt_iff_isLittleO]
  simpa only [Complex.real_smul, add_comm] using hh.isLittleO

theorem hasDerivAt_halfPlaneCutoffExtension_inward {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (R S : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => halfPlaneCutoffExtension a b c g R S t)
      ((halfPlaneCutoffPartial R false (T, S) : ℂ) * halfPlaneExtension a b c g S T +
        (halfPlaneCutoff R (T, S) : ℂ) *
          halfPlaneExtension a b c (fun ξ => -halfPlaneDecay a b c ξ * g ξ) S T) T := by
  have h := (hasDerivAt_halfPlaneCutoff_inward R T S).smul
    (hasDerivAt_halfPlaneExtension_inward hc hg hgT S hT)
  have hh : HasDerivAt (fun t => halfPlaneCutoff R (t, S) • halfPlaneExtension a b c g S t)
      (halfPlaneCutoff R (T, S) •
        halfPlaneExtension a b c (fun ξ => -halfPlaneDecay a b c ξ * g ξ) S T +
        halfPlaneCutoffPartial R false (T, S) • halfPlaneExtension a b c g S T) T := h
  simp only [halfPlaneCutoffExtension, hasDerivAt_iff_isLittleO]
  simpa only [Complex.real_smul, add_comm] using hh.isLittleO

/-- Localized stream is compactly supported, and its outward rotated gradient
agrees with the uncut stream on the open plateau. -/
theorem halfPlaneCutoffStream_outward_unchanged {a b c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    {g : ℝ → ℂ} (hg : Integrable (fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ))
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) *
      (halfPlaneStreamSymbol a b c ξ * g ξ)))
    {S T : ℝ} (hT : 0 ≤ T) (hTR : |T| < R) (hSR : |S| < R) :
    deriv (fun s => halfPlaneCutoffExtension a b c
      (fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ) R s T) S =
      deriv (fun s => halfPlaneStreamExtension a b c g s T) S := by
  rw [(hasDerivAt_halfPlaneCutoffExtension_tangent hc hg hgS R S hT).deriv,
    halfPlaneCutoffPartial_eq_zero_of_plateau hR true hTR hSR,
    halfPlaneCutoff_eq_one hR hTR.le hSR.le, Complex.ofReal_zero, Complex.ofReal_one,
    zero_mul, one_mul, zero_add]
  exact ((hasDerivAt_halfPlaneExtension_tangent hc hg hgS S hT).deriv).symm

private theorem aes_norm_sq {f : ℝ × ℝ → ℂ} (h : AEStronglyMeasurable f halfPlaneMeasure) :
    AEStronglyMeasurable (fun q => ‖f q‖ ^ (2 : ℕ)) halfPlaneMeasure := by
  simp only [pow_two]
  change AEStronglyMeasurable ((fun q => ‖f q‖) * (fun q => ‖f q‖)) halfPlaneMeasure
  exact h.norm.mul h.norm

private theorem cutoff_error_memLp {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 halfPlaneMeasure)
    (R : ℝ) :
    MemLp (fun q => ((halfPlaneCutoff R q - 1 : ℝ) : ℂ) * f q) 2 halfPlaneMeasure := by
  have hm : Measurable (fun q => ((halfPlaneCutoff R q - 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((contDiff_halfPlaneCutoff R).continuous.measurable.sub_const _)
  have hg := hm.aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hg).2 ?_
  refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).mono'
    (aes_norm_sq hg)
    (Eventually.of_forall fun q => ?_)
  have hk : |halfPlaneCutoff R q - 1| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (halfPlaneCutoff_le_one R q))]
    linarith [halfPlaneCutoff_nonneg R q]
  simp only [Pi.mul_apply, Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hk)

private theorem cutoff_error_tendsto {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 halfPlaneMeasure) :
    Tendsto (fun R => ∫ q, ‖((halfPlaneCutoff R q - 1 : ℝ) : ℂ) * f q‖ ^ (2 : ℕ)
      ∂halfPlaneMeasure) atTop (𝓝 0) := by
  let E := fun R (q : ℝ × ℝ) => ‖((halfPlaneCutoff R q - 1 : ℝ) : ℂ) * f q‖ ^ (2 : ℕ)
  have hInt := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hmeas (R : ℝ) : AEStronglyMeasurable (E R) halfPlaneMeasure :=
    aes_norm_sq (cutoff_error_memLp hf R).aestronglyMeasurable
  have hbound (R : ℝ) (q : ℝ × ℝ) : ‖E R q‖ ≤ ‖f q‖ ^ (2 : ℕ) := by
    have hk : |halfPlaneCutoff R q - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (halfPlaneCutoff_le_one R q))]
      linarith [halfPlaneCutoff_nonneg R q]
    simp only [E, Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hk)
  have hpoint (q : ℝ × ℝ) : Tendsto (fun R => E R q) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max 0 (max |q.1| |q.2|))] with R hR
    have hpos : 0 < R := lt_of_le_of_lt (le_max_left _ _) hR
    have ht : |q.1| ≤ R := ((le_max_left _ _).trans (le_max_right 0 _)).trans hR.le
    have hs : |q.2| ≤ R := ((le_max_right _ _).trans (le_max_right 0 _)).trans hR.le
    simp only [E, halfPlaneCutoff_eq_one hpos ht hs, sub_self, Complex.ofReal_zero, zero_mul,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (F := E) (f := fun _ => (0 : ℝ)) (fun q => ‖f q‖ ^ (2 : ℕ)) (Eventually.of_forall hmeas)
    (Eventually.of_forall fun R => Eventually.of_forall (hbound R)) hInt
    (Eventually.of_forall hpoint)

private theorem squared_energy_add_errors {A B : ℝ → ℝ × ℝ → ℂ}
    (hA : ∀ᶠ R in atTop, MemLp (A R) 2 halfPlaneMeasure)
    (hB : ∀ᶠ R in atTop, MemLp (B R) 2 halfPlaneMeasure)
    (hAt : Tendsto (fun R => ∫ q, ‖A R q‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop (𝓝 0))
    (hBt : Tendsto (fun R => ∫ q, ‖B R q‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop (𝓝 0)) :
    Tendsto (fun R => ∫ q, ‖A R q + B R q‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop (𝓝 0) := by
  have hp := (hAt.add hBt).const_mul (2 : ℝ)
  simp only [add_zero, mul_zero] at hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (Eventually.of_forall fun R => integral_nonneg fun _ => sq_nonneg _) ?_
  filter_upwards [hA, hB] with R hAR hBR
  have hInt {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 halfPlaneMeasure) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [← integral_add (hInt hAR) (hInt hBR), ← integral_const_mul]
  refine integral_mono (hInt (hAR.add hBR)) ((hInt hAR).add (hInt hBR) |>.const_mul _) (fun q => ?_)
  change ‖A R q + B R q‖ ^ (2 : ℕ) ≤ 2 * (‖A R q‖ ^ (2 : ℕ) + ‖B R q‖ ^ (2 : ℕ))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖A R q‖ - ‖B R q‖)]

private theorem halfPlaneCutoffPartial_error_memLp {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g) (hg₂ : MemLp g 2 volume)
    (tangent : Bool) {R : ℝ} (hR : 0 < R) :
    MemLp (fun q => (halfPlaneCutoffPartial R tangent q : ℂ) *
      halfPlaneExtension a b c g q.2 q.1) 2 halfPlaneMeasure := by
  have hmeas : Measurable (fun q => (halfPlaneCutoffPartial R tangent q : ℂ) *
      halfPlaneExtension a b c g q.2 q.1) :=
    (Complex.continuous_ofReal.measurable.comp (continuous_halfPlaneCutoffPartial R tangent).measurable).mul
      (measurable_halfPlaneExtension hg)
  exact (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2
    ((halfPlaneCutoffPartial_error_integral_tendsto (a := a) (b := b) hc hg hg₁ hg₂ tangent).1 R hR)

private theorem memLp_halfPlaneCompletedDerivative {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)))
    (tangent : Bool) :
    MemLp (fun q : ℝ × ℝ => halfPlaneCompletedDerivative a b c g tangent q.2 q.1) 2 halfPlaneMeasure := by
  let V := fun q : ℝ × ℝ => halfPlaneCompletedDerivative a b c g tangent q.2 q.1
  let v := fun q : ℝ × ℝ => halfPlaneExtension a b c (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ) q.2 q.1
  let w := fun q : ℝ × ℝ => halfPlaneExtension a b c (fun ξ => -halfPlaneDecay a b c ξ * g ξ) q.2 q.1
  have hv : Measurable v :=
    measurable_halfPlaneExtension ((Complex.continuous_ofReal.measurable.const_mul _).mul hg)
  have hw : Measurable w := by
    have hl : Measurable (halfPlaneDecay a b c) := by unfold halfPlaneDecay; fun_prop
    exact measurable_halfPlaneExtension (hl.neg.mul hg)
  let U := fun q : ℝ × ℝ => if tangent then
    ((halfPlaneDetFactor a b c / Real.sqrt c : ℝ) : ℂ) * v q
    else (Real.sqrt c : ℂ) * (w q + ((b / c : ℝ) : ℂ) * v q)
  have hUm : Measurable U := by
    cases tangent
    · exact (hw.add (hv.const_mul _)).const_mul _
    · exact hv.const_mul _
  have hVU : V =ᵐ[halfPlaneMeasure] U := by
    filter_upwards [ae_halfPlane_positive_height] with q hq
    change halfPlaneCompletedDerivative a b c g tangent q.2 q.1 = _
    unfold halfPlaneCompletedDerivative
    rw [(hasDerivAt_halfPlaneExtension_tangent (a := a) (b := b) hc hg₁ hgS q.2 hq.le).deriv,
      (hasDerivAt_halfPlaneExtension_inward hc hg₁ hgT q.2 hq).deriv]
  have hVm := hUm.aestronglyMeasurable.congr hVU.symm
  apply (memLp_two_iff_integrable_sq_norm hVm).2
  let E := fun q : ℝ × ℝ => ‖V q‖ ^ (2 : ℕ)
  have hEm : AEStronglyMeasurable E halfPlaneMeasure := aes_norm_sq hVm
  have hsl (t : Bool) {T : ℝ} (hT : 0 < T) :
      Integrable (fun S => ‖halfPlaneCompletedDerivative a b c g t S T‖ ^ (2 : ℕ)) := by
    have h := (Lp.memLp (halfPlanePhysicalEnergySlice hc hd g hg hfin t T)).ae_eq
      (ae_halfPlanePhysicalEnergySlice_eq_completedDerivative hc hd hg hg₁ hgS hgT hfin t hT)
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  have hreq : ∀ᵐ T ∂(volume.restrict (Ioi (0 : ℝ))), 0 < T := ae_restrict_mem measurableSet_Ioi
  have hnorm (q : ℝ × ℝ) : ‖E q‖ = E q := Real.norm_of_nonneg (sq_nonneg _)
  have hphys := (halfPlaneExtension_energy_integral hc hd hg hg₁ hgS hgT hfin).1
  change Integrable E ((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ))
  refine (integrable_prod_iff hEm).2 ⟨hreq.mono (fun T hT => hsl tangent hT), ?_⟩
  simp_rw [hnorm]
  refine hphys.mono' hEm.integral_prod_right' ?_
  filter_upwards [hreq] with T hT
  rw [Real.norm_of_nonneg (integral_nonneg fun S => sq_nonneg _)]
  refine integral_mono (hsl tangent hT) ((hsl true hT).add (hsl false hT)) (fun S => ?_)
  cases tangent
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

/-- The completed-square component of the derivative of the compactly
supported potential. Uses the same coefficient normalization as the exact model. -/
def halfPlaneCutoffCompletedDerivative (a b c : ℝ) (g : ℝ → ℂ) (R : ℝ)
    (tangent : Bool) (S T : ℝ) : ℂ :=
  let dS := deriv (fun s => halfPlaneCutoffExtension a b c g R s T) S
  let dT := deriv (fun t => halfPlaneCutoffExtension a b c g R S t) T
  if tangent then ((halfPlaneDetFactor a b c / Real.sqrt c : ℝ) : ℂ) * dS
    else (Real.sqrt c : ℂ) * (dT + ((b / c : ℝ) : ℂ) * dS)

private theorem halfPlaneCutoffCompletedDerivative_sub {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg₁ : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (tangent : Bool) (R S : ℝ) {T : ℝ} (hT : 0 < T) :
    let α : ℂ := if tangent then (halfPlaneDetFactor a b c / Real.sqrt c : ℝ)
      else (Real.sqrt c : ℂ) * (b / c : ℝ)
    let β : ℂ := if tangent then 0 else (Real.sqrt c : ℝ)
    let V := halfPlaneExtension a b c g S T
    let F := halfPlaneCompletedDerivative a b c g tangent S T
    halfPlaneCutoffCompletedDerivative a b c g R tangent S T - F =
      (((halfPlaneCutoff R (T, S) - 1 : ℝ) : ℂ) * F +
      α * ((halfPlaneCutoffPartial R true (T, S) : ℂ) * V)) +
      β * ((halfPlaneCutoffPartial R false (T, S) : ℂ) * V) := by
  intro α β V F
  have dS := (hasDerivAt_halfPlaneExtension_tangent (a := a) (b := b) hc hg₁ hgS S hT.le).deriv
  have dT := (hasDerivAt_halfPlaneExtension_inward hc hg₁ hgT S hT).deriv
  have dχS := (hasDerivAt_halfPlaneCutoffExtension_tangent (a := a) (b := b) hc hg₁ hgS R S hT.le).deriv
  have dχT := (hasDerivAt_halfPlaneCutoffExtension_inward hc hg₁ hgT R S hT).deriv
  dsimp only [F, V, halfPlaneCutoffCompletedDerivative, halfPlaneCompletedDerivative]
  rw [dS, dT, dχS, dχT, Complex.ofReal_sub, Complex.ofReal_one]
  cases tangent <;> dsimp [α, β] <;> ring

theorem halfPlaneCutoffCompletedDerivative_energy_tendsto {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hg₂ : MemLp g 2 volume)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)))
    (tangent : Bool) :
    let f := fun q : ℝ × ℝ => halfPlaneCompletedDerivative a b c g tangent q.2 q.1
    let F := fun R (q : ℝ × ℝ) => halfPlaneCutoffCompletedDerivative a b c g R tangent q.2 q.1
    (∀ R > 0, MemLp (F R) 2 halfPlaneMeasure) ∧
      Tendsto (fun R => ∫ q, ‖F R q‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop
        (𝓝 (∫ q, ‖f q‖ ^ (2 : ℕ) ∂halfPlaneMeasure)) := by
  intro f F
  let α : ℂ := if tangent then (halfPlaneDetFactor a b c / Real.sqrt c : ℝ)
    else (Real.sqrt c : ℂ) * (b / c : ℝ)
  let β : ℂ := if tangent then 0 else (Real.sqrt c : ℝ)
  let A := fun R q => (((halfPlaneCutoff R q - 1 : ℝ) : ℂ) * f q)
  let B := fun R q => α * ((halfPlaneCutoffPartial R true q : ℂ) *
    halfPlaneExtension a b c g q.2 q.1)
  let C := fun R q => β * ((halfPlaneCutoffPartial R false q : ℂ) *
    halfPlaneExtension a b c g q.2 q.1)
  have hf : MemLp f 2 halfPlaneMeasure :=
    memLp_halfPlaneCompletedDerivative hc hd hg hg₁ hgS hgT hfin tangent
  have hA (R : ℝ) := cutoff_error_memLp hf R
  have hB (R : ℝ) (hR : 0 < R) : MemLp (B R) 2 halfPlaneMeasure :=
    (halfPlaneCutoffPartial_error_memLp hc hg hg₁ hg₂ true hR).const_mul α
  have hC (R : ℝ) (hR : 0 < R) : MemLp (C R) 2 halfPlaneMeasure :=
    (halfPlaneCutoffPartial_error_memLp hc hg hg₁ hg₂ false hR).const_mul β
  have hDiff (R : ℝ) : F R - f =ᵐ[halfPlaneMeasure] (A R + B R) + C R := by
    filter_upwards [ae_halfPlane_positive_height] with q hq
    exact halfPlaneCutoffCompletedDerivative_sub hc hg₁ hgS hgT tangent R q.2 hq
  have hD (R : ℝ) (hR : 0 < R) : MemLp (F R - f) 2 halfPlaneMeasure :=
    (((hA R).add (hB R hR)).add (hC R hR)).ae_eq (hDiff R).symm
  have hF (R : ℝ) (hR : 0 < R) : MemLp (F R) 2 halfPlaneMeasure :=
    ((hD R hR).add hf).ae_eq (Eventually.of_forall fun q => by
      simp only [Pi.add_apply, Pi.sub_apply, sub_add_cancel])
  refine ⟨hF, tendsto_integral_norm_sq_of_sub hf ((eventually_gt_atTop (0 : ℝ)).mono hF) ?_⟩
  have hAt := cutoff_error_tendsto hf
  have ht (v : ℂ) (t : Bool) :
      Tendsto (fun R => ∫ q, ‖v * ((halfPlaneCutoffPartial R t q : ℂ) *
        halfPlaneExtension a b c g q.2 q.1)‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop (𝓝 0) := by
    have he := (halfPlaneCutoffPartial_error_integral_tendsto (a := a) (b := b) hc hg hg₁ hg₂ t).2
    change Tendsto (fun R => ∫ q, ‖(halfPlaneCutoffPartial R t q : ℂ) *
      halfPlaneExtension a b c g q.2 q.1‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop (𝓝 0) at he
    simp_rw [norm_mul v, mul_pow, integral_const_mul]
    simpa only [mul_zero] using he.const_mul (‖v‖ ^ (2 : ℕ))
  have hBt : Tendsto (fun R => ∫ q, ‖B R q‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop (𝓝 0) :=
    ht α true
  have hCt : Tendsto (fun R => ∫ q, ‖C R q‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop (𝓝 0) :=
    ht β false
  have hABt := squared_energy_add_errors (Eventually.of_forall hA)
    ((eventually_gt_atTop (0 : ℝ)).mono hB) hAt hBt
  have hABm : ∀ᶠ R in atTop, MemLp (fun q => A R q + B R q) 2 halfPlaneMeasure :=
    (eventually_gt_atTop (0 : ℝ)).mono fun R hR => (hA R).add (hB R hR)
  have hAll := squared_energy_add_errors hABm ((eventually_gt_atTop (0 : ℝ)).mono hC) hABt hCt
  apply hAll.congr'
  exact Eventually.of_forall fun R => integral_congr_ae ((hDiff R).symm.mono fun _ h =>
    congrArg (fun z : ℂ => ‖z‖ ^ (2 : ℕ)) h)

theorem halfPlaneCutoffExtension_energy_tendsto {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) {g : ℝ → ℂ} (hg : Measurable g) (hg₁ : Integrable g)
    (hg₂ : MemLp g 2 volume)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (hfin : Integrable (fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ))) :
    Tendsto (fun R => ∫ q : ℝ × ℝ, ‖halfPlaneCutoffCompletedDerivative a b c g R true q.2 q.1‖ ^ (2 : ℕ) +
      ‖halfPlaneCutoffCompletedDerivative a b c g R false q.2 q.1‖ ^ (2 : ℕ) ∂halfPlaneMeasure) atTop
      (𝓝 (halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ))) := by
  have h (t : Bool) := halfPlaneCutoffCompletedDerivative_energy_tendsto hc hd hg hg₁ hg₂ hgS hgT hfin t
  have hL (t : Bool) := memLp_halfPlaneCompletedDerivative hc hd hg hg₁ hgS hgT hfin t
  have hI {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 halfPlaneMeasure) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hconv := (h true).2.add (h false).2
  rw [← integral_add (hI (hL true)) (hI (hL false))] at hconv
  have htarget := (halfPlaneExtension_energy_integral hc hd hg hg₁ hgS hgT hfin).2
  have hexact : (∫ q : ℝ × ℝ, ‖halfPlaneCompletedDerivative a b c g true q.2 q.1‖ ^ (2 : ℕ) +
      ‖halfPlaneCompletedDerivative a b c g false q.2 q.1‖ ^ (2 : ℕ) ∂halfPlaneMeasure) =
      halfPlaneDetFactor a b c * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ) := by
    have hs : Integrable (fun q : ℝ × ℝ =>
        ‖halfPlaneCompletedDerivative a b c g true q.2 q.1‖ ^ (2 : ℕ) +
        ‖halfPlaneCompletedDerivative a b c g false q.2 q.1‖ ^ (2 : ℕ)) halfPlaneMeasure :=
      (hI (hL true)).add (hI (hL false))
    rw [halfPlaneMeasure, integral_prod _ hs]
    exact htarget
  rw [hexact] at hconv
  apply hconv.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (integral_add (hI ((h true).1 R hR)) (hI ((h false).1 R hR))).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlaneCutoffExtension_at_zero_of_support
#print axioms PLaplaceGenus.halfPlaneCutoffStream_outward_unchanged

#print axioms PLaplaceGenus.halfPlaneCutoffExtension_energy_tendsto
