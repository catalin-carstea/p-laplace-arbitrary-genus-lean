import HolChartForms
import CauchyTransformModulusRadial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lemma 12 ("Integral error at a degenerate phase"): the planar core of the integration by parts

In a chart disk around a critical point of the phase `F` (with `|1/F'| ≤ c r^{1-D}` and
`|(1/F')'| ≤ c r^{-D}`, `r = |z|`), the outer part `g = χ f` (vanishing for `r < R`) is written as
`E_k g = ∂(E_k v) - E_k ∂v` with `v = g/(k F')`, `E_k = exp (kF - conj (kF))`, and

* `‖v‖_{3/2} ≤ C c M |k|⁻¹ R^{7/3-D}`, `‖∂v‖_1 ≤ C' c (M + M₁) |k|⁻¹ R^{2-D}` (polar integration);
* the inner part `h = (1-χ) E_k f`, bounded by `M` and vanishing for `r > 2R`, has
  `‖h‖_1 ≤ 4π M R²`, so `‖δ^{-2} h‖_1 ≤ 4π M A²` for `R = Aδ`.

Main results:
* `DegeneratePhase.dz_phase_mul` / `DegeneratePhase.phase_mul_eq_ibp` : the identity (ibp).
* `DegeneratePhase.eLpNorm_one_le_of_tail`, `DegeneratePhase.eLpNorm_three_halves_le_of_tail` :
  polar integration of radial power tails.
* `DegeneratePhase.ibpForm_bounds` : pointwise bounds on `v` and `∂v`.
* `DegeneratePhase.outer_ibp_estimates` : the planar outer estimate (both norms and the identity).
* `DegeneratePhase.inner_eLpNorm_one_le` : the inner estimate.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Topology ComplexConjugate ENNReal
open TauCeti

noncomputable section

namespace PLaplaceGenus

namespace DegeneratePhase

/-! ### Polar integration of radial power tails -/

/-- The radial tail `r ↦ r^s 1_{r ≥ R}`. -/
def tail (s R r : ℝ) : ℝ := (Ici R).indicator (fun r : ℝ => r ^ s) r

theorem tail_nonneg {s R : ℝ} (hR : 0 ≤ R) (r : ℝ) : 0 ≤ tail s R r := by
  unfold tail
  by_cases h : r ∈ Ici R
  · rw [indicator_of_mem h]; exact Real.rpow_nonneg (hR.trans h) _
  · rw [indicator_of_notMem h]

theorem tail_of_le {s R r : ℝ} (h : R ≤ r) : tail s R r = r ^ s := by
  unfold tail; rw [indicator_of_mem (show r ∈ Ici R from h)]

theorem mul_tail_eq {s R : ℝ} {r : ℝ} (hr : 0 < r) :
    r * tail s R r = (Ici R).indicator (fun r : ℝ => r ^ (s + 1)) r := by
  unfold tail
  by_cases h : r ∈ Ici R
  · rw [indicator_of_mem h, indicator_of_mem h, Real.rpow_add hr, Real.rpow_one, mul_comm]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

theorem integrableOn_mul_tail {s R : ℝ} (hs : s < -2) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r * tail s R r) (Ioi 0) := by
  have h : IntegrableOn ((Ici R).indicator fun r : ℝ => r ^ (s + 1)) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ici).2
      ((integrableOn_Ici_iff_integrableOn_Ioi (f := fun r : ℝ => r ^ (s + 1)) (b := R)).2
        (integrableOn_Ioi_rpow_of_lt (by linarith) hR))).integrableOn
  exact h.congr_fun (fun r hr => (mul_tail_eq hr).symm) measurableSet_Ioi

theorem integral_mul_tail {s R : ℝ} (hs : s < -2) (hR : 0 < R) :
    ∫ r in Ioi (0 : ℝ), r * tail s R r = R ^ (s + 2) / (-(s + 2)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => mul_tail_eq hr),
    integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.2 (Ici_subset_Ioi.2 hR), integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith) hR, show s + 1 + 1 = s + 2 by ring, neg_div, div_neg]

theorem integrable_tail {s R : ℝ} (hs : s < -2) (hR : 0 < R) :
    Integrable (fun z : ℂ => tail s R ‖z‖) := by
  simpa using radial_integrable_complex (tail s R) 0 (integrableOn_mul_tail hs hR)

theorem integral_tail {s R : ℝ} (hs : s < -2) (hR : 0 < R) :
    ∫ z : ℂ, tail s R ‖z‖ = 2 * Real.pi * (R ^ (s + 2) / (-(s + 2))) := by
  have := radial_integral_complex (tail s R) 0
  simp only [sub_zero] at this
  rw [this, integral_mul_tail hs hR]

theorem measurable_tail (s R : ℝ) : Measurable (tail s R) := by
  unfold tail
  exact (measurable_id.pow_const s).indicator measurableSet_Ici

/-- **Polar integration, `L¹`**: `|v| ≤ a r^s 1_{r ≥ R}` with `s < -2` gives
`‖v‖_1 ≤ a · 2π R^{s+2}/(-(s+2))`. -/
theorem eLpNorm_one_le_of_tail {v : ℂ → ℂ} (hv : AEStronglyMeasurable v volume) {a s R : ℝ}
    (ha : 0 ≤ a) (hs : s < -2) (hR : 0 < R) (hb : ∀ z, ‖v z‖ ≤ a * tail s R ‖z‖) :
    eLpNorm v 1 volume ≤ ENNReal.ofReal (a * (2 * Real.pi * (R ^ (s + 2) / (-(s + 2))))) := by
  refine (eLpNorm_mono_real hv hb).trans (le_of_eq ?_)
  have hnn : ∀ z : ℂ, 0 ≤ a * tail s R ‖z‖ := fun z => mul_nonneg ha (tail_nonneg hR.le _)
  rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_tail hs hR, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((integrable_tail hs hR).const_mul a)
      (Eventually.of_forall hnn)]
  · exact lintegral_congr fun z => Real.eNorm_of_nonneg (hnn z)
  · exact (measurable_const.mul ((measurable_tail s R).comp measurable_norm)).aestronglyMeasurable

theorem rpow_tail {s R : ℝ} (hR : 0 < R) {q : ℝ} (hq : 0 < q) (r : ℝ) :
    tail s R r ^ q = tail (s * q) R r := by
  by_cases h : R ≤ r
  · rw [tail_of_le h, tail_of_le h, ← Real.rpow_mul (hR.le.trans h)]
  · unfold tail
    rw [indicator_of_notMem (show r ∉ Ici R from h), indicator_of_notMem (show r ∉ Ici R from h),
      Real.zero_rpow hq.ne']

/-- **Polar integration, `L^{3/2}`**: `|v| ≤ a r^s 1_{r ≥ R}` with `s < -4/3` gives
`‖v‖_{3/2} ≤ a (2π/(-(3s/2+2)))^{2/3} R^{s+4/3}`. -/
theorem eLpNorm_three_halves_le_of_tail {v : ℂ → ℂ} (hv : AEStronglyMeasurable v volume)
    {a s R : ℝ} (ha : 0 ≤ a) (hs : s < -4 / 3) (hR : 0 < R)
    (hb : ∀ z, ‖v z‖ ≤ a * tail s R ‖z‖) :
    eLpNorm v (3 / 2) volume ≤
      ENNReal.ofReal (a * (2 * Real.pi / (-(s * (3 / 2) + 2))) ^ (2 / 3 : ℝ) *
        R ^ (s + 4 / 3)) := by
  set g : ℂ → ℝ := fun z => a * tail s R ‖z‖ with hg
  have hgnn : ∀ z, 0 ≤ g z := fun z => mul_nonneg ha (tail_nonneg hR.le _)
  have hgm : AEStronglyMeasurable g volume := by
    have : Measurable (tail s R) := by
      unfold tail
      exact (measurable_id.pow_const s).indicator measurableSet_Ici
    exact (measurable_const.mul (this.comp measurable_norm)).aestronglyMeasurable
  refine (eLpNorm_mono_real hv hb).trans ?_
  have hq : (0 : ℝ) < 3 / 2 := by norm_num
  have h1 := eLpNorm_norm_rpow (p := 1) (μ := volume) g hgm hq
  have h32 : (1 : ℝ≥0∞) * ENNReal.ofReal (3 / 2) = 3 / 2 := by
    rw [one_mul, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h32] at h1
  have hgL : eLpNorm g (3 / 2) volume =
      eLpNorm (fun z => ‖g z‖ ^ (3 / 2 : ℝ)) 1 volume ^ (2 / 3 : ℝ) := by
    rw [h1, ← ENNReal.rpow_mul]
    norm_num
  have hpt : ∀ z, ‖(fun z => ‖g z‖ ^ (3 / 2 : ℝ)) z‖ ≤
      a ^ (3 / 2 : ℝ) * tail (s * (3 / 2)) R ‖z‖ := by
    intro z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg (hgnn z),
      hg, Real.mul_rpow ha (tail_nonneg hR.le _), rpow_tail hR hq]
  have hm2 : AEStronglyMeasurable (fun z => ‖g z‖ ^ (3 / 2 : ℝ)) volume :=
    (hgm.norm.aemeasurable.pow_const _).aestronglyMeasurable
  have hL1 := eLpNorm_one_le_of_tail (v := fun z => ((‖g z‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ))
    (by exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hm2))
    (s := s * (3 / 2)) (Real.rpow_nonneg ha _) (by linarith) hR (fun z => by simpa using hpt z)
  have hc : eLpNorm (fun z => ((‖g z‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ)) 1 volume =
      eLpNorm (fun z => ‖g z‖ ^ (3 / 2 : ℝ)) 1 volume :=
    eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm2) hm2
      (Eventually.of_forall fun z => by simp)
  rw [hc] at hL1
  rw [hgL]
  have hneg : 0 < -(s * (3 / 2) + 2) := by linarith
  calc eLpNorm (fun z => ‖g z‖ ^ (3 / 2 : ℝ)) 1 volume ^ (2 / 3 : ℝ)
      ≤ (ENNReal.ofReal (a ^ (3 / 2 : ℝ) *
          (2 * Real.pi * (R ^ (s * (3 / 2) + 2) / (-(s * (3 / 2) + 2)))))) ^ (2 / 3 : ℝ) :=
        ENNReal.rpow_le_rpow hL1 (by norm_num)
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        have hK : 0 ≤ 2 * Real.pi / (-(s * (3 / 2) + 2)) := by positivity
        have hRe : 0 ≤ R ^ (s * (3 / 2) + 2) := Real.rpow_nonneg hR.le _
        rw [show 2 * Real.pi * (R ^ (s * (3 / 2) + 2) / (-(s * (3 / 2) + 2))) =
            2 * Real.pi / (-(s * (3 / 2) + 2)) * R ^ (s * (3 / 2) + 2) by ring,
          Real.mul_rpow (Real.rpow_nonneg ha _) (mul_nonneg hK hRe), Real.mul_rpow hK hRe,
          ← Real.rpow_mul ha, ← Real.rpow_mul hR.le]
        norm_num
        ring_nf

/-- The radial profile `1_{r ≤ ρ}`. -/
theorem integral_ball_profile {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z : ℂ, (Iic ρ).indicator (fun _ => (1 : ℝ)) ‖z‖ = Real.pi * ρ ^ 2 := by
  have := radial_integral_complex ((Iic ρ).indicator fun _ => (1 : ℝ)) 0
  simp only [sub_zero] at this
  rw [this]
  have he : ∀ r ∈ Ioi (0 : ℝ), r * (Iic ρ).indicator (fun _ => (1 : ℝ)) r =
      (Ioc 0 ρ).indicator id r := by
    intro r hr
    by_cases h : r ≤ ρ
    · rw [indicator_of_mem (show r ∈ Iic ρ from h), indicator_of_mem (show r ∈ Ioc 0 ρ from ⟨hr, h⟩)]; simp
    · rw [indicator_of_notMem (show r ∉ Iic ρ from h),
        indicator_of_notMem (show r ∉ Ioc 0 ρ from fun h' => h h'.2)]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le hρ.le]
  simp only [id]
  rw [integral_id]
  ring

/-- **Inner part**: `|h| ≤ M` and `h = 0` for `r > 2R` give `‖h‖_1 ≤ 4π M R²`. -/
theorem inner_eLpNorm_one_le {h : ℂ → ℂ} (hm : AEStronglyMeasurable h volume) {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 < R) (hb : ∀ z, ‖h z‖ ≤ M) (h0 : ∀ z, 2 * R < ‖z‖ → h z = 0) :
    eLpNorm h 1 volume ≤ ENNReal.ofReal (4 * Real.pi * M * R ^ 2) := by
  set φ : ℂ → ℝ := fun z => M * (Iic (2 * R)).indicator (fun _ => (1 : ℝ)) ‖z‖
  have hφ : ∀ z, ‖h z‖ ≤ φ z := by
    intro z
    by_cases hz : ‖z‖ ≤ 2 * R
    · simp [φ, indicator_of_mem (show ‖z‖ ∈ Iic (2 * R) from hz), hb z]
    · rw [h0 z (not_le.1 hz)]
      simp [φ, indicator_of_notMem (show ‖z‖ ∉ Iic (2 * R) from hz)]
  have hint : Integrable (fun z : ℂ => (Iic (2 * R)).indicator (fun _ => (1 : ℝ)) ‖z‖) := by
    have hI : IntegrableOn (fun r : ℝ => r * (Iic (2 * R)).indicator (fun _ => (1 : ℝ)) r)
        (Ioi 0) := by
      have h2 : IntegrableOn ((Ioc 0 (2 * R)).indicator fun r : ℝ => r) (Ioi 0) :=
        ((integrable_indicator_iff measurableSet_Ioc).2
          (continuous_id.integrableOn_Ioc)).integrableOn
      refine h2.congr_fun (fun r hr => ?_) measurableSet_Ioi
      by_cases h : r ≤ 2 * R
      · rw [indicator_of_mem (show r ∈ Iic (2 * R) from h),
          indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h⟩)]; simp
      · rw [indicator_of_notMem (show r ∉ Iic (2 * R) from h),
          indicator_of_notMem (show r ∉ Ioc 0 (2 * R) from fun h' => h h'.2)]; simp
    simpa using radial_integrable_complex _ 0 hI
  have hφnn : ∀ z, 0 ≤ φ z := fun z => mul_nonneg hM (indicator_nonneg (fun _ _ => zero_le_one) _)
  refine (eLpNorm_mono_real hm hφ).trans (le_of_eq ?_)
  rw [eLpNorm_one_eq_lintegral_eNorm,
    show ∫⁻ z, ‖φ z‖ₑ = ∫⁻ z, ENNReal.ofReal (φ z) from
      lintegral_congr fun z => Real.eNorm_of_nonneg (hφnn z),
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul M) (Eventually.of_forall hφnn)]
  · rw [integral_const_mul, integral_ball_profile (by positivity)]
    ring_nf
  · exact (hint.const_mul M).aestronglyMeasurable

/-! ### The phase factor and the identity (ibp) -/

/-- The planar phase factor `E_k = exp (kF - conj (kF))` (the chart reading of
`HolChartFamily.phaseFactor`). -/
def phase (F : ℂ → ℂ) (k z : ℂ) : ℂ := cexp (k * F z - conj (k * F z))

theorem norm_phase (F : ℂ → ℂ) (k z : ℂ) : ‖phase F k z‖ = 1 := by
  unfold phase
  rw [Complex.norm_exp]
  simp

theorem hasFDerivAt_phase {F : ℂ → ℂ} {k z : ℂ} (hF : DifferentiableAt ℂ F z) :
    HasFDerivAt (phase F k)
      (wirtingerPartsCLM (phase F k z * (k * deriv F z))
        (phase F k z * (-conj (k * deriv F z)))) z := by
  have hkF : DifferentiableAt ℂ (fun w => k * F w) z := hF.const_mul k
  have hd : deriv (fun w => k * F w) z = k * deriv F z := deriv_const_mul _ hF
  have h1 : HasFDerivAt (fun w => k * F w) (wirtingerPartsCLM (k * deriv F z) 0) z := by
    refine (hkF.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext1 v
    simp [hd, mul_comm]
  have h2 := hasFDerivAt_conj_comp hkF
  rw [hd] at h2
  have h3 := (h1.sub h2).cexp
  refine h3.congr_fderiv ?_
  ext1 v
  simp only [smul_apply, sub_apply, Pi.sub_apply,
    wirtingerPartsCLM_apply, smul_eq_mul, phase]
  ring

theorem differentiableAt_phase {F : ℂ → ℂ} {k z : ℂ} (hF : DifferentiableAt ℂ F z) :
    DifferentiableAt ℝ (phase F k) z :=
  (hasFDerivAt_phase hF).differentiableAt

/-- `∂ E_k = k F' E_k`. -/
theorem dz_phase {F : ℂ → ℂ} {k z : ℂ} (hF : DifferentiableAt ℂ F z) :
    dz (phase F k) z = k * deriv F z * phase F k z := by
  rw [(dz_dzbar_of_fderiv_eq (hasFDerivAt_phase (k := k) hF).fderiv).1]
  ring

/-- Product rule: `∂(E_k v) = E_k ∂v + k F' E_k v`. -/
theorem dz_phase_mul {F v : ℂ → ℂ} {k z : ℂ} (hF : DifferentiableAt ℂ F z)
    (hv : DifferentiableAt ℝ v z) :
    dz (fun w => phase F k w * v w) z = phase F k z * dz v z + k * deriv F z * phase F k z * v z := by
  rw [dz_mul (differentiableAt_phase hF) hv, dz_phase hF]

/-- **The identity (ibp)**: if `k F' v = g` at `z`, then `E_k g = ∂(E_k v) - E_k ∂v` at `z`. -/
theorem phase_mul_eq_ibp {F v g : ℂ → ℂ} {k z : ℂ} (hF : DifferentiableAt ℂ F z)
    (hv : DifferentiableAt ℝ v z) (hg : k * deriv F z * v z = g z) :
    phase F k z * g z = dz (fun w => phase F k w * v w) z - phase F k z * dz v z := by
  rw [dz_phase_mul hF hv, ← hg]
  ring

/-- For a holomorphic `τ`, `∂τ = τ'`. -/
theorem dz_of_differentiableAt {τ : ℂ → ℂ} {z : ℂ} (hτ : DifferentiableAt ℂ τ z) :
    dz τ z = deriv τ z := by
  have h := dz_comp (f := id) (τ := τ) (differentiableAt_id) hτ
  have hid : dz (id : ℂ → ℂ) (τ z) = 1 := by
    simp [dz]
  rw [hid, mul_one] at h
  simpa using h

/-! ### Pointwise bounds on the form `v = g/(kF')` -/

/-- The form `v = g · (k F')⁻¹`. -/
def ibpForm (F g : ℂ → ℂ) (k : ℂ) (w : ℂ) : ℂ := g w * (k⁻¹ * (deriv F w)⁻¹)

theorem mul_ibpForm {F g : ℂ → ℂ} {k z : ℂ} (hk : k ≠ 0) (hFz : deriv F z ≠ 0 ∨ g z = 0) :
    k * deriv F z * ibpForm F g k z = g z := by
  unfold ibpForm
  rcases hFz with h | h
  · field_simp
  · rw [h]; ring

/-- **Pointwise bounds**: at `z` with `r = |z| > 0`, from `|g| ≤ M`, `|∂g| ≤ M₁/r`,
`|1/F'| ≤ c r^{1-D}`, `|(1/F')'| ≤ c r^{-D}` one gets `|v| ≤ |k|⁻¹ M c r^{1-D}` and
`|∂v| ≤ |k|⁻¹ (M₁ + M) c r^{-D}`. -/
theorem ibpForm_bounds {F g : ℂ → ℂ} {k z : ℂ} {M M₁ c D : ℝ} (hz : 0 < ‖z‖)
    (hg : DifferentiableAt ℝ g z) (hinv : DifferentiableAt ℂ (fun w => (deriv F w)⁻¹) z)
    (hgM : ‖g z‖ ≤ M) (hgM₁ : ‖dz g z‖ ≤ M₁ * ‖z‖⁻¹)
    (hc1 : ‖(deriv F z)⁻¹‖ ≤ c * ‖z‖ ^ (1 - D))
    (hc2 : ‖deriv (fun w => (deriv F w)⁻¹) z‖ ≤ c * ‖z‖ ^ (-D)) (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁) :
    DifferentiableAt ℝ (ibpForm F g k) z ∧
    ‖ibpForm F g k z‖ ≤ ‖k‖⁻¹ * (M * c) * ‖z‖ ^ (1 - D) ∧
    ‖dz (ibpForm F g k) z‖ ≤ ‖k‖⁻¹ * ((M₁ + M) * c) * ‖z‖ ^ (-D) := by
  have hinvR : DifferentiableAt ℝ (fun w => (deriv F w)⁻¹) z := hinv.restrictScalars ℝ
  have hcR : DifferentiableAt ℝ (fun w => k⁻¹ * (deriv F w)⁻¹) z :=
    (differentiableAt_const _).mul hinvR
  have hdiff : DifferentiableAt ℝ (ibpForm F g k) z := hg.mul hcR
  refine ⟨hdiff, ?_, ?_⟩
  · unfold ibpForm
    rw [norm_mul, norm_mul, norm_inv]
    have hk : 0 ≤ ‖k‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    calc ‖g z‖ * (‖k‖⁻¹ * ‖(deriv F z)⁻¹‖) ≤ M * (‖k‖⁻¹ * (c * ‖z‖ ^ (1 - D))) := by
          gcongr
      _ = _ := by ring
  · have hd : dz (fun w => k⁻¹ * (deriv F w)⁻¹) z = k⁻¹ * deriv (fun w => (deriv F w)⁻¹) z := by
      rw [dz_of_differentiableAt (hinv.const_mul _), deriv_const_mul _ hinv]
    have hD : dz (ibpForm F g k) z =
        g z * (k⁻¹ * deriv (fun w => (deriv F w)⁻¹) z) + dz g z * (k⁻¹ * (deriv F z)⁻¹) := by
      unfold ibpForm
      rw [dz_mul hg hcR, hd]
    rw [hD]
    have hk : 0 ≤ ‖k‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    have hr : ‖z‖ ^ (1 - D) * ‖z‖⁻¹ = ‖z‖ ^ (-D) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hz]; ring_nf
    have hc : 0 ≤ c := by
      have := (norm_nonneg _).trans hc1
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hz _)
    calc ‖g z * (k⁻¹ * deriv (fun w => (deriv F w)⁻¹) z) + dz g z * (k⁻¹ * (deriv F z)⁻¹)‖
        ≤ ‖g z‖ * (‖k‖⁻¹ * ‖deriv (fun w => (deriv F w)⁻¹) z‖) +
            ‖dz g z‖ * (‖k‖⁻¹ * ‖(deriv F z)⁻¹‖) := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp [norm_inv]
      _ ≤ M * (‖k‖⁻¹ * (c * ‖z‖ ^ (-D))) + M₁ * ‖z‖⁻¹ * (‖k‖⁻¹ * (c * ‖z‖ ^ (1 - D))) := by
          gcongr
      _ = ‖k‖⁻¹ * ((M₁ + M) * c) * ‖z‖ ^ (-D) := by
          rw [← hr]; ring

/-! ### The planar outer estimate -/

/-- **Planar core of the integration by parts.** Let `g` (the cut-off datum `χ f`) vanish on the
open set where `|z| < R` or `z ∉ K` (`K` closed); at every remaining point let
`|g| ≤ M`, `|∂g| ≤ M₁/r`, `|1/F'| ≤ c r^{1-D}`, `|(1/F')'| ≤ c r^{-D}` with the obvious
differentiability. Then for `D > 7/3`, `k ≠ 0` and `v = g/(kF')`:
* `E_k g = ∂(E_k v) - E_k ∂v` everywhere;
* `‖v‖_{3/2} ≤ |k|⁻¹ M c (2π/((3D-7)/2))^{2/3} R^{7/3-D}`;
* `‖∂v‖_1 ≤ |k|⁻¹ (M₁+M) c · 2π R^{2-D}/(D-2)`. -/
theorem outer_ibp_estimates {F g : ℂ → ℂ} {K : Set ℂ} (hK : IsClosed K) {k : ℂ} (hk : k ≠ 0)
    {M M₁ c D R : ℝ} (hD : 7 / 3 < D) (hR : 0 < R) (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁) (hc : 0 ≤ c)
    (hg0 : ∀ z, (‖z‖ < R ∨ z ∉ K) → g z = 0)
    (hF : ∀ z ∈ K, R ≤ ‖z‖ → DifferentiableAt ℂ F z ∧ deriv F z ≠ 0 ∧
      DifferentiableAt ℂ (fun w => (deriv F w)⁻¹) z ∧ DifferentiableAt ℝ g z ∧
      ‖g z‖ ≤ M ∧ ‖dz g z‖ ≤ M₁ * ‖z‖⁻¹ ∧ ‖(deriv F z)⁻¹‖ ≤ c * ‖z‖ ^ (1 - D) ∧
      ‖deriv (fun w => (deriv F w)⁻¹) z‖ ≤ c * ‖z‖ ^ (-D))
    (hvm : AEStronglyMeasurable (ibpForm F g k) volume)
    (hdvm : AEStronglyMeasurable (dz (ibpForm F g k)) volume) :
    (∀ z, phase F k z * g z =
        dz (fun w => phase F k w * ibpForm F g k w) z - phase F k z * dz (ibpForm F g k) z) ∧
    eLpNorm (ibpForm F g k) (3 / 2) volume ≤
      ENNReal.ofReal (‖k‖⁻¹ * (M * c) * (2 * Real.pi / (-((1 - D) * (3 / 2) + 2))) ^ (2 / 3 : ℝ) *
        R ^ (7 / 3 - D)) ∧
    eLpNorm (dz (ibpForm F g k)) 1 volume ≤
      ENNReal.ofReal (‖k‖⁻¹ * ((M₁ + M) * c) * (2 * Real.pi * (R ^ (2 - D) / (D - 2)))) := by
  have hO : IsOpen ({z : ℂ | ‖z‖ < R} ∪ Kᶜ) :=
    (isOpen_lt continuous_norm continuous_const).union hK.isOpen_compl
  have hv0 : ∀ z, (‖z‖ < R ∨ z ∉ K) → ibpForm F g k z = 0 := fun z hz => by
    simp [ibpForm, hg0 z hz]
  have hev : ∀ z, (‖z‖ < R ∨ z ∉ K) → ibpForm F g k =ᶠ[𝓝 z] fun _ => 0 := fun z hz =>
    Filter.eventually_of_mem (hO.mem_nhds hz) fun w hw => hv0 w hw
  have hdv0 : ∀ z, (‖z‖ < R ∨ z ∉ K) → dz (ibpForm F g k) z = 0 := by
    intro z hz
    rw [dz_congr (hev z hz)]
    simp [dz]
  have hkpos : 0 ≤ ‖k‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  refine ⟨fun z => ?_, ?_, ?_⟩
  · by_cases hz : ‖z‖ < R ∨ z ∉ K
    · have hev' : (fun w => phase F k w * ibpForm F g k w) =ᶠ[𝓝 z] fun _ => 0 :=
        (hev z hz).mono fun w hw => by simp [hw]
      rw [hg0 z hz, hdv0 z hz, dz_congr hev']
      simp [dz]
    · push Not at hz
      obtain ⟨hFd, hF', hinv, hgd, hgM, hgM₁, hc1, hc2⟩ := hF z hz.2 hz.1
      exact phase_mul_eq_ibp hFd
        (ibpForm_bounds (hR.trans_le hz.1) hgd hinv hgM hgM₁ hc1 hc2 hM hM₁).1
        (mul_ibpForm hk (Or.inl hF'))
  · have hb : ∀ z, ‖ibpForm F g k z‖ ≤ ‖k‖⁻¹ * (M * c) * tail (1 - D) R ‖z‖ := by
      intro z
      by_cases hz : ‖z‖ < R ∨ z ∉ K
      · rw [hv0 z hz, norm_zero]
        exact mul_nonneg (mul_nonneg hkpos (mul_nonneg hM hc)) (tail_nonneg hR.le _)
      · push Not at hz
        obtain ⟨-, -, hinv, hgd, hgM, hgM₁, hc1, hc2⟩ := hF z hz.2 hz.1
        rw [tail_of_le hz.1]
        exact (ibpForm_bounds (hR.trans_le hz.1) hgd hinv hgM hgM₁ hc1 hc2 hM hM₁).2.1
    have := eLpNorm_three_halves_le_of_tail hvm
      (mul_nonneg hkpos (mul_nonneg hM hc)) (by linarith) hR hb
    rwa [show 1 - D + 4 / 3 = 7 / 3 - D by ring] at this
  · have hb : ∀ z, ‖dz (ibpForm F g k) z‖ ≤ ‖k‖⁻¹ * ((M₁ + M) * c) * tail (-D) R ‖z‖ := by
      intro z
      by_cases hz : ‖z‖ < R ∨ z ∉ K
      · rw [hdv0 z hz, norm_zero]
        exact mul_nonneg (mul_nonneg hkpos (mul_nonneg (add_nonneg hM₁ hM) hc))
          (tail_nonneg hR.le _)
      · push Not at hz
        obtain ⟨-, -, hinv, hgd, hgM, hgM₁, hc1, hc2⟩ := hF z hz.2 hz.1
        rw [tail_of_le hz.1]
        exact (ibpForm_bounds (hR.trans_le hz.1) hgd hinv hgM hgM₁ hc1 hc2 hM hM₁).2.2
    have := eLpNorm_one_le_of_tail hdvm
      (mul_nonneg hkpos (mul_nonneg (add_nonneg hM₁ hM) hc)) (by linarith) hR hb
    rwa [show -D + 2 = 2 - D by ring, show -(2 - D) = D - 2 by ring] at this

end DegeneratePhase

end PLaplaceGenus

#print axioms PLaplaceGenus.DegeneratePhase.eLpNorm_one_le_of_tail
#print axioms PLaplaceGenus.DegeneratePhase.eLpNorm_three_halves_le_of_tail
#print axioms PLaplaceGenus.DegeneratePhase.inner_eLpNorm_one_le
#print axioms PLaplaceGenus.DegeneratePhase.phase_mul_eq_ibp
#print axioms PLaplaceGenus.DegeneratePhase.ibpForm_bounds
#print axioms PLaplaceGenus.DegeneratePhase.outer_ibp_estimates
