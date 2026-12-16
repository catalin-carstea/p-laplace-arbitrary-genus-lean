import GaussianLocalizationChar
import GaussianLocalizationDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Gaussian localization, averaging step (Lemma 13, first half)

`gaussPhase F k z = exp (k F z - conj (k F z)) = exp (2 i Im (k F z))` and
`gaussCorr μ F G ν Fb Gb k = ∫ E_k G dμ - ∫ E_k Gb dν`.
If `|k|^s gaussCorr k` is bounded and tends to zero at infinity (`s < 2`), then the
Gaussian average gives `λ^s ∫ exp(-λ²|F|²) G dμ → 0`, provided `|Fb| ≥ m > 0` on the
boundary measure.
-/

open MeasureTheory Filter Topology Set

namespace PLaplaceGenus

/-- The oscillating factor `E_k = exp (k F - conj (k F))`. -/
noncomputable def gaussPhase {Z : Type*} (F : Z → ℂ) (k : ℂ) (z : Z) : ℂ :=
  Complex.exp (2 * Complex.I * (((k * F z).im : ℝ) : ℂ))

theorem gaussPhase_eq {Z : Type*} (F : Z → ℂ) (k : ℂ) (z : Z) :
    gaussPhase F k z = Complex.exp (k * F z - (starRingEnd ℂ) (k * F z)) := by
  unfold gaussPhase
  congr 1
  rw [Complex.sub_conj]
  push_cast
  ring

theorem norm_gaussPhase {Z : Type*} (F : Z → ℂ) (k : ℂ) (z : Z) :
    ‖gaussPhase F k z‖ = 1 := by
  unfold gaussPhase
  rw [Complex.norm_exp]
  simp

/-- The interior-minus-boundary correlation `I(k)`. -/
noncomputable def gaussCorr {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) (F G : Z → ℂ) (ν : Measure Y) (Fb Gb : Y → ℂ) (k : ℂ) : ℂ :=
  (∫ z, gaussPhase F k z * G z ∂μ) - ∫ y, gaussPhase Fb k y * Gb y ∂ν

theorem gaussian_density_integrable :
    Integrable (fun ζ : ℂ => Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) (volume : Measure ℂ) := by
  have h := (integrable_norm_rpow_neg_gauss (s := 0) (by norm_num)).const_mul Real.pi⁻¹
  refine h.congr (Eventually.of_forall fun ζ => ?_)
  simp

theorem continuous_gaussPhase_integral {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {F G : Z → ℂ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hC : ∀ z, ‖G z‖ ≤ C) :
    Continuous (fun k : ℂ => ∫ z, gaussPhase F k z * G z ∂μ) := by
  refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
  · intro k
    have : Measurable (fun z => gaussPhase F k z * G z) := by
      unfold gaussPhase; fun_prop
    exact this.aestronglyMeasurable
  · intro k
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul, norm_gaussPhase, one_mul]; exact hC z
  · refine Eventually.of_forall fun z => ?_
    unfold gaussPhase; fun_prop

theorem norm_gaussPhase_integral_le {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] (F G : Z → ℂ) {C : ℝ} (hC : ∀ z, ‖G z‖ ≤ C) (k : ℂ) :
    ‖∫ z, gaussPhase F k z * G z ∂μ‖ ≤ C * μ.real univ := by
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_gaussPhase, one_mul]; exact hC z

/-- Fubini plus the Gaussian characteristic function: the Gaussian average of
`k ↦ ∫ E_{λk} G dμ` is `∫ exp(-λ²|F|²) G dμ`. -/
theorem gaussian_average_phase {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {F G : Z → ℂ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hC : ∀ z, ‖G z‖ ≤ C) (lam : ℝ) :
    ∫ ζ : ℂ, (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • ∫ z, gaussPhase F (lam • ζ) z * G z ∂μ
      = ∫ z, Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) • G z ∂μ := by
  have hpt : ∀ z : Z, ∫ ζ : ℂ, (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) •
      (gaussPhase F (lam • ζ) z * G z) = Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) • G z := by
    intro z
    simp_rw [← smul_mul_assoc]
    rw [integral_mul_const]
    have h1 : ∀ ζ : ℂ, gaussPhase F (lam • ζ) z
        = Complex.exp (2 * Complex.I * ((ζ * ((lam : ℂ) * F z)).im : ℝ)) := by
      intro ζ
      unfold gaussPhase
      rw [Complex.real_smul, show (lam : ℂ) * ζ * F z = ζ * ((lam : ℂ) * F z) by ring]
    simp_rw [h1]
    rw [gaussian_charfun, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    push_cast
    ring_nf
  have hint : Integrable (Function.uncurry fun (ζ : ℂ) (z : Z) =>
      (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • (gaussPhase F (lam • ζ) z * G z))
      ((volume : Measure ℂ).prod μ) := by
    have hb : Integrable (fun p : ℂ × Z => (Real.pi⁻¹ * Real.exp (-‖p.1‖ ^ 2)) * C)
        ((volume : Measure ℂ).prod μ) :=
      gaussian_density_integrable.mul_prod (integrable_const C)
    refine hb.mono' ?_ (Eventually.of_forall fun p => ?_)
    · have : Measurable (Function.uncurry fun (ζ : ℂ) (z : Z) =>
          (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • (gaussPhase F (lam • ζ) z * G z)) := by
        unfold gaussPhase Function.uncurry; fun_prop
      exact this.aestronglyMeasurable
    · simp only [Function.uncurry, norm_smul, norm_mul, norm_gaussPhase, one_mul,
        Real.norm_of_nonneg (by positivity : 0 ≤ Real.pi⁻¹ * Real.exp (-‖p.1‖ ^ 2))]
      exact mul_le_mul_of_nonneg_left (hC p.2) (by positivity)
  simp_rw [← integral_smul]
  rw [integral_integral_swap hint]
  simp_rw [hpt]

theorem integrable_gaussian_average {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {F G : Z → ℂ} (hF : Measurable F) (hG : Measurable G) {C : ℝ}
    (hC : ∀ z, ‖G z‖ ≤ C) (lam : ℝ) :
    Integrable (fun ζ : ℂ => (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) •
      ∫ z, gaussPhase F (lam • ζ) z * G z ∂μ) (volume : Measure ℂ) := by
  have hc := (continuous_gaussPhase_integral μ hF hG hC).comp
    (continuous_const_smul lam : Continuous fun ζ : ℂ => lam • ζ)
  refine (gaussian_density_integrable.mul_const (C * μ.real univ)).mono'
    ((by fun_prop : Continuous fun ζ : ℂ => Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)).smul hc
      |>.aestronglyMeasurable) (Eventually.of_forall fun ζ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_gaussPhase_integral_le μ F G hC _) (by positivity)

/-- `λ^s exp(-m² λ²) → 0`. -/
theorem tendsto_rpow_mul_exp_neg_sq (s : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun lam : ℝ => lam ^ s * Real.exp (-(lam ^ 2 * m ^ 2))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / 2) (m ^ 2) (by positivity)).comp
    (tendsto_pow_atTop (α := ℝ) two_ne_zero)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with lam hlam
  simp only [Function.comp]
  rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam]
  congr 2
  · push_cast; ring
  · ring

/-- Tail estimate: where `|F| ≥ m > 0`, the Gaussian weight `exp(-λ²|F|²)` beats any power. -/
theorem gaussian_focus_tail {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    {F G : Z → ℂ} {C : ℝ} (hC : ∀ z, ‖G z‖ ≤ C) {m : ℝ} (hm : 0 < m)
    (hsep : ∀ᵐ z ∂μ, m ≤ ‖F z‖) (s : ℝ) :
    Tendsto (fun lam : ℝ => lam ^ s • ∫ z, Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) • G z ∂μ)
      atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_exp_neg_sq s hm).mul_const (C * μ.real univ)
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with lam hlam
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hlam s), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hlam s)
  have h1 : ∀ᵐ z ∂μ, ‖Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) • G z‖
      ≤ Real.exp (-(lam ^ 2 * m ^ 2)) * C := by
    filter_upwards [hsep] with z hz
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z)
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hC z) (norm_nonneg _) (Real.exp_pos _).le
    have : m ^ 2 ≤ ‖F z‖ ^ 2 := pow_le_pow_left₀ hm.le hz 2
    nlinarith [sq_nonneg lam]
  calc _ ≤ Real.exp (-(lam ^ 2 * m ^ 2)) * C * μ.real univ :=
        norm_integral_le_of_norm_le_const h1
    _ = _ := by ring

/-- **Averaging step of Lemma 13.**  If the correlation `I(k) = ∫ E_k G dμ - ∫ E_k Gb dν`
satisfies `|k|^s |I(k)| ≤ K` and `|k|^s |I(k)| → 0` at infinity, with `s < 2`, and the
boundary phase is separated from zero, then `λ^s ∫ exp(-λ²|F|²) G dμ → 0`. -/
theorem gaussian_focus_average {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {F G : Z → ℂ} {Fb Gb : Y → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hFb : Measurable Fb) (hGb : Measurable Gb) {C Cb : ℝ}
    (hC : ∀ z, ‖G z‖ ≤ C) (hCb : ∀ y, ‖Gb y‖ ≤ Cb)
    {m : ℝ} (hm : 0 < m) (hsep : ∀ᵐ y ∂ν, m ≤ ‖Fb y‖)
    {s K : ℝ} (hs : s < 2)
    (hK : ∀ k : ℂ, k ≠ 0 → ‖k‖ ^ s * ‖gaussCorr μ F G ν Fb Gb k‖ ≤ K)
    (hlim : Tendsto (fun k : ℂ => ‖k‖ ^ s * ‖gaussCorr μ F G ν Fb Gb k‖)
      (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun lam : ℝ => lam ^ s • ∫ z, Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) • G z ∂μ)
      atTop (𝓝 0) := by
  set Icorr := gaussCorr μ F G ν Fb Gb with hIcorr
  have hcont : Continuous Icorr :=
    (continuous_gaussPhase_integral μ hF hG hC).sub (continuous_gaussPhase_integral ν hFb hGb hCb)
  have hbd : ∀ k, ‖Icorr k‖ ≤ C * μ.real univ + Cb * ν.real univ := by
    intro k
    exact (norm_sub_le _ _).trans (add_le_add (norm_gaussPhase_integral_le μ F G hC k)
      (norm_gaussPhase_integral_le ν Fb Gb hCb k))
  have hdec := gaussian_average_decay hs Icorr hcont.measurable
    (K := max K (C * μ.real univ + Cb * ν.real univ))
    (fun k hk => (hK k hk).trans (le_max_left _ _)) (fun k => (hbd k).trans (le_max_right _ _))
    hlim
  have hav : ∀ lam : ℝ, ∫ ζ : ℂ, (Real.pi⁻¹ * Real.exp (-‖ζ‖ ^ 2)) • Icorr (lam • ζ)
      = (∫ z, Real.exp (-(lam ^ 2 * ‖F z‖ ^ 2)) • G z ∂μ)
        - ∫ y, Real.exp (-(lam ^ 2 * ‖Fb y‖ ^ 2)) • Gb y ∂ν := by
    intro lam
    rw [← gaussian_average_phase μ hF hG hC lam, ← gaussian_average_phase ν hFb hGb hCb lam,
      ← integral_sub]
    · simp only [hIcorr, gaussCorr, smul_sub]
    · exact integrable_gaussian_average μ hF hG hC lam
    · exact integrable_gaussian_average ν hFb hGb hCb lam
  have htail := gaussian_focus_tail ν hCb hm hsep s
  have hsum := hdec.add htail
  rw [zero_add] at hsum
  refine hsum.congr' (Eventually.of_forall fun lam => ?_)
  rw [hav, smul_sub, sub_add_cancel]

#print axioms gaussian_average_phase
#print axioms gaussian_focus_tail
#print axioms gaussian_focus_average

end PLaplaceGenus
