import SurfaceOscillationPhase
import CauchyKernelIntegralNormTruncation
import CauchyTransformModulusRadial
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Planar oscillation estimates, uniform in a parameter (Lemma "Oscillation and compactness")

* `OscillatesOn l E B` : `∫ E k · 1_B h → 0` along `l` for every `h` integrable on `B`.
* `oscillatesOn_holomorphic_phase` : the holomorphic phase `exp (k F - conj (k F))` oscillates on a
  compact set inside the domain of holomorphy whose critical set is null (planar Riemann-Lebesgue).
* `eventually_uniform_oscillation` : for a kernel continuous on `A × B` (`A, B` compact), the
  oscillatory integrals `∫ K(z, ζ) 1_B(ζ) E_k(ζ) g(ζ) dζ` tend to zero uniformly in `z ∈ A`.
* `eventually_uniform_cauchy_oscillation` : the same for a Cauchy-type kernel `c (w - ζ)` with
  `‖c x‖ ≤ ‖x‖⁻¹`, uniformly in `w` in a compact set, by the continuous truncation of the kernel
  (error at most `2π δ sup |g|`, from `∫_{|x| ≤ δ} |x|⁻¹ = 2π δ`).
-/

open MeasureTheory Set Filter Topology Metric Bornology
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- `E k` **oscillates on `B` along `l`**: `∫ E k · 1_B h → 0` for every `h` integrable on `B`. -/
def OscillatesOn {κ : Type*} (l : Filter κ) (E : κ → ℂ → ℂ) (B : Set ℂ) : Prop :=
  ∀ h : ℂ → ℂ, IntegrableOn h B → Tendsto (fun k => ∫ ζ, E k ζ * B.indicator h ζ) l (𝓝 0)

/-- **Planar oscillation**: the holomorphic phase oscillates on a compact set inside the domain of
holomorphy with null critical set. -/
theorem oscillatesOn_holomorphic_phase {Fn : ℂ → ℂ} {U B : Set ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ Fn U) (hBU : B ⊆ U) (hB : IsCompact B)
    (hcrit : volume {w ∈ B | deriv Fn w = 0} = 0) :
    OscillatesOn (cobounded ℂ) (fun k w => Complex.exp (k * Fn w - conj (k * Fn w))) B :=
  fun _ hh => SurfacePhase.tendsto_integral_exp_holomorphic_phase hU hF hBU hB
    (hh.integrable_indicator hB.measurableSet) (fun _ hw => indicator_of_notMem hw _) hcrit

theorem integrable_indicator_of_continuousOn {G : Type*} [NormedAddCommGroup G] {B : Set ℂ}
    (hB : IsCompact B) {f : ℂ → G}
    (hf : ContinuousOn f B) : Integrable (B.indicator f) :=
  (integrable_indicator_iff hB.measurableSet).2 (hf.integrableOn_compact hB)

theorem mul_indicator_eq (B : Set ℂ) (a f : ℂ → ℂ) :
    (fun ζ => a ζ * B.indicator f ζ) = B.indicator fun ζ => a ζ * f ζ :=
  funext fun _ => (indicator_mul_right _ _ _).symm

/-- **Uniform oscillation for a continuous kernel.** -/
theorem eventually_uniform_oscillation {κ : Type*} {l : Filter κ} {E : κ → ℂ → ℂ}
    {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hE : ∀ k, ContinuousOn (E k) B)
    (hE1 : ∀ k, ∀ ζ ∈ B, ‖E k ζ‖ ≤ 1) (hosc : OscillatesOn l E B)
    {Kn : ℂ → ℂ → ℂ} (hK : ContinuousOn (fun p : ℂ × ℂ => Kn p.1 p.2) (A ×ˢ B))
    {g : ℂ → ℂ} (hg : ContinuousOn g B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ z ∈ A, ‖∫ ζ, Kn z ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ‖ ≤ ε := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hg
  set M' : ℝ := max M 0 + 1 with hM'def
  have hM' : 0 < M' := by positivity
  set V : ℝ := volume.real B with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  set η : ℝ := ε / 2 / (M' * (V + 1)) with hηdef
  have hη : 0 < η := by positivity
  have huc := (hA.prod hB).uniformContinuousOn_of_continuous hK
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  obtain ⟨t, htA, htfin, htcov⟩ := hA.finite_cover_balls hδ
  have hKx : ∀ x ∈ A, ContinuousOn (Kn x) B := fun x hx =>
    (hK.comp (continuous_const.prodMk continuous_id).continuousOn fun ζ hζ => ⟨hx, hζ⟩ :)
  have hint : ∀ k, ∀ x ∈ A,
      Integrable fun ζ => Kn x ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ := fun k x hx => by
    rw [mul_indicator_eq]
    exact integrable_indicator_of_continuousOn hB ((hKx x hx).mul ((hE k).mul hg))
  have hall : ∀ᶠ k in l, ∀ x ∈ t,
      ‖∫ ζ, Kn x ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ‖ ≤ ε / 2 := by
    rw [htfin.eventually_all]
    intro x hx
    have h := hosc (fun ζ => Kn x ζ * g ζ) (((hKx x (htA hx)).mul hg).integrableOn_compact hB)
    have h' : Tendsto (fun k => ∫ ζ, Kn x ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ) l (𝓝 0) := by
      refine h.congr fun k => integral_congr_ae (ae_of_all _ fun ζ => ?_)
      by_cases hζ : ζ ∈ B
      · simp only [indicator_of_mem hζ]; ring
      · simp only [indicator_of_notMem hζ, mul_zero]
    filter_upwards [Metric.tendsto_nhds.1 h' (ε / 2) (by positivity)] with k hk
    rw [dist_zero_right] at hk
    exact hk.le
  filter_upwards [hall] with k hk z hz
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (htcov hz)
  have hxA := htA hxt
  have hdiff : ‖(∫ ζ, Kn z ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ) -
      ∫ ζ, Kn x ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ‖ ≤ ε / 2 := by
    rw [← integral_sub (hint k z hz) (hint k x hxA)]
    refine (norm_integral_le_of_norm_le (g := B.indicator fun _ => η * M')
      (integrable_indicator_of_continuousOn hB (continuousOn_const (c := η * M')))
      (ae_of_all _ fun ζ => ?_)).trans ?_
    · by_cases hζ : ζ ∈ B
      · simp only [indicator_of_mem hζ]
        rw [← sub_mul, norm_mul, norm_mul]
        have hd : dist ((z, ζ) : ℂ × ℂ) (x, ζ) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact mem_ball.1 hzx
        have h1 := hδK (z, ζ) ⟨hz, hζ⟩ (x, ζ) ⟨hxA, hζ⟩ hd
        rw [dist_eq_norm] at h1
        have h2 := hE1 k ζ hζ
        have h3 : ‖g ζ‖ ≤ M' := (hM ζ hζ).trans (by rw [hM'def]; linarith [le_max_left M 0])
        calc ‖Kn z ζ - Kn x ζ‖ * (‖E k ζ‖ * ‖g ζ‖) ≤ η * (1 * M') := by gcongr
          _ = η * M' := by ring
      · simp only [indicator_of_notMem hζ, mul_zero, sub_zero, norm_zero, le_refl]
    · rw [integral_indicator_const _ hB.measurableSet, smul_eq_mul, ← hVdef]
      have h4 : V * (η * M') = ε / 2 * (V / (V + 1)) := by
        rw [hηdef]; field_simp
      rw [h4]
      have h5 : V / (V + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
  calc ‖∫ ζ, Kn z ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ‖
      = ‖((∫ ζ, Kn z ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ) -
          ∫ ζ, Kn x ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ) +
          ∫ ζ, Kn x ζ * B.indicator (fun ζ => E k ζ * g ζ) ζ‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hdiff (hk x hxt)
    _ = ε := add_halves ε

/-! ### Truncation of a Cauchy-type kernel -/

/-- The continuous truncation `(1 - χ(‖x‖/δ)) c x` of a kernel `c`. -/
def oscTruncKer (c : ℂ → ℂ) (δ : ℝ) (x : ℂ) : ℂ := (1 - (cutoff (‖x‖ / δ) : ℂ)) * c x

/-- The singular remainder `χ(‖x‖/δ) c x`. -/
def oscSingKer (c : ℂ → ℂ) (δ : ℝ) (x : ℂ) : ℂ := (cutoff (‖x‖ / δ) : ℂ) * c x

theorem oscTruncKer_add_oscSingKer (c : ℂ → ℂ) (δ : ℝ) (x : ℂ) :
    oscTruncKer c δ x + oscSingKer c δ x = c x := by
  unfold oscTruncKer oscSingKer; ring

theorem continuous_oscTruncKer {c : ℂ → ℂ} (hc : ContinuousOn c {0}ᶜ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (oscTruncKer c δ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hmem : ball (0 : ℂ) (δ / 2) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (by positivity)
    refine continuousAt_const.congr (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [hmem] with y hy
    have : cutoff (‖y‖ / δ) = 1 := by
      refine cutoff_of_le ?_
      rw [div_le_iff₀ hδ]
      have := mem_ball_zero_iff.1 hy
      linarith
    simp [oscTruncKer, this]
  · have hcx : ContinuousAt c x :=
      hc.continuousAt (isOpen_compl_singleton.mem_nhds hx)
    have hcut : Continuous fun y : ℂ => (1 : ℂ) - (cutoff (‖y‖ / δ) : ℂ) :=
      continuous_const.sub (Complex.continuous_ofReal.comp
        (cutoff_continuous.comp (continuous_norm.div_const δ)))
    exact hcut.continuousAt.mul hcx

/-- The profile `r ↦ r⁻¹ 1_{r ≤ δ}`. -/
def oscInvProfile (δ : ℝ) (r : ℝ) : ℝ := (Iic δ).indicator (fun r : ℝ => r⁻¹) r

theorem oscInvProfile_nonneg (δ : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ oscInvProfile δ r := by
  unfold oscInvProfile
  by_cases h : r ∈ Iic δ
  · rw [indicator_of_mem h]; exact inv_nonneg.2 hr
  · rw [indicator_of_notMem h]

theorem mul_oscInvProfile_eq (δ : ℝ) {r : ℝ} (hr : 0 < r) :
    r * oscInvProfile δ r = (Ioc 0 δ).indicator (fun _ => (1 : ℝ)) r := by
  unfold oscInvProfile
  by_cases h : r ≤ δ
  · rw [indicator_of_mem (show r ∈ Iic δ from h), indicator_of_mem (show r ∈ Ioc 0 δ from ⟨hr, h⟩),
      mul_inv_cancel₀ hr.ne']
  · rw [indicator_of_notMem (show r ∉ Iic δ from h),
      indicator_of_notMem (show r ∉ Ioc 0 δ from fun h' => h h'.2), mul_zero]

theorem integrableOn_mul_oscInvProfile (δ : ℝ) :
    IntegrableOn (fun r : ℝ => r * oscInvProfile δ r) (Ioi 0) := by
  have h : IntegrableOn ((Ioc 0 δ).indicator fun _ => (1 : ℝ)) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2
      (integrableOn_const measure_Ioc_lt_top.ne)).integrableOn
  exact h.congr_fun (fun r hr => (mul_oscInvProfile_eq δ hr).symm) measurableSet_Ioi

theorem integral_mul_oscInvProfile {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in Ioi (0 : ℝ), r * oscInvProfile δ r = δ := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => mul_oscInvProfile_eq δ hr),
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self]
  simp [hδ.le]

theorem integrable_oscInvProfile (δ : ℝ) (a : ℂ) :
    Integrable (fun z : ℂ => oscInvProfile δ ‖z - a‖) :=
  radial_integrable_complex _ a (integrableOn_mul_oscInvProfile δ)

theorem integral_oscInvProfile {δ : ℝ} (hδ : 0 < δ) (a : ℂ) :
    ∫ z : ℂ, oscInvProfile δ ‖z - a‖ = 2 * Real.pi * δ := by
  rw [radial_integral_complex, integral_mul_oscInvProfile hδ]

theorem norm_oscSingKer_le {c : ℂ → ℂ} (hcb : ∀ x, ‖c x‖ ≤ ‖x‖⁻¹) {δ : ℝ} (hδ : 0 < δ)
    (x : ℂ) : ‖oscSingKer c δ x‖ ≤ oscInvProfile δ ‖x‖ := by
  unfold oscSingKer oscInvProfile
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg _)]
  by_cases h : ‖x‖ ≤ δ
  · rw [indicator_of_mem (show ‖x‖ ∈ Iic δ from h)]
    calc cutoff (‖x‖ / δ) * ‖c x‖ ≤ 1 * ‖x‖⁻¹ :=
          mul_le_mul (cutoff_le_one _) (hcb x) (norm_nonneg _) zero_le_one
      _ = ‖x‖⁻¹ := one_mul _
  · rw [indicator_of_notMem (show ‖x‖ ∉ Iic δ from h),
      cutoff_of_ge (by rw [le_div_iff₀ hδ]; linarith [not_le.1 h])]
    simp

theorem measurable_oscSingKer {c : ℂ → ℂ} (hcm : Measurable c) (δ : ℝ) :
    Measurable (oscSingKer c δ) := by
  have : Measurable fun x : ℂ => cutoff (‖x‖ / δ) :=
    cutoff_continuous.measurable.comp (measurable_norm.div_const δ)
  unfold oscSingKer
  exact (Complex.measurable_ofReal.comp this).mul hcm

/-- **Uniform oscillation for a Cauchy-type kernel.** For `c` measurable, continuous off `0` and
with `‖c x‖ ≤ ‖x‖⁻¹`, the integrals `∫ c (w - ζ) 1_B(ζ) E_k(ζ) g(ζ) dζ` tend to zero uniformly for
`w` in a compact set. -/
theorem eventually_uniform_cauchy_oscillation {κ : Type*} {l : Filter κ} {E : κ → ℂ → ℂ}
    {W B : Set ℂ} (hW : IsCompact W) (hB : IsCompact B) (hE : ∀ k, ContinuousOn (E k) B)
    (hE1 : ∀ k, ∀ ζ ∈ B, ‖E k ζ‖ ≤ 1) (hosc : OscillatesOn l E B)
    {c : ℂ → ℂ} (hcm : Measurable c) (hcc : ContinuousOn c {0}ᶜ) (hcb : ∀ x, ‖c x‖ ≤ ‖x‖⁻¹)
    {g : ℂ → ℂ} (hg : ContinuousOn g B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ w ∈ W, ‖∫ ζ, c (w - ζ) * B.indicator (fun ζ => E k ζ * g ζ) ζ‖ ≤ ε := by
  obtain ⟨M, hM⟩ := hB.exists_bound_of_continuousOn hg
  set M' : ℝ := max M 0 + 1 with hM'def
  have hM' : 0 < M' := by positivity
  have hMM : M ≤ M' := by rw [hM'def]; linarith [le_max_left M 0]
  set δ : ℝ := ε / 2 / (2 * Real.pi * M') with hδdef
  have hδ : 0 < δ := by have := Real.pi_pos; positivity
  have hTc := continuous_oscTruncKer hcc hδ
  have hmain := eventually_uniform_oscillation (Kn := fun z ζ => oscTruncKer c δ (z - ζ))
    hW hB hE hE1 hosc (hTc.comp (continuous_fst.sub continuous_snd)).continuousOn hg
    (half_pos hε)
  filter_upwards [hmain] with k hk w hw
  obtain ⟨h, hhdef⟩ : ∃ h : ℂ → ℂ, h = B.indicator fun ζ => E k ζ * g ζ := ⟨_, rfl⟩
  rw [← hhdef] at hk ⊢
  have hhb : ∀ ζ, ‖h ζ‖ ≤ M' := by
    intro ζ
    by_cases hζ : ζ ∈ B
    · rw [hhdef, indicator_of_mem hζ, norm_mul]
      have h1 := hE1 k ζ hζ
      have h2 := (hM ζ hζ).trans hMM
      have h3 := norm_nonneg (g ζ)
      nlinarith
    · rw [hhdef, indicator_of_notMem hζ, norm_zero]; exact hM'.le
  have hhi : Integrable h := by
    rw [hhdef]; exact integrable_indicator_of_continuousOn hB ((hE k).mul hg)
  have i1 : Integrable fun ζ => oscTruncKer c δ (w - ζ) * h ζ := by
    rw [hhdef, mul_indicator_eq]
    exact integrable_indicator_of_continuousOn hB
      ((hTc.comp (continuous_const.sub continuous_id)).continuousOn.mul ((hE k).mul hg))
  have hbd : Integrable fun ζ : ℂ => M' * oscInvProfile δ ‖ζ - w‖ :=
    (integrable_oscInvProfile δ w).const_mul M'
  have hsb : ∀ ζ, ‖oscSingKer c δ (w - ζ) * h ζ‖ ≤ M' * oscInvProfile δ ‖ζ - w‖ := by
    intro ζ
    rw [norm_mul, mul_comm M', norm_sub_rev ζ w]
    exact mul_le_mul (norm_oscSingKer_le hcb hδ _) (hhb ζ) (norm_nonneg _)
      (oscInvProfile_nonneg _ (norm_nonneg _))
  have i2 : Integrable fun ζ => oscSingKer c δ (w - ζ) * h ζ := by
    refine Integrable.mono' hbd ?_ (ae_of_all _ hsb)
    exact (((measurable_oscSingKer hcm δ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
      hhi.aestronglyMeasurable
  have hsplit : (∫ ζ, c (w - ζ) * h ζ) = (∫ ζ, oscTruncKer c δ (w - ζ) * h ζ) +
      ∫ ζ, oscSingKer c δ (w - ζ) * h ζ := by
    rw [← integral_add i1 i2]
    congr 1
    funext ζ
    rw [← add_mul, oscTruncKer_add_oscSingKer]
  have hsing : ‖∫ ζ, oscSingKer c δ (w - ζ) * h ζ‖ ≤ ε / 2 := by
    refine (norm_integral_le_of_norm_le hbd (ae_of_all _ hsb)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_oscInvProfile hδ, hδdef]
    have := Real.pi_pos
    field_simp
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hk w hw) hsing
    _ = ε := add_halves ε

end PLaplaceGenus

#print axioms PLaplaceGenus.oscillatesOn_holomorphic_phase
#print axioms PLaplaceGenus.eventually_uniform_oscillation
#print axioms PLaplaceGenus.eventually_uniform_cauchy_oscillation
