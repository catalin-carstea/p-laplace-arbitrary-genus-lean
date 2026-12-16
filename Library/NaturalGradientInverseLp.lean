import NaturalGradientInverseTraceBound
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.L2Space

open Filter Set Function MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def inverseNaturalPower (p : ℝ) : E → E :=
  radialGradientPower ((((p - 2) / 2) + 1)⁻¹ - 1)

private theorem continuous_inverseNaturalPower {p : ℝ} (hp : 2 ≤ p) :
    Continuous (inverseNaturalPower (E := E) p) := by
  apply continuous_radialGradientPower
  linarith [inv_pos.mpr (show 0 < (p - 2) / 2 + 1 by linarith)]

private theorem norm_inverseNaturalPower_rpow {p : ℝ} (hp : 2 ≤ p) (x : E) :
    ‖inverseNaturalPower p x‖ ^ p = ‖x‖ ^ (2 : ℝ) := by
  have hs : 0 < (p - 2) / 2 + 1 := by linarith
  have hb : -1 < (((p - 2) / 2) + 1)⁻¹ - 1 := by linarith [inv_pos.mpr hs]
  rw [inverseNaturalPower, norm_radialGradientPower_of_neg_one_lt hb, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  field_simp [hs.ne']
  ring

omit [InnerProductSpace ℝ E] in
private theorem eNorm_rpow_eq_ofReal (x : E) {t : ℝ} (ht : 0 ≤ t) :
    ‖x‖ₑ ^ t = ENNReal.ofReal (‖x‖ ^ t) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ht]

/-- Inverting the natural-gradient power sends square-integrable values
to p-integrable ordinary gradients. -/
theorem memLp_inverseNaturalPower {p : ℝ} (hp : 2 ≤ p) {f : X → E} (hf : MemLp f 2 μ) :
    MemLp (inverseNaturalPower p ∘ f) (ENNReal.ofReal p) μ := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hm := (continuous_inverseNaturalPower hp).comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hnorm : eLpNorm (inverseNaturalPower p ∘ f) (ENNReal.ofReal p) μ < ⊤ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ ENNReal.ofReal_ne_top hm).2
    rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
    have he : (∫⁻ x, ‖inverseNaturalPower p (f x)‖ₑ ^ p ∂μ) =
        ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
      apply lintegral_congr
      intro x
      rw [eNorm_rpow_eq_ofReal (inverseNaturalPower p (f x)) (show 0 ≤ p by linarith),
        eNorm_rpow_eq_ofReal (f x) (show (0 : ℝ) ≤ 2 by norm_num), norm_inverseNaturalPower_rpow hp]
    change (∫⁻ x, ‖inverseNaturalPower p (f x)‖ₑ ^ p ∂μ) < ⊤
    rw [he]
    simpa only [ENNReal.toReal_ofNat] using
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by simp) hf.eLpNorm_lt_top
  exact hnorm

/-- The inverse substitution is continuous from L² natural values to Lᵖ
ordinary values. This includes critical values. -/
theorem tendsto_inverseNaturalPower_Lp {I : Type*} {l : Filter I}
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {f : I → Lp E 2 μ} {g : Lp E 2 μ} (h : Tendsto f l (𝓝 g)) :
    Tendsto (fun i => (memLp_inverseNaturalPower hp (Lp.memLp (f i))).toLp _)
      l (𝓝 ((memLp_inverseNaturalPower hp (Lp.memLp g)).toLp _)) := by
  let P := ENNReal.ofReal p
  let s := (p - 2) / 2
  let C := (2 * (2 : ℝ) ^ s) ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hInv (x : E) : radialGradientPower s (inverseNaturalPower p x) = x := by
    have hb : -1 < (s + 1)⁻¹ - 1 := by linarith [inv_pos.mpr (show 0 < s + 1 by dsimp [s]; linarith)]
    have h := radialGradientPower_inverse hb x
    have he : (((s + 1)⁻¹ - 1 + 1)⁻¹ - 1) = s := by simp
    rwa [he] at h
  have hpoint (x y : E) : ‖inverseNaturalPower p y - inverseNaturalPower p x‖ ^ p ≤ C * ‖y - x‖ ^ 2 := by
    have h := norm_sub_rpow_le_sq_naturalGradient_sub hp (inverseNaturalPower p x) (inverseNaturalPower p y)
    change _ ≤ C * ‖radialGradientPower s (inverseNaturalPower p y) -
      radialGradientPower s (inverseNaturalPower p x)‖ ^ 2 at h
    simpa only [hInv] using h
  let F (i : I) := inverseNaturalPower p ∘ (f i : X → E)
  let G := inverseNaturalPower p ∘ (g : X → E)
  have hFm (i : I) : MemLp (F i) P μ := memLp_inverseNaturalPower hp (Lp.memLp (f i))
  have hGm : MemLp G P μ := memLp_inverseNaturalPower hp (Lp.memLp g)
  have hL2 : Tendsto (fun i => eLpNorm ((f i : X → E) - (g : X → E)) 2 μ) l (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).1 h
  have hp₀ : P ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (by linarith)
  have hpR : P.toReal = p := ENNReal.toReal_ofReal (by linarith)
  have hbound (i : I) : eLpNorm (F i - G) P μ ≤
      ((ENNReal.ofReal C) * (eLpNorm ((f i : X → E) - (g : X → E)) 2 μ) ^ (2 : ℝ)) ^ (1 / p) := by
    have h₂ : AEStronglyMeasurable ((f i : X → E) - (g : X → E)) μ :=
      ((Lp.memLp (f i)).sub (Lp.memLp g)).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ ENNReal.ofReal_ne_top
      (((hFm i).sub hGm).aestronglyMeasurable), hpR,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp) h₂,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
    norm_num only [one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    change ‖F i x - G x‖ₑ ^ p ≤ ENNReal.ofReal C * ‖f i x - g x‖ₑ ^ (2 : ℝ)
    rw [eNorm_rpow_eq_ofReal _ (show 0 ≤ p by linarith),
      eNorm_rpow_eq_ofReal _ (show (0 : ℝ) ≤ 2 by norm_num),
      ← ENNReal.ofReal_mul hC, Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (hpoint (g x) (f i x))
  have hright : Tendsto (fun i => ((ENNReal.ofReal C) *
      (eLpNorm ((f i : X → E) - (g : X → E)) 2 μ) ^ (2 : ℝ)) ^ (1 / p)) l (𝓝 0) := by
    have h₂ := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hL2
    have hMul := (ENNReal.continuous_const_mul (a := ENNReal.ofReal C) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp h₂
    have hR := (ENNReal.continuous_rpow_const (y := (1 / p))).continuousAt.tendsto.comp hMul
    have hpInv : 0 < 1 / p := by positivity
    change Tendsto (fun i => ((ENNReal.ofReal C) *
      (eLpNorm ((f i : X → E) - (g : X → E)) 2 μ) ^ (2 : ℝ)) ^ (1 / p)) l
        (𝓝 ((ENNReal.ofReal C * (0 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / p))) at hR
    rwa [ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 2 by norm_num),
      mul_zero, ENNReal.zero_rpow_of_pos hpInv] at hR
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hFm G hGm).2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright (fun _ => zero_le) hbound)

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_inverseNaturalPower_Lp
