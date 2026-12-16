import HardyTrace
import Mathlib.Analysis.Calculus.Deriv.Prod

open MeasureTheory Set
open scoped ENNReal

namespace PLaplaceGenus

private noncomputable def halfPlaneMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

private noncomputable def traceLpPower (p : ℝ) (f : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ q, f q ^ p ∂halfPlaneMeasure) ^ (1 / p)

private theorem ofReal_threePointDifference_le (a b c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (|a - d| / t) ≤
      ENNReal.ofReal (|b - a| / t) + ENNReal.ofReal (|b - c| / t) + ENNReal.ofReal (|c - d| / t) := by
  have hsplit : a - d = ((a - b) + (b - c)) + (c - d) := by ring
  have habs : |a - d| ≤ |b - a| + |b - c| + |c - d| := by
    rw [hsplit, abs_sub_comm b a]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hquot := div_le_div_of_nonneg_right habs ht
  rw [add_div, add_div] at hquot
  exact (ENNReal.ofReal_le_ofReal hquot).trans
    (ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl))

set_option maxHeartbeats 800000 in
/-- The one-sided difference integral for the flat trace is bounded by
the two partial derivatives. The exponent on the increment is the one
for the boundary space (W^{1-1/p,p}) in dimension one. -/
theorem smoothTrace_fractionalDifference_le {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal (|u (0, y + t) - u (0, y)| / t) ^ p) ^ (1 / p) ≤
      (ENNReal.ofReal (p / (p - 1)) *
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal |fderiv ℝ u (t, y) (1, 0)| ^ p) ^ (1 / p)) +
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal |fderiv ℝ u (t, y) (0, 1)| ^ p) ^ (1 / p) +
      (ENNReal.ofReal (p / (p - 1)) *
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal |fderiv ℝ u (t, y) (1, 0)| ^ p) ^ (1 / p)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let A : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (|u q - u (0, q.2)| / q.1)
  let B : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (|u (q.1, q.2 + q.1) - u q| / q.1)
  let C : ℝ × ℝ → ℝ≥0∞ := fun q => A (q.1, q.2 + q.1)
  let D : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (|u (0, q.2 + q.1) - u (0, q.2)| / q.1)
  let G : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal |fderiv ℝ u q (1, 0)|
  let H : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal |fderiv ℝ u q (0, 1)|
  let factor := ENNReal.ofReal (p / (p - 1))
  have hum := hu.continuous.measurable
  have h0 : Measurable (fun q : ℝ × ℝ => u (0, q.2)) :=
    hum.comp (measurable_const.prodMk measurable_snd)
  have hshift : Measurable (fun q : ℝ × ℝ => (q.1, q.2 + q.1)) :=
    measurable_fst.prodMk (measurable_snd.add measurable_fst)
  have h0shift : Measurable (fun q : ℝ × ℝ => u (0, q.2 + q.1)) := h0.comp hshift
  have hA : Measurable A := by
    simpa only [A, Real.norm_eq_abs, Pi.sub_apply, Pi.div_apply, Function.comp_apply] using
      (((hum.sub h0).norm).div measurable_fst).ennreal_ofReal
  have hB : Measurable B := by
    simpa only [B, Real.norm_eq_abs, Pi.sub_apply, Pi.div_apply, Function.comp_apply] using
      ((((hum.comp hshift).sub hum).norm).div measurable_fst).ennreal_ofReal
  have hC : Measurable C := hA.comp hshift
  have hD : Measurable D := by
    simpa only [D, Real.norm_eq_abs, Pi.sub_apply, Pi.div_apply, Function.comp_apply] using
      (((h0shift.sub h0).norm).div measurable_fst).ennreal_ofReal
  have hG : Measurable G :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs.measurable.ennreal_ofReal
  have hH : Measurable H :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs.measurable.ennreal_ofReal
  have hnormal (t y : ℝ) :
      deriv (fun s : ℝ => u (s, y)) t = fderiv ℝ u (t, y) (1, 0) := by
    have hpair : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    have hh := (hu.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t hpair
    exact hh.deriv
  have htangent (t y : ℝ) :
      deriv (fun s : ℝ => u (t, s)) y = fderiv ℝ u (t, y) (0, 1) := by
    have hpair : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) y :=
      (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    have hh := (hu.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt y hpair
    exact hh.deriv
  have hVert : traceLpPower p A ≤ factor * traceLpPower p G := by
    unfold traceLpPower halfPlaneMeasure
    rw [lintegral_prod_symm _ (hA.pow_const p).aemeasurable,
      lintegral_prod_symm _ (hG.pow_const p).aemeasurable]
    have hmono : (∫⁻ y : ℝ, ∫⁻ t in Ioi (0 : ℝ), A (t, y) ^ p) ≤
        ∫⁻ y : ℝ, factor ^ p * ∫⁻ t in Ioi (0 : ℝ), G (t, y) ^ p := by
      refine lintegral_mono fun y => ?_
      have hs : ContDiff ℝ 1 (fun t : ℝ => u (t, y)) := hu.comp (contDiff_id.prodMk contDiff_const)
      have hv := normalDifference_lintegral_le hs hp
      simp only [hnormal] at hv
      have hpower := ENNReal.rpow_le_rpow hv hp₀.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp₀.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hpower
      exact hpower
    have hCfin : factor ^ p ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hp₀.le ENNReal.ofReal_lt_top.ne).ne
    rw [lintegral_const_mul' _ _ hCfin] at hmono
    refine (ENNReal.rpow_le_rpow hmono (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp₀.ne', ENNReal.rpow_one]
  have hHor : traceLpPower p B ≤ traceLpPower p H := by
    unfold traceLpPower halfPlaneMeasure
    rw [lintegral_prod _ (hB.pow_const p).aemeasurable,
      lintegral_prod _ (hH.pow_const p).aemeasurable]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    have hs : ContDiff ℝ 1 (fun y : ℝ => u (t, y)) := hu.comp (contDiff_const.prodMk contDiff_id)
    have hh := tangentialDifference_lintegral_le hs hp.le ht
    simpa only [B, H, htangent] using hh
  have hShift : traceLpPower p C = traceLpPower p A := by
    unfold traceLpPower halfPlaneMeasure
    rw [lintegral_prod _ (hC.pow_const p).aemeasurable,
      lintegral_prod _ (hA.pow_const p).aemeasurable]
    congr 1
    exact lintegral_congr fun t => lintegral_add_right_eq_self (fun y => A (t, y) ^ p) t
  have htri : ∀ᵐ q ∂halfPlaneMeasure, D q ≤ (C + B + A) q := by
    have hpos : MeasurableSet {q : ℝ × ℝ | 0 < q.1} := measurableSet_lt measurable_const measurable_fst
    have ht : ∀ᵐ q ∂halfPlaneMeasure, 0 < q.1 :=
      (Measure.ae_prod_iff_ae_ae hpos).2 (by
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
          with t ht using Filter.Eventually.of_forall fun _ => ht)
    filter_upwards [ht] with q hq
    exact ofReal_threePointDifference_le (u (0, q.2 + q.1)) (u (q.1, q.2 + q.1))
      (u q) (u (0, q.2)) hq.le
  have hbound : traceLpPower p D ≤ factor * traceLpPower p G + traceLpPower p H +
      factor * traceLpPower p G := calc
    _ ≤ traceLpPower p (C + B + A) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae (htri.mono fun _ hq => ENNReal.rpow_le_rpow hq hp₀.le))
        (one_div_nonneg.mpr hp₀.le)
    _ ≤ traceLpPower p C + traceLpPower p B + traceLpPower p A :=
      (ENNReal.lintegral_Lp_add_le (hC.add hB).aemeasurable hA.aemeasurable hp.le).trans
        (add_le_add (ENNReal.lintegral_Lp_add_le hC.aemeasurable hB.aemeasurable hp.le) le_rfl)
    _ ≤ _ := by rw [hShift]; exact add_le_add (add_le_add hVert hHor) hVert
  unfold traceLpPower halfPlaneMeasure at hbound
  rwa [lintegral_prod _ (hD.pow_const p).aemeasurable,
    lintegral_prod _ (hG.pow_const p).aemeasurable,
    lintegral_prod _ (hH.pow_const p).aemeasurable] at hbound

end PLaplaceGenus

#print axioms PLaplaceGenus.smoothTrace_fractionalDifference_le
