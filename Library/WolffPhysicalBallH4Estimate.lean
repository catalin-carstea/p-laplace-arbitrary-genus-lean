import WolffAffineBallWkp
import WolffChartSemiclassicalEstimate

noncomputable section

set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Metric MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A pulled-back a.e. equality on a rescaled ball recovers the original a.e.
equality on the corresponding physical ball. -/
theorem eventuallyEq_of_affineDilation_ball
    (q : E) (h : ℝ) (hh : 0 < h) (r : ℝ) {F : Type*} {u v : E → F}
    (he : (u ∘ affineDilation q h) =ᵐ[(volume : Measure E).restrict (ball 0 r)]
      v ∘ affineDilation q h) :
    u =ᵐ[(volume : Measure E).restrict (ball q (h * r))] v := by
  let T := affineDilation q h
  let J := affineDilation (-(h⁻¹ • q)) h⁻¹
  have hJ (x : E) : J x = affineUndilation q h x := by
    change -(h⁻¹ • q) + h⁻¹ • x = h⁻¹ • (x - q)
    rw [smul_sub, sub_eq_add_neg, add_comm]
  have hJT : LeftInverse J T := fun x => (hJ (T x)).trans (affineUndilation_leftInverse q hh.ne' x)
  have hTJ : RightInverse J T := fun x => by
    rw [hJ]
    exact affineUndilation_rightInverse q hh.ne' x
  have hImg : J '' ball q (h * r) = ball 0 r := by
    rw [← affineDilation_image_ball_zero q h hh r, ← image_comp]
    rw [show J ∘ T = id from funext hJT, image_id]
  let m := ENNReal.ofReal (h⁻¹ ^ 2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (inv_ne_zero hh.ne'))).ne'
  have hMap : Measure.map J (m • (volume : Measure E).restrict (ball q (h * r))) =
      volume.restrict (ball 0 r) := by
    rw [affineDilation_volume_image (-(h⁻¹ • q)) h⁻¹ (inv_ne_zero hh.ne')
      _ isOpen_ball.measurableSet, hImg]
  rw [← hMap] at he
  have h := ae_of_ae_map (contDiff_affineDilation (-(h⁻¹ • q)) h⁻¹).continuous.measurable.aemeasurable he
  filter_upwards [(Measure.ae_ennreal_smul_measure_iff hm).mp h] with x hx
  change u (T (J x)) = v (T (J x)) at hx
  simpa only [hTJ x] using hx

/-- A rescaled H⁴ estimate gives the physical radius-h estimate with the
square data factor h⁴. Both orders of the weak affine data read are exact. -/
theorem exists_physicalBall_H4_of_rescaled_estimate
    (q : E) (h : ℝ) (hh : 0 < h) (C : ℝ) (hC : 0 ≤ C)
    (w : AffineSobolevSpace (ballOpens q (2 * h)) 0)
    (F : AffineSobolevSpace (ballOpens q (2 * h)) 2)
    (hLocal : ∀ (W : AffineSobolevSpace (ballOpens 0 2) 0)
        (Fhat : AffineSobolevSpace (ballOpens 0 2) 2),
      AffineWkpRead (affineDilation q h) h 0 w W →
      AffineWkpRead (affineDilation q h) h 2 F Fhat →
      ∃ Z : AffineSobolevSpace (ballOpens 0 1) 4,
        (Wkp.value 4 Z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens 0 1)]
          Wkp.value 0 W ∧ ‖Z‖ ≤ C * (‖W‖ + h ^ 2 * ‖Fhat‖)) :
    ∃ z : AffineSobolevSpace (ballOpens q h) 4,
      (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens q h)]
        Wkp.value 0 w ∧
      semiclassicalWkpNormSq h 4 z ≤ 2 * C ^ 2 *
        (semiclassicalWkpNormSq h 0 w + h ^ 4 * semiclassicalWkpNormSq h 2 F) := by
  let T := affineDilation q h
  have hI₂ : T '' (ballOpens 0 2 : Set E) = (ballOpens q (2 * h) : Set E) := by
    change T '' ball 0 2 = ball q (2 * h)
    rw [mul_comm 2 h]
    exact affineDilation_image_ball_zero q h hh 2
  have hI₁ : T '' (ballOpens 0 1 : Set E) = (ballOpens q h : Set E) := by
    change affineDilation q h '' ball 0 1 = ball q h
    have he := affineDilation_image_ball_zero q h hh 1
    rw [mul_one] at he
    exact he
  obtain ⟨W, hW⟩ := exists_affineWkpRead q h hh.ne' hI₂ 0 w
  obtain ⟨Fhat, hFhat⟩ := exists_affineWkpRead q h hh.ne' hI₂ 2 F
  obtain ⟨Z, hZ, hZN⟩ := hLocal W Fhat hW hFhat
  obtain ⟨z, _, hz, hzN⟩ := exists_affineUndilationWkp_semiclassicalNormSq q h hh hI₁ 4 Z
  have hRestr : ballOpens (0 : E) 1 ≤ ballOpens 0 2 := ball_subset_ball (by norm_num)
  have hWV := hW.value.filter_mono (ae_mono (Measure.restrict_mono_set volume hRestr))
  have hZT := hz.value.symm.trans (hZ.trans hWV)
  refine ⟨z, ?_, ?_⟩
  · change (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ball q h)] Wkp.value 0 w
    have he := eventuallyEq_of_affineDilation_ball q h hh 1 hZT
    rw [mul_one] at he
    exact he
  rw [hzN, ← hW.semiclassicalNormSq q h hh hI₂, ← hFhat.semiclassicalNormSq q h hh hI₂]
  have hb : ‖Z‖ ^ 2 ≤ (C * (‖W‖ + h ^ 2 * ‖Fhat‖)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hZN
  have hs : (C * (‖W‖ + h ^ 2 * ‖Fhat‖)) ^ 2 ≤
      2 * C ^ 2 * (‖W‖ ^ 2 + h ^ 4 * ‖Fhat‖ ^ 2) := by
    nlinarith [sq_nonneg (C * (‖W‖ - h ^ 2 * ‖Fhat‖))]
  calc
    _ ≤ h ^ 2 * (2 * C ^ 2 * (‖W‖ ^ 2 + h ^ 4 * ‖Fhat‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (hb.trans hs) (sq_nonneg h)
    _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.eventuallyEq_of_affineDilation_ball
#print axioms PLaplaceGenus.Wolff.exists_physicalBall_H4_of_rescaled_estimate
