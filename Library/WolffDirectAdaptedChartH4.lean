import WolffRescaledCoefficientPatch
import WolffPlanarSobolev
import WolffDilatedDistribution
import WolffSemiclassicalWkpNormBounds

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "Vol" => (volume : Measure E)

private theorem direct_h4_coordinateDivergence_congr {b b' : E → E} {x : E}
    (h : b =ᶠ[𝓝 x] b') : coordinateDivergence b x = coordinateDivergence b' x := by
  simp only [coordinateDivergence_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun q => b q i) =ᶠ[𝓝 x] fun q => b' q i :=
    h.mono fun q hq => congrArg (fun z : E => z i) hq
  rw [he.fderiv_eq]

private theorem direct_h4_testExpression_congr {U : Set E} (hU : IsOpen U)
    {A A' : E → G →L[ℝ] E} {b b' : E → E} {c c' : E → ℝ}
    (hA : EqOn A A' U) (hb : EqOn b b' U) (hc : EqOn c c' U)
    (φ : E → ℝ) {x : E} (hx : x ∈ U) :
    divergenceTestExpression A b c φ x = divergenceTestExpression A' b' c' φ x := by
  have hN : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  have hD₁ : (fun q => A q (fderiv ℝ φ q)) =ᶠ[𝓝 x] fun q => A' q (fderiv ℝ φ q) :=
    hN.mono fun q hq => congrArg (fun a : G →L[ℝ] E => a (fderiv ℝ φ q)) (hA hq)
  have hD₂ : (fun q => φ q • b q) =ᶠ[𝓝 x] fun q => φ q • b' q :=
    hN.mono fun q hq => congrArg (φ q • ·) (hb hq)
  rw [divergenceTestExpression, divergenceTestExpression,
    direct_h4_coordinateDivergence_congr hD₁, direct_h4_coordinateDivergence_congr hD₂, hc hx]

private theorem direct_h4_affine_ae {U V : Set E} (hU : MeasurableSet U) (q : E)
    (h : ℝ) (hh : 0 < h) (hUV : affineDilation q h '' U ⊆ V)
    {f g : E → ℝ} (hfg : f =ᵐ[(volume : Measure E).restrict V] g) :
    f ∘ affineDilation q h =ᵐ[(volume : Measure E).restrict U] g ∘ affineDilation q h := by
  have he := hfg.filter_mono (ae_mono (Measure.restrict_mono_set volume hUV))
  rw [← affineDilation_volume_image q h hh.ne' U hU] at he
  exact (Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh)).ne').mp
      (ae_of_ae_map (contDiff_affineDilation q h).continuous.measurable.aemeasurable he)

/-- Lift the actual L² value directly in the adapted chart, from the
scaled transpose equation on physical balls. Local coefficient bounds
suffice because the interior estimate extends the rescaled coefficients. -/
theorem exists_chart_H4_of_direct_scaled_distribution_of_margin
    {R lo hi M Czero Cdrift M₀ M₁ : ℝ} (hR : 2 < R)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hM : 0 ≤ M)
    (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω V : Opens E} {K₀ : Set E} {δ h : ℝ}, IsCompact K₀ →
        (Ω : Set E) ⊆ K₀ → (∀ q ∈ K₀, closedBall q δ ⊆ V) → 0 < h → 2 * h ≤ δ →
      ∀ (w : AffineSobolevSpace V 0) (F : AffineSobolevSpace V 2)
        (A : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ),
      (∀ q ∈ K₀, ballOpens q (2 * h) ≤ V →
        LocalRescaledDriftBounds R lo hi M Czero Cdrift M₀ M₁
          (A ∘ affineDilation q h) (fun y => h • b (affineDilation q h y))
          (fun y => h ^ 2 * c (affineDilation q h y))) →
      (∀ q ∈ K₀, ballOpens q (2 * h) ≤ V →
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens q (2 * h) →
        (∫ x in ballOpens q (2 * h), Wkp.value 0 w x * (h ^ 2 * divergenceTestExpression A b c φ x)) =
          ∫ x in ballOpens q (2 * h), Wkp.value 2 F x * φ x) →
      ∃ z : AffineSobolevSpace Ω 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(Vol).restrict Ω] (Wkp.value 0 w : E → ℝ) ∧
        semiclassicalWkpNormSq h 4 z ≤
          C * (semiclassicalWkpNormSq h 0 w + semiclassicalWkpNormSq h 2 F) := by
  obtain ⟨K, Kform, hPatch⟩ := exists_rescaledDriftBounds_of_local hR lo hi M Czero Cdrift M₀ M₁
  have hex := exists_chart_H4_of_uniform_dilatedDistribution_of_margin hlo hhi hM hZero hDrift K K Kform
  refine Exists.elim hex fun C hData => ?_
  refine ⟨C, hData.1, ?_⟩
  intro Ω V K₀ δ h hK₀ hΩK hMargin hh hSmall w F A b c hLocal hEq
  let t := (h ^ 2)⁻¹
  let F₀ : AffineSobolevSpace V 2 := t • F
  have hF₀ : (Wkp.value 2 F₀ : E → ℝ) =ᵐ[(Vol).restrict V] fun x => t * Wkp.value 2 F x := by
    rw [show F₀ = t • F from rfl, Wkp.value_smul]
    exact Lp.coeFn_smul t (Wkp.value 2 F)
  have hBall := hData.2 hK₀ hΩK hMargin hh hSmall w F₀ (by
    intro q hq hQV
    have hp := hPatch _ _ _ (hLocal q hq hQV)
    refine Exists.elim hp fun A' hA' => Exists.elim hA' fun b' hb' =>
      Exists.elim hb' fun c' hc' => ?_
    refine ⟨A', b', c', hc'.1, ?_⟩
    intro W Fhat hW hFhat φ hφ hφs
    let T := affineDilation q h
    have hImg : T '' ball (0 : E) 2 = ball q (2 * h) := by
      rw [mul_comm 2 h]
      exact affineDilation_image_ball_zero q h hh 2
    have hImgV : T '' ball (0 : E) 2 ⊆ (V : Set E) := hImg ▸ hQV
    let wVal : E → ℝ := Wkp.value 0 w
    let fVal : E → ℝ := Wkp.value 2 F₀
    have hWM : MemLp wVal 2 ((Vol).restrict (T '' ball (0 : E) 2)) :=
      (Lp.memLp (Wkp.value 0 w)).mono_measure (Measure.restrict_mono_set volume hImgV)
    have hFM : MemLp fVal 2 ((Vol).restrict (T '' ball (0 : E) 2)) :=
      (Lp.memLp (Wkp.value 2 F₀)).mono_measure (Measure.restrict_mono_set volume hImgV)
    have hEq₀ (η : E → ℝ) (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ T '' ball (0 : E) 2) :
        (∫ x in T '' ball (0 : E) 2, wVal x * divergenceTestExpression A b c η x) =
          ∫ x in T '' ball (0 : E) 2, fVal x * η x := by
      rw [hImg] at hηs ⊢
      have hs := hEq q hq hQV η hη hηs
      have he (x : E) :
          Wkp.value 0 w x * (h ^ 2 * divergenceTestExpression A b c η x) =
            h ^ 2 * (wVal x * divergenceTestExpression A b c η x) := by
        dsimp [wVal]
        ring
      simp_rw [he] at hs
      rw [integral_const_mul] at hs
      have hs' : h ^ 2 * (∫ x in ball q (2 * h), wVal x * divergenceTestExpression A b c η x) =
          ∫ x in ball q (2 * h), Wkp.value 2 F x * η x := hs
      calc
        _ = t * ∫ x in ball q (2 * h), Wkp.value 2 F x * η x := by
          rw [← hs', ← mul_assoc]
          simp [t, hh.ne']
        _ = _ := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hQV hF₀] with x hx
          change t * (Wkp.value 2 F x * η x) = Wkp.value 2 F₀ x * η x
          rw [hx, mul_assoc]
    have hRescale := affineDilation_distributionalEquation A b c wVal fVal q h hh.ne'
      (ball (0 : E) 2) isOpen_ball.measurableSet hWM hFM hEq₀
    have hRep {f g : E → ℝ}
        (hfg : f =ᵐ[(Vol).restrict (ballOpens q (2 * h))] g) :
        f ∘ T =ᵐ[(Vol).restrict (ballOpens 0 2)] g ∘ T :=
      direct_h4_affine_ae isOpen_ball.measurableSet q h hh
        (show T '' ball 0 2 ⊆ (ballOpens q (2 * h) : Set E) from hImg.le) hfg
    have hwT := hW.value.trans (hRep (Wkp.value_restrictL_ae hQV 0 w))
    have hfT := hFhat.value.trans (hRep (Wkp.value_restrictL_ae hQV 2 F₀))
    refine (integral_congr_ae ?_).trans ((hRescale.2.2 φ hφ hφs).trans (integral_congr_ae ?_))
    · filter_upwards [hwT, ae_restrict_mem (μ := volume) isOpen_ball.measurableSet] with x hx hxB
      have hTest := direct_h4_testExpression_congr isOpen_ball hc'.2.1 hc'.2.2.1 hc'.2.2.2 φ hxB
      change Wkp.value 0 W x * divergenceTestExpression A' b' c' φ x =
        wVal (T x) * divergenceTestExpression (A ∘ T) (fun y => h • b (T y))
          (fun y => h ^ 2 * c (T y)) φ x
      rw [hTest]
      exact congrArg (fun z : ℝ => z * _) hx
    · filter_upwards [hfT] with x hx
      change (h ^ 2 * Wkp.value 2 F₀ (T x)) * φ x = (h ^ 2 * Wkp.value 2 Fhat x) * φ x
      exact congrArg (fun z : ℝ => (h ^ 2 * z) * φ x) hx.symm)
  refine Exists.elim hBall fun z hz => ⟨z, hz.1, hz.2.trans_eq ?_⟩
  rw [show F₀ = t • F from rfl, semiclassicalWkpNormSq_smul]
  simp only [t]
  field_simp [hh.ne']


/-- Lift the actual L² value directly in the adapted chart, from the
scaled transpose equation on physical balls. Local coefficient bounds
suffice because the interior estimate extends the rescaled coefficients. -/
theorem exists_fixedChart_H4_of_direct_scaled_distribution
    {Ω V : Opens E} {K₀ : Set E} (hK₀ : IsCompact K₀)
    (hΩK : (Ω : Set E) ⊆ K₀) (hKV : K₀ ⊆ (V : Set E))
    {R lo hi M Czero Cdrift M₀ M₁ : ℝ} (hR : 2 < R)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hM : 0 ≤ M)
    (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (w : AffineSobolevSpace V 0) (F : AffineSobolevSpace V 2)
        (A : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ),
      (∀ q ∈ K₀, ballOpens q (2 * h) ≤ V →
        LocalRescaledDriftBounds R lo hi M Czero Cdrift M₀ M₁
          (A ∘ affineDilation q h) (fun y => h • b (affineDilation q h y))
          (fun y => h ^ 2 * c (affineDilation q h y))) →
      (∀ q ∈ K₀, ballOpens q (2 * h) ≤ V →
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens q (2 * h) →
        (∫ x in ballOpens q (2 * h), Wkp.value 0 w x * (h ^ 2 * divergenceTestExpression A b c φ x)) =
          ∫ x in ballOpens q (2 * h), Wkp.value 2 F x * φ x) →
      ∃ z : AffineSobolevSpace Ω 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(Vol).restrict Ω] (Wkp.value 0 w : E → ℝ) ∧
        semiclassicalWkpNormSq h 4 z ≤
          C * (semiclassicalWkpNormSq h 0 w + semiclassicalWkpNormSq h 2 F) := by
  obtain ⟨δ, hδ, hδV⟩ := hK₀.exists_cthickening_subset_open V.isOpen hKV
  have hMargin (q : E) (hq : q ∈ K₀) : closedBall q δ ⊆ V :=
    (closedBall_subset_cthickening hq δ).trans hδV
  have hex := exists_chart_H4_of_direct_scaled_distribution_of_margin
    (M₀ := M₀) (M₁ := M₁) hR hlo hhi hM hZero hDrift
  refine Exists.elim hex fun C hC => ⟨δ / 2, C, half_pos hδ, hC.1, ?_⟩
  intro h hh hh₀
  exact hC.2 hK₀ hΩK hMargin hh (by linarith)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fixedChart_H4_of_direct_scaled_distribution

#print axioms PLaplaceGenus.Wolff.exists_chart_H4_of_direct_scaled_distribution_of_margin
