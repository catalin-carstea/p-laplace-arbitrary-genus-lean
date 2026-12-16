import WolffScaledH2ChartPullback
import WolffChartSobolevGraphNorm

noncomputable section
set_option maxHeartbeats 5600000
set_option backward.isDefEq.respectTransparency false

open Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => (EuclideanSpace.basisFun (Fin 2) ℝ)
local notation "Vol" => (volume : Measure E)

universe u

variable {ι : Type*} [Fintype ι]

/-- Pull back the compatible H² graph, retaining the physical section and
its exact chart reads. The semiclassical bound is uniform in both
families of windows, the physical normed space and every positive wavelength. -/
theorem exists_scaledH2_chartGraph_pullback_uniform {L c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F],
      ∀ {U V : ι → Opens E} {h : ℝ}, 0 < h →
      ∀ (Φ : ι → E → E), (∀ i, ContDiff ℝ ∞ (Φ i)) →
      (∀ i, InjOn (Φ i) (U i)) → (∀ i, MapsTo (Φ i) (U i) (V i)) →
      (∀ i x, x ∈ (U i : Set E) → ‖fderiv ℝ (Φ i) x‖ ≤ L) →
      (∀ i x, x ∈ (U i : Set E) → c ≤ |(fderiv ℝ (Φ i) x).det|) →
      (∀ i a b, ∀ x ∈ (U i : Set E), let g (y : E) := (fderiv ℝ (Φ i) y (e b)) a
        |g x| ≤ M ∧ h * ‖∇ g x‖ ≤ M) →
      ∀ (J : ∀ i, F →L[ℝ] ChartValue (V i))
        (J' : ∀ i, F →L[ℝ] ChartValue (U i)),
      (∀ i f, (J' i f : E → ℝ) =ᵐ[(Vol).restrict (U i)] (J i f : E → ℝ) ∘ Φ i) →
      ∃ R : ChartSobolevGraph V 2 J →L[ℝ] ChartSobolevGraph U 2 J', ∀ z,
        (R z).val.1 = z.val.1 ∧
        (∀ i, (Wkp.value 2 ((R z).val.2 i) : E → ℝ) =ᵐ[(Vol).restrict (U i)]
          (Wkp.value 2 (z.val.2 i) : E → ℝ) ∘ Φ i) ∧
        (∀ i, semiclassicalWkpNormSq h 2 ((R z).val.2 i) ≤
          C * semiclassicalWkpNormSq h 2 (z.val.2 i)) ∧
        chartSobolevGraphNormSq h (R z) ≤ C * chartSobolevGraphNormSq h z ∧
        Real.sqrt (chartSobolevGraphNormSq h (R z)) ≤
          Real.sqrt C * Real.sqrt (chartSobolevGraphNormSq h z) := by
  obtain ⟨C₀, _, hPull⟩ := exists_scaledH2_chart_pullback (L := L) hc hM
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left _ _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C, hC, ?_⟩
  intro F _ _ U V h hh Φ hΦ hInj hMaps hL hDet hCoef J J' hJ
  let η := min h 1
  have hη : 0 < η := lt_min hh zero_lt_one
  have hη₁ : η ≤ 1 := min_le_right _ _
  have hηh : η ≤ h := min_le_left _ _
  let X := ChartSobolevGraph V 2 J
  let T : X →L[ℝ] F := (ContinuousLinearMap.fst ℝ F _).comp X.subtypeL
  let s (i : ι) (z : X) := C * semiclassicalWkpNormSq h 2 (z.val.2 i)
  have hLocal (i : ι) (z : X) :
      ∃ u : AffineSobolevSpace (U i) 2,
        Wkp.value 2 u = J' i (T z) ∧ ‖u‖ ≤ (Real.sqrt C / η^2) * ‖z‖ ∧
          semiclassicalWkpNormSq h 2 u ≤ s i z := by
    have hZ : Wkp.value 2 (z.val.2 i) = J i z.val.1 :=
      mem_chartSobolevGraph_iff.mp z.property i
    obtain ⟨v, hv, hvN⟩ := hPull hh (Φ i) (hΦ i) (hInj i) (hMaps i) (hL i) (hDet i)
      (hCoef i) (z.val.2 i)
    have hCoefη (a b : Fin 2) (x : E) (hx : x ∈ (U i : Set E)) :
        let g (y : E) := (fderiv ℝ (Φ i) y (e b)) a
        |g x| ≤ M ∧ η * ‖∇ g x‖ ≤ M := by
      have hb := hCoef i a b x hx
      exact ⟨hb.1, (mul_le_mul_of_nonneg_right hηh (norm_nonneg _)).trans hb.2⟩
    obtain ⟨vη, hvη, hvηN⟩ := hPull hη (Φ i) (hΦ i) (hInj i) (hMaps i) (hL i) (hDet i)
      hCoefη (z.val.2 i)
    have hEq : vη = v := Wkp.ext 2 (Lp.ext (hvη.trans hv.symm))
    have hval : Wkp.value 2 v = J' i (T z) := by
      apply Lp.ext
      rw [hZ] at hv
      exact hv.trans (hJ i z.val.1).symm
    have hSrc : semiclassicalWkpNormSq η 2 (z.val.2 i) ≤ ‖z‖^2 :=
      (semiclassicalWkpNormSq_le_norm_sq hη.le hη₁ 2 _).trans
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          ((norm_le_pi_norm z.val.2 i).trans (norm_snd_le z.val)))
    have hVη : semiclassicalWkpNormSq η 2 vη ≤ (Real.sqrt C * ‖z‖)^2 := by
      rw [mul_pow, Real.sq_sqrt hC0]
      exact hvηN.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _)
        (semiclassicalWkpNormSq_nonneg η 2 _)).trans
          (mul_le_mul_of_nonneg_left hSrc hC0))
    refine ⟨v, hval, ?_, hvN.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (semiclassicalWkpNormSq_nonneg h 2 _))⟩
    rw [← hEq]
    exact norm_le_of_semiclassicalWkpNormSq_le hη hη₁ (Real.sqrt_nonneg _)
      (norm_nonneg _) 2 vη hVη
  obtain ⟨R, hR⟩ := exists_chartSobolevGraph_lift_of_estimates U 2 J' T h s
    (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg η)) hLocal
  have hz (z : X) : (R z).val.1 = z.val.1 := (hR z).1
  have hGraph (z : X) : chartSobolevGraphNormSq h (R z) ≤ C * chartSobolevGraphNormSq h z := by
    rw [chartSobolevGraphNormSq, chartSobolevGraphNormSq, hz, mul_add]
    apply add_le_add
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (sq_nonneg ‖z.val.1‖)
    · rw [Finset.mul_sum]
      exact (hR z).2.2
  refine ⟨R, fun z => ⟨hz z, ?_, (hR z).2.1, hGraph z, ?_⟩⟩
  · intro i
    have hSource : Wkp.value 2 (z.val.2 i) = J i z.val.1 :=
      (mem_chartSobolevGraph_iff (J := J)).mp z.property i
    have hTarget : Wkp.value 2 ((R z).val.2 i) = J' i (R z).val.1 :=
      (mem_chartSobolevGraph_iff (J := J')).mp (R z).property i
    rw [hTarget, hz z, hSource]
    exact hJ i z.val.1
  · rw [← Real.sqrt_mul hC0]
    exact Real.sqrt_le_sqrt (hGraph z)

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull back the compatible H² graph, retaining the physical section and
its exact chart reads. The semiclassical bound is uniform in both
families of windows and in every positive wavelength. -/
theorem exists_scaledH2_chartGraph_pullback {L c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {U V : ι → Opens E} {h : ℝ}, 0 < h →
      ∀ (Φ : ι → E → E), (∀ i, ContDiff ℝ ∞ (Φ i)) →
      (∀ i, InjOn (Φ i) (U i)) → (∀ i, MapsTo (Φ i) (U i) (V i)) →
      (∀ i x, x ∈ (U i : Set E) → ‖fderiv ℝ (Φ i) x‖ ≤ L) →
      (∀ i x, x ∈ (U i : Set E) → c ≤ |(fderiv ℝ (Φ i) x).det|) →
      (∀ i a b, ∀ x ∈ (U i : Set E), let g (y : E) := (fderiv ℝ (Φ i) y (e b)) a
        |g x| ≤ M ∧ h * ‖∇ g x‖ ≤ M) →
      ∀ (J : ∀ i, F →L[ℝ] ChartValue (V i))
        (J' : ∀ i, F →L[ℝ] ChartValue (U i)),
      (∀ i f, (J' i f : E → ℝ) =ᵐ[(Vol).restrict (U i)] (J i f : E → ℝ) ∘ Φ i) →
      ∃ R : ChartSobolevGraph V 2 J →L[ℝ] ChartSobolevGraph U 2 J', ∀ z,
        (R z).val.1 = z.val.1 ∧
        (∀ i, (Wkp.value 2 ((R z).val.2 i) : E → ℝ) =ᵐ[(Vol).restrict (U i)]
          (Wkp.value 2 (z.val.2 i) : E → ℝ) ∘ Φ i) ∧
        (∀ i, semiclassicalWkpNormSq h 2 ((R z).val.2 i) ≤
          C * semiclassicalWkpNormSq h 2 (z.val.2 i)) ∧
        chartSobolevGraphNormSq h (R z) ≤ C * chartSobolevGraphNormSq h z ∧
        Real.sqrt (chartSobolevGraphNormSq h (R z)) ≤
          Real.sqrt C * Real.sqrt (chartSobolevGraphNormSq h z) := by
  obtain ⟨C,hC,hPull⟩ := exists_scaledH2_chartGraph_pullback_uniform (ι := ι) (L := L) hc hM
  exact ⟨C,hC,hPull F⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_scaledH2_chartGraph_pullback

#print axioms PLaplaceGenus.Wolff.exists_scaledH2_chartGraph_pullback_uniform
