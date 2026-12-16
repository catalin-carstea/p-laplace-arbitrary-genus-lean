import WolffLpMeasureDomainTransfer
import WolffChartSobolevGraphTransfer

noncomputable section

set_option maxHeartbeats 1500000

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}

private theorem chartSobolevGraphTransfer_sqrt_norm_le
    {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : ι → Opens E} {k : ℕ}
    {J : ∀ i, V →L[ℝ] ChartValue (Ω i)} {J' : ∀ i, W →L[ℝ] ChartValue (Ω i)}
    (T : V →L[ℝ] W) (hT : ∀ i u, J' i (T u) = J i u)
    {K : ℝ} (hK : 1 ≤ K) (hbound : ∀ u, ‖T u‖ ≤ K * ‖u‖)
    (h : ℝ) (z : ChartSobolevGraph Ω k J) :
    Real.sqrt (chartSobolevGraphNormSq h (chartSobolevGraphTransfer T hT z)) ≤
      K * Real.sqrt (chartSobolevGraphNormSq h z) := by
  have hk : 0 ≤ K := zero_le_one.trans hK
  have hb := Real.sqrt_le_sqrt (chartSobolevGraphTransfer_normSq_le T hT hK hbound h z)
  rwa [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hk] at hb

/-- Conjugate one fixed forcing extension on the same reference windows.
Both changes of measure retain the chart jets, and physical restriction
is exactly the identity for the new measure. The constant is uniform
over all new measures with the same two domination constants. -/
theorem exists_forcingExtension_conjugate_measure
    {ι : Type*} [Fintype ι] {D₁ D : Set X} (hD : D₁ ⊆ D)
    (Ω U : ι → Opens E)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D₁) →L[ℝ] ChartValue (Ω i))
    (J' : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (U i))
    (Ext : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph U 2 J')
    (hExt : ∀ f, lpMeasureRestrictionL (Measure.restrict_mono_set μ hD) (Ext f).val.1 = f.val.1)
    {A C₁ C₂ : ℝ} (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hExtN : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ f,
      Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤ A * Real.sqrt (chartSobolevGraphNormSq h f)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (ν : Measure X) (hν : ν ≤ ENNReal.ofReal C₁ • μ) (hμ : μ ≤ ENNReal.ofReal C₂ • ν),
      let P := lpMeasureDominationRestrictL hC₂ hμ D₁
      let Q := lpMeasureDominationRestrictL hC₁ hν D
      ∀ (K : ∀ i, Lp ℝ 2 (ν.restrict D₁) →L[ℝ] ChartValue (Ω i))
        (K' : ∀ i, Lp ℝ 2 (ν.restrict D) →L[ℝ] ChartValue (U i))
        (hP : ∀ i f, J i (P f) = K i f) (_hQ : ∀ i f, K' i (Q f) = J' i f),
      ∃ Ext' : ChartSobolevGraph Ω 2 K →L[ℝ] ChartSobolevGraph U 2 K',
        (∀ f, lpMeasureRestrictionL (Measure.restrict_mono_set ν hD) (Ext' f).val.1 = f.val.1) ∧
        (∀ f, (Ext' f).val.2 = (Ext (chartSobolevGraphTransfer P hP f)).val.2) ∧
        ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ f,
          Real.sqrt (chartSobolevGraphNormSq h (Ext' f)) ≤ B * Real.sqrt (chartSobolevGraphNormSq h f) := by
  let B₁ := max 1 (Real.sqrt C₁)
  let B₂ := max 1 (Real.sqrt C₂)
  have hB₁ : 0 ≤ B₁ := zero_le_one.trans (le_max_left _ _)
  refine ⟨B₁ * A * B₂, by dsimp [B₁, B₂]; positivity, ?_⟩
  intro ν hν hμ P Q K K' hP hQ
  let Epre : ChartSobolevGraph Ω 2 K →L[ℝ] ChartSobolevGraph Ω 2 J :=
    chartSobolevGraphTransfer (k := 2) P hP
  let Epost : ChartSobolevGraph U 2 J' →L[ℝ] ChartSobolevGraph U 2 K' :=
    chartSobolevGraphTransfer (k := 2) Q hQ
  let Ext' : ChartSobolevGraph Ω 2 K →L[ℝ] ChartSobolevGraph U 2 K' :=
    Epost.comp (Ext.comp Epre)
  have hPb (u : Lp ℝ 2 (ν.restrict D₁)) : ‖P u‖ ≤ B₂ * ‖u‖ :=
    (lpMeasureDominationRestrictL_norm_apply_le hC₂ hμ D₁ u).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hQb (u : Lp ℝ 2 (μ.restrict D)) : ‖Q u‖ ≤ B₁ * ‖u‖ :=
    (lpMeasureDominationRestrictL_norm_apply_le hC₁ hν D u).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hPreVal (f : ChartSobolevGraph Ω 2 K) : (Epre f).val.1 = P f.val.1 := by
    rw [show Epre = chartSobolevGraphTransfer (k := 2) P hP from rfl,
      chartSobolevGraphTransfer_apply]
  have hPostVal (g : ChartSobolevGraph U 2 J') :
      (Epost g).val = (Q g.val.1, g.val.2) :=
    chartSobolevGraphTransfer_apply Q hQ g
  refine ⟨Ext', ?_, ?_, ?_⟩
  · intro f
    have hf : lpMeasureRestrictionL (Measure.restrict_mono_set μ hD) (Ext (Epre f)).val.1 =
        P f.val.1 := (hExt (Epre f)).trans (hPreVal f)
    change lpMeasureRestrictionL (Measure.restrict_mono_set ν hD)
      (Epost (Ext (Epre f))).val.1 = f.val.1
    rw [hPostVal]
    exact lpMeasureDominationRestrictL_preserves_extension hD hC₁ hC₂ hν hμ
      f.val.1 (Ext (Epre f)).val.1 hf
  · intro f
    change (Epost (Ext (Epre f))).val.2 = (Ext (Epre f)).val.2
    rw [hPostVal]
  · intro h hh h₁ f
    have hPre := chartSobolevGraphTransfer_sqrt_norm_le P hP (le_max_left _ _) hPb h f
    have hPost := chartSobolevGraphTransfer_sqrt_norm_le Q hQ (le_max_left _ _) hQb h (Ext (Epre f))
    have hMid := hExtN h hh h₁ (Epre f)
    calc
      _ ≤ B₁ * Real.sqrt (chartSobolevGraphNormSq h (Ext (Epre f))) := hPost
      _ ≤ B₁ * (A * Real.sqrt (chartSobolevGraphNormSq h (Epre f))) :=
        mul_le_mul_of_nonneg_left hMid hB₁
      _ ≤ B₁ * (A * (B₂ * Real.sqrt (chartSobolevGraphNormSq h f))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPre hA) hB₁
      _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_forcingExtension_conjugate_measure
