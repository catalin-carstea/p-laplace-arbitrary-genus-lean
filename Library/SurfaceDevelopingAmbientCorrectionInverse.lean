import WolffChartSobolevGraphNorm
import WolffLpRestriction
import SurfaceDevelopingRestrictedPairing

noncomputable section

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal NNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "ν" O => (Measure.restrict (surfaceDevelopingAreaMeasure c κ ρ) O)
local notation "L²" O => (Lp ℝ 2 (ν O))

omit [BorelSpace M] in
/-- The extended forcing is posed on the original solving region while
the correction is retained on the larger interior readout graph. Testing
that same correction on the original region gives the right-inverse law. -/
theorem surfaceDeveloping_ambient_H4RightInverse_of_extension
    {D₁ D : Set M} (hD : MeasurableSet D) (hsub : D₁ ⊆ D)
    (h₁ : D₁ ⊆ (𝓡∂ 2).interior M) (h₂ : D ⊆ (𝓡∂ 2).interior M)
    (Ω U T : ι → Opens E)
    (J : ∀ i, (L² D₁) →L[ℝ] ChartValue (Ω i))
    (K : ∀ i, (L² D) →L[ℝ] ChartValue (U i))
    (L : ∀ i, (L² D) →L[ℝ] ChartValue (T i))
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (a i j))
    (hb : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (b i))
    (hd : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ d)
    {h A B : ℝ} (hh : 0 < h) (hA : 0 ≤ A)
    (Ext : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph U 2 K)
    (hExt : ∀ f, lpMeasureRestrictionL
      (Measure.restrict_mono_set (surfaceDevelopingAreaMeasure c κ ρ) hsub) (Ext f).val.1 = f.val.1)
    (hExtNorm : ∀ f, Real.sqrt (chartSobolevGraphNormSq h (Ext f)) ≤
      B * Real.sqrt (chartSobolevGraphNormSq h f))
    (R₀ : (L² D) →L[ℝ] (L² D))
    (R₄ : ChartSobolevGraph U 2 K →L[ℝ] ChartSobolevGraph T 4 L)
    (hR : ∀ f, (R₄ f).val.1 = R₀ f.val.1 ∧
      Real.sqrt (chartSobolevGraphNormSq h (R₄ f)) ≤
        (A / h) * Real.sqrt (chartSobolevGraphNormSq h f))
    (hDist : let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm h₂ a b d ha hb hd
      ∀ (F : L² D) (f : SurfaceCompactSmoothTests D),
        (∫ x, (R₀ F : M → ℝ) x * ((h ^ 2) • P f).val x ∂(ν D)) =
          ∫ x, (F : M → ℝ) x * f.val x ∂(ν D)) :
    ∃ R : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph T 4 L,
      ∀ F,
        (R F).val.1 = R₀ (Ext F).val.1 ∧
        Real.sqrt (chartSobolevGraphNormSq h (R F)) ≤
          (A * B / h) * Real.sqrt (chartSobolevGraphNormSq h F) ∧
        (let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm h₁ a b d ha hb hd
          ∀ f : SurfaceCompactSmoothTests D₁,
            (∫ x, ((lpMeasureRestrictionL
              (Measure.restrict_mono_set (surfaceDevelopingAreaMeasure c κ ρ) hsub)
              (R F).val.1) : M → ℝ) x * ((h ^ 2) • P f).val x ∂(ν D₁)) =
              ∫ x, (F.val.1 : M → ℝ) x * f.val x ∂(ν D₁)) := by
  let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm h₁ a b d ha hb hd
  let pull := lpMeasureRestrictionL (Measure.restrict_mono_set (surfaceDevelopingAreaMeasure c κ ρ) hsub)
  let left (u : L² D₁) (f : SurfaceCompactSmoothTests D₁) :=
    ∫ x, (u : M → ℝ) x * ((h ^ 2) • P f).val x ∂(ν D₁)
  let right (u : L² D₁) (f : SurfaceCompactSmoothTests D₁) :=
    ∫ x, (u : M → ℝ) x * f.val x ∂(ν D₁)
  have hDist' (F : L² D) (f : SurfaceCompactSmoothTests D₁) :
      left (pull (R₀ F)) f = right (pull F) f :=
    surfaceDeveloping_distributionalIdentity_restrict c hc hcover κ hκ hImm
      hsub h₁ h₂ a b d ha hb hd hD (R₀ F) F h (hDist F) f
  let R : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph T 4 L :=
    R₄.comp Ext
  refine ⟨R, fun F => ?_⟩
  let u := R₄ (Ext F)
  have hValue : (R F).val.1 = R₀ (Ext F).val.1 := (hR (Ext F)).1
  refine ⟨hValue, ?_, ?_⟩
  · change Real.sqrt (chartSobolevGraphNormSq h u) ≤ _
    calc
      _ ≤ (A / h) * Real.sqrt (chartSobolevGraphNormSq h (Ext F)) := (hR (Ext F)).2
      _ ≤ (A / h) * (B * Real.sqrt (chartSobolevGraphNormSq h F)) :=
        mul_le_mul_of_nonneg_left (hExtNorm F) (div_nonneg hA hh.le)
      _ = _ := by ring
  · intro P₁ f
    exact (congrArg (fun v : L² D => left (pull v) f) hValue).trans
      ((hDist' (Ext F).val.1 f).trans (congrArg (fun v : L² D₁ => right v f) (hExt F)))

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_ambient_H4RightInverse_of_extension
