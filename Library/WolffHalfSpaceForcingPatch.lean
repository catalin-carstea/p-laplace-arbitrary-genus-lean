import WolffHalfSpaceReflectionChartNorm
import WolffRelativeSobolevExtensionL
import WolffSemiclassicalH2CutoffL

noncomputable section

set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A two-sided smooth cutoff localizes the actual half-plane reflection.
On the source patch the extension equals the interior cutoff times
the given value; on the larger plane it vanishes off the outer support. -/
theorem exists_flattened_H2_forcingPatch
    {V : Opens E} (hV : V ≤ wolffChartHalfPlane)
    {K K' : Set E} (hK : IsClosed K) (hKV : (wolffChartHalfPlane : Set E) ∩ K ⊆ V)
    {χ ψ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχsupp : ∀ x ∉ K, χ x = 0) (hψsupp : ∀ x ∉ K', ψ x = 0)
    (hψone : ∀ x ∈ K, ψ x = 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχA : ∀ x ∈ V, |χ x| ≤ A) (hχG : ∀ x ∈ V, ‖∇ χ x‖ ≤ A)
    (hχH : ∀ i x, x ∈ V → ‖∇ (fun y => fderiv ℝ χ y (e i)) x‖ ≤ A)
    (hψB : ∀ x, |ψ x| ≤ B) (hψG : ∀ x, ‖∇ ψ x‖ ≤ B)
    (hψH : ∀ i x, ‖∇ (fun y => fderiv ℝ ψ y (e i)) x‖ ≤ B)
    :
    ∃ L : AffineSobolevSpace V 2 →L[ℝ] AffineSobolevSpace (⊤ : Opens E) 2,
      (∀ u, (Wkp.value 2 (L u) : E → ℝ) =ᵐ[(volume : Measure E).restrict V]
        fun x => χ x * Wkp.value 2 u x) ∧
      (∀ u, ∀ᵐ x ∂(volume : Measure E).restrict (⊤ : Opens E),
        x ∉ K' → Wkp.value 2 (L u) x = 0) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ u,
        semiclassicalWkpNormSq h 2 (L u) ≤
          (112 * B ^ 2 * 40 ^ 2 * (112 * A ^ 2)) * semiclassicalWkpNormSq h 2 u := by
  have hCut := exists_Wkp_cutoffL_semiclassicalH2 hχ hA hχA hχG hχH
  refine Exists.elim hCut (fun Lχ hLχ => ?_)
  have hs (u : AffineSobolevSpace V 2) :
      ∀ᵐ x ∂(volume : Measure E).restrict V, x ∉ K → Wkp.value 2 (Lχ u) x = 0 :=
    (hLχ.1 u).mono fun x hx hxK => by
      change Wkp.value 2 (Lχ u) x = χ x * Wkp.value 2 u x at hx
      rw [hx, hχsupp x hxK, zero_mul]
  have hExtended := exists_Wkp_relative_zeroExtensionL hV hK hKV 2 Lχ hs
  refine Exists.elim hExtended (fun Z hZ => ?_)
  have hOuter := exists_Wkp_cutoffL_semiclassicalH2 (Ω := (⊤ : Opens E))
    hψ hB (fun x _ => hψB x) (fun x _ => hψG x) (fun i x _ => hψH i x)
  refine Exists.elim hOuter (fun Lψ hLψ => ?_)
  let L : AffineSobolevSpace V 2 →L[ℝ] AffineSobolevSpace (⊤ : Opens E) 2 :=
    Lψ.comp (wolffChartHalfPlaneReflectionL.comp Z)
  refine ⟨L, ?_, ?_, ?_⟩
  · intro u
    let w := wolffChartHalfPlaneReflectionL (Z u)
    have hw₀ := Wkp.value_restrictL_ae (le_top : wolffChartHalfPlane ≤ ⊤) 2 w
    change (Wkp.value 2 (Wkp.restrictL (le_top : wolffChartHalfPlane ≤ ⊤) 2
      (wolffChartHalfPlaneReflectionL (Z u))) : E → ℝ) =ᵐ[
        (volume : Measure E).restrict wolffChartHalfPlane] Wkp.value 2 w at hw₀
    rw [wolffChartHalfPlaneReflectionL_restrict] at hw₀
    have hr := ae_mono (Measure.restrict_mono_set (volume : Measure E) hV)
    have hTop := ae_mono (Measure.restrict_mono_set (volume : Measure E)
      (show (V : Set E) ⊆ (⊤ : Opens E) from le_top))
    have hw₁ := (hLψ.1 w).filter_mono hTop
    have hZu := (hZ.1 u).filter_mono hr
    have hw₂ := (hw₀.symm.filter_mono hr).trans hZu
    filter_upwards [hw₁, hw₂, hLχ.1 u, ae_restrict_mem V.isOpen.measurableSet] with x hα hβ hγ hxV
    change Wkp.value 2 (Lψ w) x = χ x * Wkp.value 2 u x
    rw [hα, hβ, indicator_of_mem hxV, hγ]
    by_cases hx : x ∈ K
    · rw [hψone x hx, one_mul]
    · rw [hχsupp x hx, zero_mul, mul_zero]
  · intro u
    let w := wolffChartHalfPlaneReflectionL (Z u)
    filter_upwards [hLψ.1 w] with x hx hxK
    change Wkp.value 2 (Lψ w) x = 0
    change Wkp.value 2 (Lψ w) x = ψ x * Wkp.value 2 w x at hx
    rw [hx, hψsupp x hxK, zero_mul]
  · intro h hh h₁ u
    let w := wolffChartHalfPlaneReflectionL (Z u)
    have hB' : 0 ≤ 112 * B ^ 2 := mul_nonneg (by norm_num) (sq_nonneg B)
    change semiclassicalWkpNormSq h 2 (Lψ w) ≤ _
    calc
      _ ≤ (112 * B ^ 2) * semiclassicalWkpNormSq h 2 w := hLψ.2 h hh h₁ w
      _ ≤ (112 * B ^ 2) * ((40 : ℝ) ^ 2 * semiclassicalWkpNormSq h 2 (Z u)) :=
        mul_le_mul_of_nonneg_left (wolffChartHalfPlaneReflectionL_semiclassical_le hh (Z u)) hB'
      _ ≤ (112 * B ^ 2) * ((40 : ℝ) ^ 2 * semiclassicalWkpNormSq h 2 (Lχ u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hZ.2 h hh h₁ u) (by norm_num)) hB'
      _ ≤ (112 * B ^ 2) * ((40 : ℝ) ^ 2 * ((112 * A ^ 2) * semiclassicalWkpNormSq h 2 u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLχ.2 h hh h₁ u) (by norm_num)) hB'
      _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_flattened_H2_forcingPatch
