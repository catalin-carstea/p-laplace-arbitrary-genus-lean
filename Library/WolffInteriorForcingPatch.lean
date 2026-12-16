import WolffSemiclassicalH2CutoffL
import WolffBoundedOverlapWkp

noncomputable section

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ContDiff ENNReal Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A patch wholly inside the forcing domain uses restriction and a fixed
compactly supported cutoff. -/
theorem exists_interior_forcingPatch {U Ω : Opens E} (hU : U ≤ Ω)
    {K : Set E} {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχsupp : ∀ x ∉ K, χ x = 0)
    {A : ℝ} (hA : 0 ≤ A) (hχA : ∀ x ∈ U, |χ x| ≤ A) (hχG : ∀ x ∈ U, ‖∇ χ x‖ ≤ A)
    (hχH : ∀ i x, x ∈ U → ‖∇ (fun y => fderiv ℝ χ y (e i)) x‖ ≤ A) :
    ∃ L : AffineSobolevSpace Ω 2 →L[ℝ] AffineSobolevSpace U 2,
      (∀ u, (Wkp.value 2 (L u) : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
        fun x => χ x * Wkp.value 2 u x) ∧
      (∀ u, ∀ᵐ x ∂(volume : Measure E).restrict U, x ∉ K → Wkp.value 2 (L u) x = 0) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ u,
        semiclassicalWkpNormSq h 2 (L u) ≤ 112 * A ^ 2 * semiclassicalWkpNormSq h 2 u := by
  classical
  have hCut := exists_Wkp_cutoffL_semiclassicalH2 (Ω := U) hχ hA hχA hχG hχH
  refine Exists.elim hCut (fun C hC => ?_)
  let R : AffineSobolevSpace Ω 2 →L[ℝ] AffineSobolevSpace U 2 := Wkp.restrictL hU 2
  let L : AffineSobolevSpace Ω 2 →L[ℝ] AffineSobolevSpace U 2 := C.comp R
  have hVal (u : AffineSobolevSpace Ω 2) : (Wkp.value 2 (L u) : E → ℝ)
      =ᵐ[(volume : Measure E).restrict U] fun x => χ x * Wkp.value 2 u x := by
    refine (hC.1 (R u)).trans ?_
    filter_upwards [Wkp.value_restrictL_ae hU 2 u] with x hx
    exact congrArg (χ x * ·) hx
  refine ⟨L, hVal, ?_, ?_⟩
  · intro u
    filter_upwards [hVal u] with x hx hxK
    change Wkp.value 2 (L u) x = χ x * Wkp.value 2 u x at hx
    rw [hx, hχsupp x hxK, zero_mul]
  · intro h hh h₁ u
    have hm : ∀ᵐ x ∂((volume : Measure E).restrict Ω),
        (Finset.univ.filter (fun _ : Unit => x ∈ U)).card ≤ 1 := by
      exact Filter.Eventually.of_forall fun x => (Finset.card_filter_le _ _).trans (by simp)
    have hNorm : semiclassicalWkpNormSq h 2 (R u) ≤ semiclassicalWkpNormSq h 2 u := by
      simpa using sum_semiclassicalWkpNormSq_restrictL_le_of_card_le
        (fun _ : Unit => U) (fun _ => hU) 1 hm h 2 u
    exact (hC.2 h hh h₁ (R u)).trans (mul_le_mul_of_nonneg_left hNorm (by positivity))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_interior_forcingPatch
