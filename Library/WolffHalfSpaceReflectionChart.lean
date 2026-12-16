
import WolffH2IsometryTransport
import WolffHalfSpaceReflectionByOrder


noncomputable section

set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Function TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "H₂" Ω => Wkp (volume : Measure Plane) Ω 2 2

private abbrev ℍn : Opens MollifierNormalPlane := normalHalfSpace (E := ℝ) 0
-- This is the same coordinate identification as `chartToNormalPlane`.
-- The two development branches currently import different MollifierNormalPlane aliases.
private def e : Plane ≃ₗᵢ[ℝ] MollifierNormalPlane where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    ((LinearEquiv.finTwoArrow ℝ ℝ).trans (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm)
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs]

/-- The chart half-plane with the first coordinate normal. -/
def wolffChartHalfPlane : Opens Plane :=
  ⟨{x | 0 < x 0}, isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous⟩

private theorem wolffChartHalfPlane_eq_preimage :
    (wolffChartHalfPlane : Set Plane) = e ⁻¹' (ℍn : Set MollifierNormalPlane) := rfl

private theorem normalHalfPlane_preimage :
    (ℍn : Set MollifierNormalPlane) = e.symm ⁻¹' (wolffChartHalfPlane : Set Plane) := by
  ext x
  change x ∈ ℍn ↔ e (e.symm x) ∈ ℍn
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem exists_wolffChartToNormalH2 :
    ∃ T : (H₂ wolffChartHalfPlane) →L[ℝ]
        Wkp (volume : Measure MollifierNormalPlane) ℍn 2 2,
      (∀ u, (Wkp.value 2 (T u) : MollifierNormalPlane → ℝ) =ᵐ[(volume : Measure MollifierNormalPlane).restrict ℍn]
        fun x => Wkp.value 2 u (e.symm x)) ∧
      ∀ h u, wkpWeightTwo h (T u) = wkpWeightTwo h u :=
  exists_H2_isometric_pullback e.symm.toAffineIsometryEquiv.measurePreserving normalHalfPlane_preimage

private theorem exists_wolffNormalToChartFullH2 :
    ∃ T : Wkp (volume : Measure MollifierNormalPlane) ⊤ 2 2 →L[ℝ] (H₂ (⊤ : Opens Plane)),
      (∀ u, (Wkp.value 2 (T u) : Plane → ℝ) =ᵐ[(volume : Measure Plane).restrict (⊤ : Opens Plane)]
        fun x => Wkp.value 2 u (e x)) ∧
      ∀ h u, wkpWeightTwo h (T u) = wkpWeightTwo h u :=
  exists_H2_isometric_pullback e.toAffineIsometryEquiv.measurePreserving
    (show ((⊤ : Opens Plane) : Set Plane) = e ⁻¹' (⊤ : Opens MollifierNormalPlane) by simp)

private def wolffChartToNormalH2 := Classical.choose exists_wolffChartToNormalH2
private def wolffNormalToChartFullH2 := Classical.choose exists_wolffNormalToChartFullH2

/-- The actual 3,-2 order-two extension in the chart model. -/
def wolffChartHalfPlaneReflectionL :
    (H₂ wolffChartHalfPlane) →L[ℝ] (H₂ (⊤ : Opens Plane)) :=
  wolffNormalToChartFullH2.comp (halfSpaceReflectionL.comp wolffChartToNormalH2)

/-- Exact restriction of the transported half-plane extension. -/
theorem wolffChartHalfPlaneReflectionL_restrict
    (u : (H₂ wolffChartHalfPlane)) :
    Wkp.restrictL (le_top : wolffChartHalfPlane ≤ ⊤) 2 (wolffChartHalfPlaneReflectionL u) = u := by
  let uN := wolffChartToNormalH2 u
  let vN := halfSpaceReflectionL uN
  let v := wolffChartHalfPlaneReflectionL u
  have hv : (Wkp.value 2 v : Plane → ℝ) =ᵐ[(volume : Measure Plane).restrict (⊤ : Opens Plane)]
      fun x => Wkp.value 2 vN (e x) :=
    (Classical.choose_spec exists_wolffNormalToChartFullH2).1 vN
  have hu : (Wkp.value 2 uN : MollifierNormalPlane → ℝ) =ᵐ[(volume : Measure MollifierNormalPlane).restrict ℍn]
      fun x => Wkp.value 2 u (e.symm x) :=
    (Classical.choose_spec exists_wolffChartToNormalH2).1 u
  have hN := Wkp.value_restrictL_ae (le_top : ℍn ≤ ⊤) 2 vN
  change (Wkp.value 2 (halfSpaceRestrictionL (halfSpaceReflectionL uN)) : MollifierNormalPlane → ℝ)
    =ᵐ[(volume : Measure MollifierNormalPlane).restrict ℍn] Wkp.value 2 vN at hN
  rw [halfSpaceReflectionL_restrict] at hN
  have hmp : MeasurePreserving (e : Plane → MollifierNormalPlane)
      ((volume : Measure Plane).restrict wolffChartHalfPlane)
      ((volume : Measure MollifierNormalPlane).restrict ℍn) :=
    wolffChartHalfPlane_eq_preimage ▸
      e.toAffineIsometryEquiv.measurePreserving.restrict_preimage ℍn.isOpen.measurableSet
  have hv' := hv.filter_mono (ae_mono (Measure.restrict_mono_set volume
    (show (wolffChartHalfPlane : Set Plane) ⊆ (⊤ : Opens Plane) from le_top)))
  have hcomp := hmp.quasiMeasurePreserving.ae (hN.symm.trans hu)
  apply Wkp.ext 2
  apply Lp.ext
  refine (Wkp.value_restrictL_ae (le_top : wolffChartHalfPlane ≤ ⊤) 2 v).trans (hv'.trans ?_)
  filter_upwards [hcomp] with x hx
  change Wkp.value 2 vN (e x) = Wkp.value 2 u (e.symm (e x)) at hx
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hx

/-- On the Euclidean chart plane the same fixed reflection is bounded
in the weighted order-two norm, at every nonnegative scale. -/
theorem wolffChartHalfPlaneReflectionL_weighted_le {h : ℝ} (hh : 0 ≤ h)
    (u : (H₂ wolffChartHalfPlane)) :
    wkpWeightTwo h (wolffChartHalfPlaneReflectionL u) ≤ 40 ^ 2 * wkpWeightTwo h u := by
  let uN := wolffChartToNormalH2 u
  have hN : wkpWeightTwo h uN = wkpWeightTwo h u :=
    (Classical.choose_spec exists_wolffChartToNormalH2).2 h u
  have hE : wkpWeightTwo h (wolffChartHalfPlaneReflectionL u) =
      wkpWeightTwo h (halfSpaceReflectionL uN) :=
    (Classical.choose_spec exists_wolffNormalToChartFullH2).2 h (halfSpaceReflectionL uN)
  rw [hE, ← hN]
  exact halfSpaceReflectionL_weighted_norm_sq_le hh uN

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wolffChartHalfPlaneReflectionL_restrict
#print axioms PLaplaceGenus.Wolff.wolffChartHalfPlaneReflectionL_weighted_le
