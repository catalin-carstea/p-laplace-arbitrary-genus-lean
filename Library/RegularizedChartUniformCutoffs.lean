import ActualRegularizedFlatFaceUniformH2
import RegularizedWeakIsometry
import WkpTwoIsometricNorms
import W1pIsometricPullbackRestriction
import SurfaceBoundarySmoothLiftLocalization

open Filter MeasureTheory TopologicalSpace TauCeti Set ContinuousLinearMap
open scoped ENNReal ContDiff Gradient Distributions

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev F := NormalPlane
private abbrev H := chartNormalHalfSpace
private abbrev HN := normalHalfSpace (E := ℝ) 0
private abbrev i := chartToNormalPlane
local notation "Vol" => (volume : Measure E)
local notation "VolN" => (volume : Measure F)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 5900000 in
/-- Transport the same regularized Sobolev jets to normal coordinates,
apply the uniform half-space estimate, and return uniformly H² cutoffs
in the original chart. -/
theorem exists_regularizedChart_uniformH2_cutoffs
    {s m M Λ B B₂ V : ℝ} (hs₀ : -(1 / 2 : ℝ) < s) (hs₁ : s ≤ 0)
    (hm : 0 < m) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (hB₂ : 0 ≤ B₂)
    (A : E → E →L[ℝ] E)
    (hA : ContDiff ℝ ∞ (fun x : F => i.toContinuousLinearMap ∘L A (i.symm x) ∘L i.symm.toContinuousLinearMap))
    (hUpper : ∀ x : F, ‖i.toContinuousLinearMap ∘L A (i.symm x) ∘L i.symm.toContinuousLinearMap‖ ≤ M)
    (hLower : ∀ x v : F, m * ‖v‖ ≤ ‖(i.toContinuousLinearMap ∘L A (i.symm x) ∘L i.symm.toContinuousLinearMap) v‖)
    (hDer : ∀ x : F, ‖fderiv ℝ (fun y : F => i.toContinuousLinearMap ∘L A (i.symm y) ∘L
      i.symm.toContinuousLinearMap) x‖ ≤ Λ)
    {U : Opens E} {UN : Opens F} (hU : U ≤ H) (hUN : UN ≤ HN)
    (hUU : (UN : Set F) = i.symm ⁻¹' (U : Set E))
    (v : ℕ → W1p Vol H 2) (hv : ∀ n, v n ∈ w1p0Submodule Vol H 2) (hV : ∀ n, ‖W1p.value (v n)‖ ≤ V)
    (u : ℕ → Wkp Vol U 2 2) (lift : Wkp Vol U 2 2)
    (hu : ∀ n, Wkp.firstOrder 1 (u n) = W1p.restrictL hU (v n))
    {η : F → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hSupp : tsupport η ∩ (HN : Set F) ⊆ UN)
    (hη₁ : ∀ x, |η x| ≤ 1) (hg : ∀ x, ‖∇ η x‖ ≤ B)
    (hη₂ : ∀ x, ‖fderiv ℝ (∇ (fun y => η y ^ 2)) x‖ ≤ B₂)
    {ε δ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hweak : ∀ n (φ : 𝓓(U, ℝ)), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (regularizedFactoredFlux s (ε n) (δ n) (A x) (W1p.gradient (Wkp.firstOrder 1 (u n + lift)) x)) = 0) :
    ∃ (C : ℝ) (w : ℕ → Wkp Vol H 2 2),
      0 ≤ C ∧ (∀ n, ‖w n‖ ≤ C) ∧
      ∀ n, Wkp.firstOrder 1 (w n) ∈ w1p0Submodule Vol H 2 ∧
        (Wkp.value 2 (w n) : E → ℝ) =ᵐ[(Vol).restrict (H : Set E)]
          fun x => η (i x) ^ 2 * W1p.value (v n) x := by
  have hH : (H : Set E) = i ⁻¹' (HN : Set F) := chartNormalHalfSpace_eq_preimage
  have hHN : (HN : Set F) = i.symm ⁻¹' (H : Set E) := by rw [hH]; ext x; simp
  let P := W1p.compAffineIsometryEquivL i.symm.toAffineIsometryEquiv hHN (p := 2)
  let Q := W1p.compAffineIsometryEquivL i.symm.toAffineIsometryEquiv hUU (p := 2)
  let r n := P (v n)
  have hr (n : ℕ) : r n ∈ w1p0Submodule VolN HN 2 :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule i.symm.toAffineIsometryEquiv hHN (hv n)
  have hrV (n : ℕ) : ‖W1p.value (r n)‖ ≤ V := by
    change ‖W1p.value (P (v n))‖ ≤ V
    exact (W1p.norm_value_compAffineIsometryEquivL i.symm.toAffineIsometryEquiv hHN (v n)).le.trans (hV n)
  choose z hz _ using fun n => exists_Wkp_two_of_linearIsometryEquiv i.symm hUU (u n)
  obtain ⟨g, hg₀, _⟩ := exists_Wkp_two_of_linearIsometryEquiv i.symm hUU lift
  have hz₀ (n : ℕ) : Wkp.firstOrder 1 (z n) = W1p.restrictL hUN (r n) := by
    rw [hz n, hu n]
    exact W1p.compAffineIsometryEquivL_restrictL i.symm.toAffineIsometryEquiv hHN hUU hUN hU (v n)
  let AN := fun x : F => i.toContinuousLinearMap ∘L A (i.symm x) ∘L i.symm.toContinuousLinearMap
  have hN (n : ℕ) :
      ∀ φ : 𝓓(UN, ℝ), ∫ x in (UN : Set F), fderiv ℝ (φ : F → ℝ) x
        (regularizedFactoredFlux s (ε n) (δ n) (AN x) (W1p.gradient (Wkp.firstOrder 1 (z n + g)) x)) = 0 := by
    have hs : Wkp.firstOrder 1 (z n + g) = Q (Wkp.firstOrder 1 (u n + lift)) := by
      change Wkp.firstOrderL 1 (z n + g) = Q (Wkp.firstOrderL 1 (u n + lift))
      rw [map_add, map_add, map_add, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
        Wkp.firstOrderL_apply, Wkp.firstOrderL_apply, hz n, hg₀]
    rw [hs]
    exact regularizedFactoredWeak_compLinearIsometryEquiv i.symm hUU
      (Wkp.firstOrder 1 (u n + lift)) s (ε n) (δ n) A (hweak n)
  obtain ⟨C, b, hC, hBnd, hb⟩ := exists_actual_regularized_flatFace_uniformH2 (a := 0)
    hs₀ hs₁ hm hM hΛ hB hB₂ hA hUpper hLower hDer hUN r hr hrV z g hz₀
    hη hηc hSupp hη₁ hg hη₂ hε hδ hN
  choose w hw₁ hW using fun n => exists_Wkp_two_isometric_graph i hH (b n)
  refine ⟨C, w, hC, (fun n => (hW n).trans (hBnd n)), fun n => ⟨?_, ?_⟩⟩
  · rw [hw₁]
    exact W1p.compAffineIsometryEquivL_mem_w1p0Submodule i.toAffineIsometryEquiv hH (hb n).1
  · have hMP : MeasurePreserving i ((Vol).restrict (H : Set E)) ((VolN).restrict (HN : Set F)) := by
      rw [hH]
      exact i.measurePreserving.restrict_preimage HN.isOpen.measurableSet
    have h₁ : (Wkp.value 2 (w n) : E → ℝ) =ᵐ[(Vol).restrict (H : Set E)]
        fun x => Wkp.value 2 (b n) (i x) := by
      rw [← Wkp.value_firstOrder 1 (w n), hw₁]
      exact (W1p.value_compAffineIsometryEquivL_ae i.toAffineIsometryEquiv hH _).trans
        (EventuallyEq.of_eq (by rw [Wkp.value_firstOrder]; rfl))
    have h₂ := hMP.quasiMeasurePreserving.ae_eq_comp (hb n).2
    have h₃ := hMP.quasiMeasurePreserving.ae_eq_comp (W1p.value_compAffineIsometryEquivL_ae
      i.symm.toAffineIsometryEquiv hHN (v n))
    filter_upwards [h₁, h₂, h₃] with x hx hy hz
    rw [hx]
    rw [show Wkp.value 2 (b n) (i x) = η (i x) ^ 2 * W1p.value (r n) (i x) from hy]
    have h := show W1p.value (r n) (i x) = W1p.value (v n) (i.symm (i x)) from hz
    rw [h, i.symm_apply_apply]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_regularizedChart_uniformH2_cutoffs
