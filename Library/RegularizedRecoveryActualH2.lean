import RegularizedAmbientRecoveryCore
import RegularizedChartUniformCutoffs
import PlanarH2SquaredCutoffLimit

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
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 6100000 in
/-- Apply the parameter-independent flat-face estimate to the H²
regularized jets, then identify the original Sobolev potential as its
strong lower-exponent limit on the smaller chart patch. -/
theorem AmbientRegularizedRecovery.exists_actual_local_H2
    {D V W U : Opens E} (hDH : D ≤ H) (hWD : W ≤ D) (hUW : U ≤ W)
    [IsFiniteMeasure ((Vol).restrict (D : Set E))] [IsFiniteMeasure ((Vol).restrict (U : Set E))]
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (hpq : ENNReal.ofReal p ≤ 2)
    {u : W1p Vol D (ENNReal.ofReal p)} {g₂ : W1p Vol H 2} {A : E → E →L[ℝ] E}
    (rec : AmbientRegularizedRecovery D V H p u hDH hpq g₂ A)
    (j : ℕ → Wkp Vol W 2 2)
    (hj : ∀ n, Wkp.firstOrder 1 (j n) = W1p.restrictL (hWD.trans hDH)
      ((rec.correction n : W1p Vol H 2) + g₂))
    (gW : Wkp Vol W 2 2) (hgW : Wkp.firstOrder 1 gW = W1p.restrictL (hWD.trans hDH) g₂)
    {m M Λ B B₂ : ℝ} (hm : 0 < m) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (hB₂ : 0 ≤ B₂)
    (hA : ContDiff ℝ ∞ (fun x : F => i.toContinuousLinearMap ∘L A (i.symm x) ∘L i.symm.toContinuousLinearMap))
    (hUpper : ∀ x : F, ‖i.toContinuousLinearMap ∘L A (i.symm x) ∘L i.symm.toContinuousLinearMap‖ ≤ M)
    (hLower : ∀ x v : F, m * ‖v‖ ≤ ‖(i.toContinuousLinearMap ∘L A (i.symm x) ∘L i.symm.toContinuousLinearMap) v‖)
    (hDer : ∀ x : F, ‖fderiv ℝ (fun y : F => i.toContinuousLinearMap ∘L A (i.symm y) ∘L
      i.symm.toContinuousLinearMap) x‖ ≤ Λ)
    {WN : Opens F} (hWN : WN ≤ HN) (hWWN : (WN : Set F) = i.symm ⁻¹' (W : Set E))
    {η : F → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hSupp : tsupport η ∩ (HN : Set F) ⊆ WN) (hOne : EqOn (η ∘ i) 1 U)
    (hη₁ : ∀ x, |η x| ≤ 1) (hg : ∀ x, ‖∇ η x‖ ≤ B)
    (hη₂ : ∀ x, ‖fderiv ℝ (∇ (fun y => η y ^ 2)) x‖ ≤ B₂) :
    ∃ w : Wkp Vol U 2 2,
      W1p.ofExponentLEL hpq (Wkp.firstOrder 1 w) = W1p.restrictL (hUW.trans hWD) u := by
  let v (n : ℕ) : W1p Vol H 2 := rec.correction n
  let w (n : ℕ) := j n - gW
  let hWH := hWD.trans hDH
  have hw (n : ℕ) : Wkp.firstOrder 1 (w n) = W1p.restrictL hWH (v n) := by
    change Wkp.firstOrderL 1 (j n - gW) = _
    rw [map_sub, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply, hj n, hgW, map_add, add_sub_cancel_right]
  have hAdd (n : ℕ) : w n + gW = j n := sub_add_cancel _ _
  have hLaw (n : ℕ) (φ : 𝓓(W, ℝ)) :
      ∫ x in (W : Set E), fderiv ℝ (φ : E → ℝ) x
        (regularizedFactoredFlux (p / 2 - 1) (rec.epsilon n) (rec.viscosity n)
          (A x) (W1p.gradient (Wkp.firstOrder 1 (w n + gW)) x)) = 0 := by
    rw [hAdd, hj]
    refine (integral_congr_ae ?_).trans (rec.weak n hWD φ)
    filter_upwards [W1p.gradient_restrictL_ae hWH ((rec.correction n : W1p Vol H 2) + g₂)]
      with x hx
    rw [hx]
  obtain ⟨C, z, hC, hNorm, hz⟩ := exists_regularizedChart_uniformH2_cutoffs
    (show -(1 / 2 : ℝ) < p / 2 - 1 by linarith) (show p / 2 - 1 ≤ 0 by linarith)
    hm hM hΛ hB hB₂ A hA hUpper hLower hDer hWH hWN hWWN v
    (fun n => (rec.correction n).property) rec.value_bound w gW hw
    hη hηc hSupp hη₁ hg hη₂ rec.epsilon_pos (fun n => (rec.viscosity_pos n).le) hLaw
  obtain ⟨r, hr⟩ := exists_actual_H2_of_uniform_cutoffs hDH (hUW.trans hWD) hpq
    u v g₂ rec.tendsto_actual z hC hNorm hOne (fun n => (hz n).2)
  let gU := Wkp.restrictL hUW 2 gW
  have hgU : Wkp.firstOrder 1 gU = W1p.restrictL (hUW.trans hWH) g₂ := by
    rw [show Wkp.firstOrder 1 gU = Wkp.lowerOrder 1 gU from Wkp.firstOrder_one gU]
    rw [show gU = _ from rfl, Wkp.lowerOrder_restrictL, ← Wkp.firstOrder_one, Wkp.restrictL_one, hgW]
    exact W1p.restrictL_restrictL hWH hUW _
  refine ⟨r + gU, ?_⟩
  change W1p.ofExponentLEL hpq (Wkp.firstOrderL 1 (r + gU)) = _
  rw [map_add, map_add, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply, hr, hgU]
  rw [← W1p.restrictL_restrictL hDH (hUW.trans hWD)]
  rw [W1p.ofExponentLEL_restrictL (hUW.trans hWD) hpq (W1p.restrictL hDH g₂)]
  rw [← map_add, sub_add_cancel]

end PLaplaceGenus

#print axioms PLaplaceGenus.AmbientRegularizedRecovery.exists_actual_local_H2
