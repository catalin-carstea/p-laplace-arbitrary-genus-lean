import ActualRegularizedFlatFaceCutoff
import FlatFaceCutoffH2Norm

open Filter Set MeasureTheory TopologicalSpace TauCeti Matrix
open scoped ENNReal ContDiff Gradient Distributions Matrix.Norms.Frobenius

noncomputable section

namespace PLaplaceGenus

private abbrev E := NormalPlane
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 4500000 in
/-- For a sequence of actual regularized flat-face equations the common
smooth lift and bounded residual values give a uniform H² graph bound
for the squared cutoff. The viscosity and regularization do not enter
the resulting bound. -/
theorem exists_actual_regularized_flatFace_uniformH2
    {a s m M Λ B B₂ V : ℝ} (hs₀ : -(1 / 2 : ℝ) < s) (hs₁ : s ≤ 0)
    (hm : 0 < m) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hB : 0 ≤ B) (hB₂ : 0 ≤ B₂)
    {A : E → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    (hUpper : ∀ x, ‖A x‖ ≤ M) (hLower : ∀ x v, m * ‖v‖ ≤ ‖A x v‖)
    (hDer : ∀ x, ‖fderiv ℝ A x‖ ≤ Λ)
    {U : Opens E} (hU : U ≤ normalHalfSpace a)
    (v : ℕ → W1p (Vol) (normalHalfSpace a) 2)
    (hv : ∀ n, v n ∈ w1p0Submodule Vol (normalHalfSpace a) 2)
    (hV : ∀ n, ‖W1p.value (v n)‖ ≤ V)
    (u : ℕ → Wkp Vol U 2 2) (lift : Wkp Vol U 2 2)
    (hu : ∀ n, Wkp.firstOrder 1 (u n) = W1p.restrictL hU (v n))
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hSupp : tsupport η ∩ (normalHalfSpace (E := ℝ) a : Set E) ⊆ U)
    (hη₁ : ∀ x, |η x| ≤ 1) (hg : ∀ x, ‖∇ η x‖ ≤ B)
    (hη₂ : ∀ x, ‖fderiv ℝ (∇ (fun y => η y ^ 2)) x‖ ≤ B₂)
    {ε δ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hweak : ∀ n (φ : 𝓓(U, ℝ)), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (regularizedFactoredFlux s (ε n) (δ n) (A x) (W1p.gradient (Wkp.firstOrder 1 (u n + lift)) x)) = 0) :
    ∃ (C : ℝ) (w : ℕ → Wkp Vol (normalHalfSpace a) 2 2),
      0 ≤ C ∧ (∀ n, ‖w n‖ ≤ C) ∧
      ∀ n, Wkp.firstOrder 1 (w n) ∈ w1p0Submodule Vol (normalHalfSpace a) 2 ∧
        (Wkp.value 2 (w n) : E → ℝ) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)]
          fun x => η x ^ 2 * W1p.value (v n) x := by
  obtain ⟨q, hq, hq₁, hCut⟩ :=
    exists_actual_regularized_flatFace_Cordes_cutoff (a := a) hs₀ hs₁ hm hM hΛ hB hB₂ hA hUpper hLower hDer
  choose w hw₀ hw hBound using fun n => hCut hU (v n) (hv n) (u n) lift (hu n)
    hη hηc hSupp hη₁ hg hη₂ (hε n) (hδ n) (hweak n)
  let ν := (Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)
  let K := ((1 + 2 * s) * m ^ 2)⁻¹ * ((Module.finrank ℝ E : ℝ) * ((2 + 2 * |s|) * M * Λ))
  let C := K + 2 * (‖(1 : Mat)‖ + q) * (4 * B + B₂)
  let c := C / (1 - q)
  let ℓ := (U : Set E).indicator fun x =>
    K * ‖W1p.gradient (Wkp.firstOrder 1 lift) x‖ +
      (‖(1 : Mat)‖ + q) * ‖normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 lift x)‖
  let J := c * (2 * c + 2 * B + 2 + (c + 1))
  let b := 2 * ((eLpNorm ℓ 2 ν).toReal / (1 - q))
  have hJ : 0 ≤ J := by
    have hs : 0 ≤ 1 + 2 * s := by linarith
    have hd : 0 ≤ 1 - q := by linarith
    dsimp [J, c, C, K]
    positivity
  have hTop (n : ℕ) : (eLpNorm (fun x => normalPlaneOperatorMatrixL (Wkp.iteratedGradient 1 (w n) x)) 2 ν).toReal ≤
      J * V + b := (show _ ≤ J * ‖W1p.value (v n)‖ + b from hBound n).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hV n) hJ) _)
  let C₀ := 2 * V + 5 * (J * V + b)
  have hC₀ (n : ℕ) : ‖w n‖ ≤ C₀ := by
    have h := flatFace_squaredCutoff_H2_norm_bound (v n) (w n) (hw₀ n) hη₁ (hw n)
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hV n) (by norm_num))
      (mul_le_mul_of_nonneg_left (hTop n) (by norm_num)))
  exact ⟨C₀, w, (norm_nonneg _).trans (hC₀ 0), hC₀, fun n => ⟨hw₀ n, hw n⟩⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_actual_regularized_flatFace_uniformH2
