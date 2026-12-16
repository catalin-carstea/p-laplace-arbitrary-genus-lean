import HolomorphicTraceSecondSolution
import HolomorphicTraceClaimCGO
import HolomorphicTraceClaimCurrent
import BoundaryMeasureIdentityGreen

/-!
# Lemma 9: the current field `hcur` from complex chart readings

Pointwise algebra and calculus connecting the real face currents
`(C₁ ∇v₁)₀ = (C₂ ∇v₂)₀` of `exists_secondSolution_sameFaceCurrent` with the field `hcur` of
`HolomorphicTraceCGOSegment`.

* `surfaceChartCovector_eq_fderivWithin` : on the closed chart core the chart covector of a
  smooth function is its one-sided derivative within the core.
* `chartCovector_of_complexReading` : if `W ∘ Φ = u + i w` near `q` within a set with unique
  derivatives, the one-sided covectors of `u, w` are `Pᵀ (Re L 1, Re L i)` and
  `Pᵀ (Im L 1, Im L i)` with `L = W'(Φ q)` and `P = chartComplexJacobian Φ'(q)`.
* `isoStar_current_eq_of_complexReadings` : the pointwise `hcur` identity from two complex
  readings, conformal chart Jacobians and the face currents of real and imaginary parts.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

/-- The real matrix of an `ℝ`-linear map `ChartPlane → ℂ` (columns: images of `e₀, e₁` in
`(re, im)`). For `Φ = e ∘ chartComplexIso` it is `complexRealJacobian e'`. -/
def chartComplexJacobian (D : E →L[ℝ] ℂ) : Mat₂ :=
  !![(D (EuclideanSpace.single 0 1)).re, (D (EuclideanSpace.single 1 1)).re;
    (D (EuclideanSpace.single 0 1)).im, (D (EuclideanSpace.single 1 1)).im]

/-- **Chain rule for complex readings.** -/
theorem chartCovector_of_complexReading {K : Set E} {q : E} (hK : UniqueDiffWithinAt ℝ K q)
    (hqK : q ∈ K) {Φ : E → ℂ} {D : E →L[ℝ] ℂ} (hΦ : HasFDerivAt Φ D q) {W : ℂ → ℂ}
    (hW : DifferentiableAt ℝ W (Φ q)) {u w : E → ℝ}
    (hread : ∀ᶠ y in 𝓝[K] q, W (Φ y) = (u y : ℂ) + I * (w y : ℂ)) :
    (fun l : Fin 2 => fderivWithin ℝ u K q (EuclideanSpace.single l 1)) =
        (chartComplexJacobian D)ᵀ *ᵥ
          ![(fderiv ℝ W (Φ q) 1).re, (fderiv ℝ W (Φ q) I).re] ∧
      (fun l : Fin 2 => fderivWithin ℝ w K q (EuclideanSpace.single l 1)) =
        (chartComplexJacobian D)ᵀ *ᵥ
          ![(fderiv ℝ W (Φ q) 1).im, (fderiv ℝ W (Φ q) I).im] := by
  set L := fderiv ℝ W (Φ q)
  have hcomp : HasFDerivAt (fun y => W (Φ y)) (L.comp D) q := hW.hasFDerivAt.comp q hΦ
  have hre : HasFDerivAt (fun y => (W (Φ y)).re) (reCLM.comp (L.comp D)) q :=
    reCLM.hasFDerivAt.comp q hcomp
  have him : HasFDerivAt (fun y => (W (Φ y)).im) (imCLM.comp (L.comp D)) q :=
    imCLM.hasFDerivAt.comp q hcomp
  have hq := hread.self_of_nhdsWithin hqK
  have hu : HasFDerivWithinAt u (reCLM.comp (L.comp D)) K q := by
    refine hre.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hread] with y hy
      rw [hy]; simp
    · rw [hq]; simp
  have hw : HasFDerivWithinAt w (imCLM.comp (L.comp D)) K q := by
    refine him.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hread] with y hy
      rw [hy]; simp
    · rw [hq]; simp
  rw [hu.fderivWithin hK, hw.fderivWithin hK]
  constructor <;>
  · funext l
    simp only [ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply]
    rw [clm_apply_eq_re_im L (D (EuclideanSpace.single l 1))]
    fin_cases l <;>
      simp [chartComplexJacobian, mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]

/-- **Pointwise `hcur` from complex readings.** -/
theorem isoStar_current_eq_of_complexReadings {C₁ C₂ : Mat₂} (hC₁ : 0 < C₁.det)
    (hC₂ : 0 < C₂.det) {K : Set E} {q : E} (hK : UniqueDiffWithinAt ℝ K q) (hqK : q ∈ K)
    {Φ₁ Φ₂ : E → ℂ} {D₁ D₂ : E →L[ℝ] ℂ} (hΦ₁ : HasFDerivAt Φ₁ D₁ q) (hΦ₂ : HasFDerivAt Φ₂ D₂ q)
    (hdet₁ : (chartComplexJacobian D₁).det ≠ 0) (hdet₂ : (chartComplexJacobian D₂).det ≠ 0)
    (hP₁ : chartComplexJacobian D₁ * normalizedDensity C₁ * (chartComplexJacobian D₁)ᵀ =
      (chartComplexJacobian D₁).det • (1 : Mat₂))
    (hP₂ : chartComplexJacobian D₂ * normalizedDensity C₂ * (chartComplexJacobian D₂)ᵀ =
      (chartComplexJacobian D₂).det • (1 : Mat₂))
    {W₁ W₂ : ℂ → ℂ} (hW₁ : DifferentiableAt ℝ W₁ (Φ₁ q)) (hW₂ : DifferentiableAt ℝ W₂ (Φ₂ q))
    {u₁ w₁ u₂ w₂ : E → ℝ}
    (hread₁ : ∀ᶠ y in 𝓝[K] q, W₁ (Φ₁ y) = (u₁ y : ℂ) + I * (w₁ y : ℂ))
    (hread₂ : ∀ᶠ y in 𝓝[K] q, W₂ (Φ₂ y) = (u₂ y : ℂ) + I * (w₂ y : ℂ))
    (hfre : (C₁ *ᵥ fun l => fderivWithin ℝ u₁ K q (EuclideanSpace.single l 1)) 0 =
      (C₂ *ᵥ fun l => fderivWithin ℝ u₂ K q (EuclideanSpace.single l 1)) 0)
    (hfim : (C₁ *ᵥ fun l => fderivWithin ℝ w₁ K q (EuclideanSpace.single l 1)) 0 =
      (C₂ *ᵥ fun l => fderivWithin ℝ w₂ K q (EuclideanSpace.single l 1)) 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ^ 2 = Real.sqrt C₁.det) (hs₂ : s₂ ^ 2 = Real.sqrt C₂.det) :
    (s₁ : ℂ) ^ 2 * isoStar (fderiv ℝ W₁ (Φ₁ q)) (D₁ (EuclideanSpace.single 1 (-1))) =
      (s₂ : ℂ) ^ 2 * isoStar (fderiv ℝ W₂ (Φ₂ q)) (D₂ (EuclideanSpace.single 1 (-1))) := by
  obtain ⟨hre₁, him₁⟩ := chartCovector_of_complexReading hK hqK hΦ₁ hW₁ hread₁
  obtain ⟨hre₂, him₂⟩ := chartCovector_of_complexReading hK hqK hΦ₂ hW₂ hread₂
  have hV (D : E →L[ℝ] ℂ) : ![(D (EuclideanSpace.single 1 (-1))).re,
      (D (EuclideanSpace.single 1 (-1))).im] = chartComplexJacobian D *ᵥ ![0, -1] := by
    have h : EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) = (-1 : ℝ) • EuclideanSpace.single 1 1 := by
      ext m; fin_cases m <;> simp
    rw [h, map_smul]
    funext m
    fin_cases m <;> simp [chartComplexJacobian, mulVec, dotProduct, Fin.sum_univ_two]
  exact hcur_of_face_currents hC₁ hC₂ hdet₁ hdet₂ hP₁ hP₂ _ _ hre₁ him₁ hre₂ him₂ (hV D₁) (hV D₂)
    hs₁ hs₂ hfre hfim

end PLaplaceGenus

#print axioms PLaplaceGenus.chartCovector_of_complexReading
#print axioms PLaplaceGenus.isoStar_current_eq_of_complexReadings
