import WolffRemainderChartData

noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The order-three weighted flux is glued on the bounded-overlap affine cover
before applying the global scaled divergence. -/
theorem exists_global_weightedFlux_remainder
    {ι : Type*} [Fintype ι] {Ω : Opens E} {h : ℝ} (hh : 0 < h)
    (Q : WolffAffineRemainderCover Ω h ι) (p A : ℝ) (a : E → E)
    (c P G : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ)
    {J P₀ G₀ D₀ Q₀ δ C : ℝ} (hJ : 0 ≤ J) (hP₀ : 0 ≤ P₀) (hG₀ : 0 ≤ G₀)
    (hC : 0 ≤ C)
    (M : WolffRemainderChartCoefficients Q J P₀ G₀ D₀ Q₀ c P G q)
    (hRad : ∀ i, ChartRadialBound (Q.rescaled i) p A δ C)
    (ha : ∀ i, ChartRadialBackground (Q.rescaled i) (a ∘ affineDilation (Q.center i) h) A)
    (r s : ChartH Ω 4) :
    let S := 2 * P₀ * (1 + 2 * J)
    Real.sqrt (Q.overlap : ℝ) * normalizedChartNorm h 4 r ≤ δ / (S + 1) →
    Real.sqrt (Q.overlap : ℝ) * normalizedChartNorm h 4 s ≤ δ / (S + 1) →
    ∃ w : ChartVector Ω 3,
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        physicalWeightedFluxDifference h p a c P G r s j) ∧
      ∀ j, normalizedChartNorm h 3 (w j) ≤ (Q.overlap : ℝ) * (2 * G₀ * C * S ^ 2) *
        (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) * normalizedChartNorm h 4 (r - s) := by
  intro S hr hs
  dsimp only [S] at hr hs ⊢
  have hK : 0 ≤ 2 * G₀ * C * (2 * P₀ * (1 + 2 * J)) ^ 2 := by positivity
  have hcoord (j : Fin 2) : ∃ w : ChartH Ω 3,
      (Wkp.value 3 w : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        physicalWeightedFluxDifference h p a c P G r s j ∧
      normalizedChartNorm h 3 w ≤ (Q.overlap : ℝ) *
        (2 * G₀ * C * (2 * P₀ * (1 + 2 * J)) ^ 2) *
        (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) * normalizedChartNorm h 4 (r - s) := by
    apply exists_normalized_global_remainder_on_affine_cover hh Q (k := 4) (l := 3) r s
      (δ := δ / (2 * P₀ * (1 + 2 * J) + 1)) hK hr hs
    intro i u v hu hv hu₀ hv₀
    have hout := exists_chart_weightedFlux_component_pullback
      (U := Q.rescaled i) (V := Q.phys i) (Ω := Ω) (h := h)
      (Q.center i) hh (Q.image i) (Q.phys_le i)
      (J := J) (P₀ := P₀) (G₀ := G₀) (p := p) (A := A) (δ := δ) (C := C)
      hJ hP₀ hG₀ hC (M.forInput i) (M.forTranspose i) (M.forWeight i)
      (c := c) (P := P) (G := G)
      (M.readInput i) (M.readTranspose i) (M.readWeight i)
      (hRad i) a (ha i).smooth (ha i).range_first (ha i).high
      r s u v hu hv hu₀ hv₀ j
    exact hout
  exact ⟨fun j => (hcoord j).choose,
    fun j => (hcoord j).choose_spec.1, fun j => (hcoord j).choose_spec.2⟩

/-- Global normalized quadratic bound on the actual weighted flux and the
normalized scalar remainder after scaled divergence. The geometry, coefficient
pullbacks and normalized background bounds are supplied independently of r and s. -/
theorem exists_global_normalized_wolff_remainder
    {ι : Type*} [Fintype ι] {Ω : Opens E} {h : ℝ} (hh : 0 < h)
    (Q : WolffAffineRemainderCover Ω h ι) (p A : ℝ) (a : E → E)
    (c P G : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ)
    {J P₀ G₀ D₀ Q₀ δ C : ℝ} (hJ : 0 ≤ J) (hP₀ : 0 ≤ P₀) (hG₀ : 0 ≤ G₀)
    (hD₀ : 0 ≤ D₀) (hQ₀ : 0 ≤ Q₀) (hC : 0 ≤ C)
    (M : WolffRemainderChartCoefficients Q J P₀ G₀ D₀ Q₀ c P G q)
    (hRad : ∀ i, ChartRadialBound (Q.rescaled i) p A δ C)
    (ha : ∀ i, ChartRadialBackground (Q.rescaled i) (a ∘ affineDilation (Q.center i) h) A)
    (r s : ChartH Ω 4) :
    let S := 2 * P₀ * (1 + 2 * J)
    Real.sqrt (Q.overlap : ℝ) * normalizedChartNorm h 4 r ≤ δ / (S + 1) →
    Real.sqrt (Q.overlap : ℝ) * normalizedChartNorm h 4 s ≤ δ / (S + 1) →
    ∃ w : ChartVector Ω 3, ∃ v : ChartH Ω 2,
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        physicalWeightedFluxDifference h p a c P G r s j) ∧
      (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        physicalAfterFlux h p c q w ∧
      normalizedChartNorm h 2 v ≤
        (Real.sqrt (Q.overlap : ℝ) * (Q₀ * (|p - 1| + 4 * D₀)) *
          Real.sqrt 2 * (Q.overlap : ℝ) * (2 * G₀ * C * S ^ 2)) *
        (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) * normalizedChartNorm h 4 (r - s) := by
  intro S hr hs
  obtain ⟨w, hw, hnorm⟩ := exists_global_weightedFlux_remainder hh Q p A a c P G q
    hJ hP₀ hG₀ hC M hRad ha r s hr hs
  obtain ⟨v, hv, hV⟩ := exists_global_afterFlux_of_affine_cover hh Q p c q hD₀ hQ₀
    M.forDivergence M.forDivide M.readDivergence M.readDivide w
  let Λ := (Q.overlap : ℝ) * (2 * G₀ * C * S ^ 2) *
    (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) * normalizedChartNorm h 4 (r - s)
  have hΛ : 0 ≤ Λ := by
    dsimp [Λ]
    exact mul_nonneg (mul_nonneg (by positivity)
      (add_nonneg (normalizedChartNorm_nonneg hh 4 r) (normalizedChartNorm_nonneg hh 4 s)))
      (normalizedChartNorm_nonneg hh 4 (r - s))
  have hsum : (∑ j, normalizedChartNorm h 3 (w j) ^ 2) ≤ 2 * Λ ^ 2 := by
    rw [← show (∑ _j : Fin 2, Λ ^ 2) = 2 * Λ ^ 2 by simp]
    exact Finset.sum_le_sum fun j _ =>
      (sq_le_sq₀ (normalizedChartNorm_nonneg hh 3 (w j)) hΛ).mpr (hnorm j)
  have hroot : Real.sqrt (∑ j, normalizedChartNorm h 3 (w j) ^ 2) ≤ Real.sqrt 2 * Λ := by
    have h := Real.sqrt_le_sqrt hsum
    rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hΛ] at h
  refine ⟨w, v, hw, hv, hV.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hroot (by positivity)).trans_eq (by dsimp [Λ]; ring)

#print axioms exists_global_weightedFlux_remainder
#print axioms exists_global_normalized_wolff_remainder
end PLaplaceGenus.Wolff
