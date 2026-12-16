import WolffRemainderFiniteModels
import WolffAffineDiscGeometry

noncomputable section
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Finite-shape specialization to full discs and flat half-discs. The
radial and multiplication estimates are supplied by their canonical local
producers for both shapes. -/
theorem exists_uniform_normalized_wolff_remainder_discHalfDisc
    (k : Fin 2) {radius : ℝ} (hradius : 0 < radius)
    (p A H : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) (N : ℕ) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ {ι : Type*} [Fintype ι] {Ω : Opens E} {h : ℝ}, 0 < h →
      ∀ (Q : WolffAffineRemainderCover Ω h ι) (shape : ι → Bool),
      (∀ i, Q.rescaled i = discHalfDiscModel k radius (shape i)) → Q.overlap ≤ N →
      ∀ (a : E → E) (c P G : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ),
      WolffRescaledCoefficientJets Q c P G q H →
      (∀ i, ChartRadialBackground (Q.rescaled i) (a ∘ affineDilation (Q.center i) h) A) →
      ∀ r s : ChartH Ω 4, normalizedChartNorm h 4 r ≤ ε → normalizedChartNorm h 4 s ≤ ε →
      ∃ w : ChartVector Ω 3, ∃ v : ChartH Ω 2,
        (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
          physicalWeightedFluxDifference h p a c P G r s j) ∧
        (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
          physicalAfterFlux h p c q w ∧
        normalizedChartNorm h 2 v ≤ K * (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) *
          normalizedChartNorm h 4 (r - s) :=
  exists_uniform_normalized_wolff_remainder_of_finite_models (discHalfDiscModel k radius)
    (discHalfDiscModel_compact k radius) (discHalfDiscModel_hasH3Mul k hradius)
    p A H hH N (discHalfDiscModel_vector_estimate k hradius p A hA)

#print axioms exists_uniform_normalized_wolff_remainder_discHalfDisc
end PLaplaceGenus.Wolff
