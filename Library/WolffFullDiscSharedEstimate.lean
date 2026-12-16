import WolffDiscRemainderRead

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local notation "Mat" => (Fin 2 × Fin 2)

/-- A full-disc estimate uniform over the finite affine covers at the
given normalized radius and chart constant. -/
def FullDiscSharedEstimate (p A H : ℝ) (N : ℕ) (δ K : ℝ) : Prop :=
      ∀ {ι : Type} [Fintype ι] {Ω : Opens E} {h : ℝ}, 0 < h →
      ∀ (Q : WolffAffineRemainderCover Ω h ι),
      (∀ i, Q.rescaled i = discHalfDiscModel 0 2 false) → Q.overlap ≤ N →
      ∀ (a a' : E → E) (c P G c' P' G' : Mat → E → ℝ) (q q' : E → ℝ),
      WolffRescaledCoefficientJets Q c' P' G' q' H →
      (∀ i, ChartRadialBackground (Q.rescaled i) (a' ∘ affineDilation (Q.center i) h) A) →
      (a' =ᵐ[(Vol).restrict Ω] a) →
      (∀ k, c' k =ᵐ[(Vol).restrict Ω] c k) →
      (∀ k, P' k =ᵐ[(Vol).restrict Ω] P k) →
      (∀ k, G' k =ᵐ[(Vol).restrict Ω] G k) →
      (q' =ᵐ[(Vol).restrict Ω] q) →
      ∀ r s : ChartH Ω 4, normalizedChartNorm h 4 r ≤ δ → normalizedChartNorm h 4 s ≤ δ →
      ∃ (w : ChartVector Ω 3) (z : ChartH Ω 2),
        (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(Vol).restrict Ω]
          physicalWeightedFluxDifference h p a c P G r s j) ∧
        (Wkp.value 2 z : E → ℝ) =ᵐ[(Vol).restrict Ω] physicalAfterFlux h p c q w ∧
        normalizedChartNorm h 2 z ≤ K * (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) *
          normalizedChartNorm h 4 (r - s)

theorem exists_fullDiscSharedEstimate (p A H : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) (N : ℕ) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ FullDiscSharedEstimate p A H N δ K :=
  exists_uniform_fullDisc_remainder_of_ae.{0} p A H hA hH N

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fullDiscSharedEstimate
