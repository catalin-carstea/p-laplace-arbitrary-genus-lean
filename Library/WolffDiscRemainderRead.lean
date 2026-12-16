import WolffDiscHalfDiscRemainder
import WolffWeakRemainderOverlap

noncomputable section

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local notation "Mat" => (Fin 2 × Fin 2)

private theorem fullDiscRemainder_read_congr {Ω : Opens E} (h p C : ℝ)
    (a a' : E → E) (c P G c' P' G' : Mat → E → ℝ) (q q' : E → ℝ)
    (ha : a' =ᵐ[(Vol).restrict Ω] a) (hc : ∀ k, c' k =ᵐ[(Vol).restrict Ω] c k)
    (hP : ∀ k, P' k =ᵐ[(Vol).restrict Ω] P k) (hG : ∀ k, G' k =ᵐ[(Vol).restrict Ω] G k)
    (hq : q' =ᵐ[(Vol).restrict Ω] q) (r s : ChartH Ω 4)
    (hR : ∃ (w : ChartVector Ω 3) (z : ChartH Ω 2),
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(Vol).restrict Ω]
        physicalWeightedFluxDifference h p a' c' P' G' r s j) ∧
      (Wkp.value 2 z : E → ℝ) =ᵐ[(Vol).restrict Ω] physicalAfterFlux h p c' q' w ∧
      normalizedChartNorm h 2 z ≤ C * (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) *
        normalizedChartNorm h 4 (r - s)) :
    ∃ (w : ChartVector Ω 3) (z : ChartH Ω 2),
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(Vol).restrict Ω]
        physicalWeightedFluxDifference h p a c P G r s j) ∧
      (Wkp.value 2 z : E → ℝ) =ᵐ[(Vol).restrict Ω] physicalAfterFlux h p c q w ∧
      normalizedChartNorm h 2 z ≤ C * (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) *
        normalizedChartNorm h 4 (r - s) := by
  refine Exists.elim hR fun w hW => Exists.elim hW fun z hz => ?_
  have hsame : Ω ≤ Ω := le_rfl
  refine ⟨w, z, fun j => ?_, ?_, hz.2.2⟩
  · exact (hz.1 j).trans (physicalWeightedFluxDifference_ae_eq_on_open_overlap hsame hsame h p
      a' a c' c P' P G' G r s r s EventuallyEq.rfl EventuallyEq.rfl ha hc hP hG j)
  · exact hz.2.1.trans (physicalAfterFlux_ae_eq_on_open_overlap hsame hsame h p c' c q' q w w
      (fun _ => EventuallyEq.rfl) hc hq)

/-- On an ambient affine full-disc cover, use globally smooth coefficient
representatives with the literal physical reads on its union. The model
parameters bound a single nonlinear estimate independent of wavelength. -/
theorem exists_uniform_fullDisc_remainder_of_ae
    (p A H : ℝ) (hA : 0 ≤ A) (hH : 0 ≤ H) (N : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧
      ∀ {ι : Type*} [Fintype ι] {Ω : Opens E} {h : ℝ}, 0 < h →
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
      ∀ r s : ChartH Ω 4, normalizedChartNorm h 4 r ≤ ε → normalizedChartNorm h 4 s ≤ ε →
      ∃ (w : ChartVector Ω 3) (z : ChartH Ω 2),
        (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(Vol).restrict Ω]
          physicalWeightedFluxDifference h p a c P G r s j) ∧
        (Wkp.value 2 z : E → ℝ) =ᵐ[(Vol).restrict Ω] physicalAfterFlux h p c q w ∧
        normalizedChartNorm h 2 z ≤ C * (normalizedChartNorm h 4 r + normalizedChartNorm h 4 s) *
          normalizedChartNorm h 4 (r - s) := by
  have hFull := exists_uniform_normalized_wolff_remainder_discHalfDisc 0
    (by norm_num : (0 : ℝ) < 2) p A H hA hH N
  refine Exists.elim hFull fun ε hEps => Exists.elim hEps fun C hData => ?_
  refine ⟨ε, C, hData.1, hData.2.1, ?_⟩
  intro ι _ Ω h hh Q hshape hN a a' c P G c' P' G' q q' hjet hb ha hc hP hG hq r s hr hs
  have hex := hData.2.2 (Ω := Ω) (h := h) hh Q (fun _ => false) hshape hN a' c' P' G' q'
    hjet hb r s hr hs
  exact fullDiscRemainder_read_congr h p C a a' c P G c' P' G' q q' ha hc hP hG hq r s hex

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_fullDisc_remainder_of_ae
