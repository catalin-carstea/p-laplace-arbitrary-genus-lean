import WolffDevelopingAtlasRemainder
import WolffDevelopingRemainderScalarRead

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

set_option linter.defProp false in
/-- Assemble the local exact read and normalized estimate into one
graph-valued rough remainder. The proof type shares the selected
graph across the weak read and the estimate. -/
def assemble_developingRemainderPair
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
    {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω)
    (J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i))
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    (p : ℝ) {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (a : M → E) (c P G : (Fin 2 × Fin 2) → M → ℝ) (q : M → ℝ)
    (r s : ChartSobolevGraph Ω 4 J)
    (hLocal : ∀ i, ∃ w : ChartVector (Ω i) 3, ∃ z : AffineSobolevSpace (Ω i) 2,
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalWeightedFluxDifference h p (a ∘ A.read i)
          (fun k => c k ∘ A.read i) (fun k => P k ∘ A.read i) (fun k => G k ∘ A.read i)
          (r.val.2 i) (s.val.2 i) j) ∧
      (Wkp.value 2 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalAfterFlux h p (fun k => c k ∘ A.read i) (q ∘ A.read i) w ∧
      normalizedChartNorm h 2 z ≤ K *
        (normalizedChartNorm h 4 (r.val.2 i) + normalizedChartNorm h 4 (s.val.2 i)) *
        normalizedChartNorm h 4 ((r - s).val.2 i)) :=
  let assembled := exists_developingAtlas_weak_remainder A J hJ p hh hK a c P G q r s hLocal
  let data := assembled.choose_spec.2.choose_spec
  And.intro (DevelopingRemainderRead.of_surfaceScalar (A := A) (J := J) hJ data.1 data.2.2) data.2.1

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.assemble_developingRemainderPair
