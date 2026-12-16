import WolffWeakPiolaRead
import WolffPhysicalDisplacement

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The adapted chart coefficient of the ordinary coordinate derivatives. -/
def adaptedCoordinateFrame (i : Fin 2 × Fin 2) (_ : E) : ℝ :=
  if i.1 = i.2 then 1 else 0

/-- The actual radial remainder flux in an adapted chart, written as a
Euclidean vector. It owns the two components used in the weak divergence. -/
def adaptedRadialRemainderFlux {Ω : Opens E} (h p : ℝ) (a : E → E)
    (P G : (Fin 2 × Fin 2) → E → ℝ) (r s : ChartH Ω 4) (x : E) : E :=
  WithLp.toLp 2 fun j => physicalWeightedFluxDifference h p a adaptedCoordinateFrame P G r s j x

/-- The rough radial remainder's graph value is the exact normalized
physical Piola divergence in an adapted chart, expressed by weak
directional derivatives of the true physical flux. -/
theorem adaptedRadialRemainderFlux_weakPiola_read
    {Ω : Opens E} (p h κ : ℝ) (hh : 0 < h) (γ : E → ℝ)
    (a : E → E) (P G : (Fin 2 × Fin 2) → E → ℝ) (r s : ChartH Ω 4)
    (w : ChartVector Ω 3) (v : ChartH Ω 2)
    (hw : ∀ i, (Wkp.value 3 (w i) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      physicalWeightedFluxDifference h p a adaptedCoordinateFrame P G r s i)
    (hv : (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      physicalAfterFlux h p adaptedCoordinateFrame (fun x => (κ * γ x)⁻¹) w) :
    ∃ D : Fin 2 → E → ℝ,
      (∀ i, HasWeakLineDerivOn (volume : Measure E) Ω
        (fun x => physicalWolffFluxWeight p h x * adaptedRadialRemainderFlux h p a P G r s x i)
        (D i) (chartAxis i)) ∧
      (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        fun x => (h ^ p * Real.exp (-((p - 1) * x 0 / h)) / (κ * γ x)) * ∑ i, D i x := by
  obtain ⟨D, hD, hRead⟩ := physicalAfterFlux_ae_of_weak_piola p h κ hh γ w
    (adaptedRadialRemainderFlux h p a P G r s) (fun i => hw i)
  exact ⟨D, hD, hv.trans hRead⟩

#print axioms adaptedRadialRemainderFlux_weakPiola_read
end PLaplaceGenus.Wolff
