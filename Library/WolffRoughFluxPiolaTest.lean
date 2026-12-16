import WolffRoughFluxPiolaResidual

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The test identity for the physical weak Piola divergence of the
radial remainder. The same density gives the normalized W² graph value. -/
theorem adaptedRadialRemainderFlux_weakPiola_test
    {Ω : Opens E} (p h κ : ℝ) (hh : 0 < h) (γ : E → ℝ)
    (a : E → E) (P G : (Fin 2 × Fin 2) → E → ℝ) (r s : ChartH Ω 4)
    (w : ChartVector Ω 3) (v : ChartH Ω 2)
    (hw : ∀ i, (Wkp.value 3 (w i) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      physicalWeightedFluxDifference h p a adaptedCoordinateFrame P G r s i)
    (hv : (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      physicalAfterFlux h p adaptedCoordinateFrame (fun x => (κ * γ x)⁻¹) w) :
    ∃ R : E → ℝ,
      (∀ φ : 𝓓(Ω, ℝ),
        (∫ x, ∑ i, lineDeriv ℝ (φ : E → ℝ) x (chartAxis i) *
          (physicalWolffFluxWeight p h x * adaptedRadialRemainderFlux h p a P G r s x i)) =
        -∫ x, (φ : E → ℝ) x * R x) ∧
      (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        fun x => (h ^ p * Real.exp (-((p - 1) * x 0 / h)) / (κ * γ x)) * R x := by
  obtain ⟨D, hD, hRead⟩ := adaptedRadialRemainderFlux_weakPiola_read p h κ hh γ a P G r s w v hw hv
  refine ⟨fun x => ∑ i, D i x, ?_, hRead⟩
  intro φ
  simp only [Finset.mul_sum]
  have h1 (i : Fin 2) : Integrable (fun x : E => lineDeriv ℝ (φ : E → ℝ) x (chartAxis i) *
      (physicalWolffFluxWeight p h x * adaptedRadialRemainderFlux h p a P G r s x i)) := by
    simpa only [smul_eq_mul] using
      integrable_lineDeriv_smul_of_locallyIntegrableOn (hD i).locallyIntegrableOn φ (chartAxis i)
  have h2 (i : Fin 2) : Integrable (fun x : E => (φ : E → ℝ) x * D i x) := by
    simpa only [smul_eq_mul] using TestFunction.integrable_smul φ (hD i).locallyIntegrableOn_deriv
  rw [integral_finsetSum _ (fun i _ => h1 i), integral_finsetSum _ (fun i _ => h2 i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [smul_eq_mul] using (hD i).integral_lineDeriv_smul_eq_neg_integral_smul φ

#print axioms adaptedRadialRemainderFlux_weakPiola_test
end PLaplaceGenus.Wolff
