import WolffUndoNormalizedTest
import WolffPhysicalMetricRemainder
import CoordinatePiola

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Sum the coordinate weak derivative identities on the same compactly
supported chart test. -/
theorem wolffTestedFluxDivergence_of_axis_derivatives {Ω : Opens E} (F : E → E)
    (D : Fin 2 → E → ℝ)
    (hD : ∀ j, HasWeakLineDerivOn (volume : Measure E) Ω (fun x => F x j) (D j) (chartAxis j)) :
    WolffTestedFluxDivergence Ω F (fun x => ∑ j, D j x) := by
  refine ⟨fun j => (hD j).locallyIntegrableOn, ?_, ?_⟩
  · exact locallyIntegrableOn_finsetSum _ (fun j _ => (hD j).locallyIntegrableOn_deriv)
  · intro φ
    unfold wolffFluxTestIntegrand
    simp only [Finset.mul_sum]
    have hIntF (j : Fin 2) : Integrable (fun x => lineDeriv ℝ (φ : E → ℝ) x (chartAxis j) * F x j)
        ((volume : Measure E).restrict Ω) :=
      (integrable_lineDeriv_smul_of_locallyIntegrableOn (hD j).locallyIntegrableOn φ (chartAxis j)).restrict
    have hIntD (j : Fin 2) : Integrable (fun x => (φ : E → ℝ) x * D j x)
        ((volume : Measure E).restrict Ω) :=
      (TestFunction.integrable_smul φ (hD j).locallyIntegrableOn_deriv).restrict
    rw [integral_finsetSum _ (fun j _ => hIntF j), integral_finsetSum _ (fun j _ => hIntD j),
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have htest := (hD j).integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (chartAxis j),
      ← setIntegral_smul_eq_integral_smul φ] at htest
    exact htest

/-- The ordinary divergence of the smooth background flux gives its actual
tested physical density. -/
theorem wolffTestedFluxDivergence_of_contDiffOn {Ω : Opens E} (F : E → E)
    (hF : ContDiffOn ℝ 1 F Ω) :
    WolffTestedFluxDivergence Ω F (coordinateDivergence F) := by
  let D (i : Fin 2) (x : E) := fderiv ℝ (fun y => F y i) x (chartAxis i)
  have hD (i : Fin 2) : HasWeakLineDerivOn (volume : Measure E) Ω
      (fun x => F x i) (D i) (chartAxis i) := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hF
    exact (h.hasWeakFDerivOn_fderiv).hasWeakLineDerivOn (chartAxis i)
  have he : coordinateDivergence F = fun x => ∑ i, D i x :=
    funext fun x => coordinateDivergence_eq_sum F x
  exact he.symm ▸ wolffTestedFluxDivergence_of_axis_derivatives F D hD

/-- The rough radial flux remainder and its normalized H² value determine
a physical flux and its signed tested divergence. -/
theorem wolffTestedFluxDivergence_of_rough_remainder
    {Ω : Opens E} (p h κ : ℝ) (hh : 0 < h) (γ : E → ℝ)
    (a : E → E) (P G : (Fin 2 × Fin 2) → E → ℝ) (r : ChartH Ω 4)
    (w : ChartVector Ω 3) (v : ChartH Ω 2)
    (hw : ∀ i, (Wkp.value 3 (w i) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      physicalWeightedFluxDifference h p a adaptedCoordinateFrame P G r 0 i)
    (hv : (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      physicalAfterFlux h p adaptedCoordinateFrame (fun x => (κ * γ x)⁻¹) w) :
    ∃ D : E → ℝ,
      WolffTestedFluxDivergence Ω
        (fun x => physicalWolffFluxWeight p h x • adaptedRadialRemainderFlux h p a P G r 0 x) D ∧
      (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        fun x => (h ^ p * Real.exp (-((p - 1) * x 0 / h)) / (κ * γ x)) * D x := by
  obtain ⟨D, hD, hRead⟩ := adaptedRadialRemainderFlux_weakPiola_read p h κ hh γ a P G r 0 w v hw hv
  refine ⟨fun x => ∑ i, D i x, ?_, hRead⟩
  exact wolffTestedFluxDivergence_of_axis_derivatives _ D hD

#print axioms wolffTestedFluxDivergence_of_contDiffOn
#print axioms wolffTestedFluxDivergence_of_rough_remainder
end PLaplaceGenus.Wolff
