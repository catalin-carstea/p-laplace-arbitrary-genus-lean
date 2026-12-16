import WolffTestedPhysicalEquation
import WolffAdaptedPChartFluxRead

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators Matrix Gradient Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A tested solution of the normalized correction equation is a
physical weak p-harmonic function in the adapted chart. The background,
the linear transpose and the rough flux remainder share the same test. -/
theorem wolff_adapted_weighted_chart_weak_equation
    {Ω : Opens E} {h : ℝ} {r : ChartH Ω 4} (J : PhysicalClosedH4Jet Ω h r)
    {p κ : ℝ} (hp : 1 < p) (hh : 0 < h) (hκ : 0 < κ)
    (u₀ : E → ℝ) (hu₀ : ∀ x ∈ Ω, DifferentiableAt ℝ u₀ x)
    (γ : E → ℝ) (hγ : ContDiffOn ℝ ∞ γ Ω) (hγpos : ∀ x ∈ Ω, 0 < γ x)
    (P metric : E → Mat₂) (a : E → E)
    (Ptranspose : closure (Ω : Set E) → E →L[ℝ] E)
    (hTrans : ∀ (x : closure (Ω : Set E)) (v : E),
      WithLp.ofLp (Ptranspose x v) = (P x)ᵀ *ᵥ WithLp.ofLp v)
    (ha : ∀ x : closure (Ω : Set E),
      (h * Real.exp (-(x : E) 0 / h)) • Ptranspose x (gradient u₀ x) = a x)
    (haDiff : ∀ x ∈ Ω, DifferentiableAt ℝ (radialPFlux p) (a x))
    (hPdet : ∀ x ∈ Ω, 0 < (P x).det)
    (hMetric : ∀ x ∈ Ω, metric x = (P x)⁻¹ᵀ * (P x)⁻¹)
    (hMetricPos : ∀ x ∈ Ω, (metric x).PosDef)
    (n₀ n₁ D₁ : E → ℝ)
    (hBg : ContDiffOn ℝ 1 (wolffAdaptedBackgroundFlux p h γ P a) Ω)
    (hn₀ : n₀ =ᵐ[(volume : Measure E).restrict Ω] fun x =>
      wolffAdaptedNormalization p h κ γ x * coordinateDivergence (wolffAdaptedBackgroundFlux p h γ P a) x)
    (hLin : WolffTestedFluxDivergence Ω (wolffAdaptedLinearFlux p h γ P a r) D₁)
    (hn₁ : n₁ =ᵐ[(volume : Measure E).restrict Ω] fun x => wolffAdaptedNormalization p h κ γ x * D₁ x)
    (w : ChartVector Ω 3) (v : ChartH Ω 2)
    (hw : ∀ i, (Wkp.value 3 (w i) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      physicalWeightedFluxDifference h p a adaptedCoordinateFrame (wolffCoframeTranspose P)
        (wolffPiolaWeight P γ) r 0 i)
    (hv : (Wkp.value 2 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
      physicalAfterFlux h p adaptedCoordinateFrame (fun x => (κ * γ x)⁻¹) w)
    (heq : ∀ ψ : 𝓓(Ω, ℝ), (∫ x in (Ω : Set E), (ψ : E → ℝ) x *
      (n₀ x + n₁ x + Wkp.value 2 v x)) = 0) :
    ∀ f : 𝓓(Ω, ℝ), (∫ x in (Ω : Set E), fderiv ℝ (f : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (γ x) (metric x))
        (WithLp.ofLp (gradient (correctedChartFunction J u₀) x))))) = 0 := by
  have hWeak := wolff_adapted_physical_weak_equation J hp hh hκ u₀ hu₀ γ hγ hγpos P metric a
    Ptranspose hTrans ha haDiff hPdet hMetric n₀ n₁ D₁ hBg hn₀ hLin hn₁ w v hw hv heq
  intro f
  refine (integral_congr_ae ?_).trans (hWeak f)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact congrArg (fderiv ℝ (f : E → ℝ) x)
    (wolffAdaptedPhysicalFlux_eq_pChartFlux hp γ metric (correctedChartFunction J u₀) x
      (hγpos x hx) (hMetricPos x hx)).symm

#print axioms wolff_adapted_weighted_chart_weak_equation
end PLaplaceGenus.Wolff
