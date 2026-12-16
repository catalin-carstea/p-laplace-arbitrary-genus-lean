import WolffAdaptedPhysicalFluxSplit

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators Matrix Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

def wolffAdaptedPhysicalFlux (p : ℝ) (γ : E → ℝ) (metric : E → Mat₂) (u : E → ℝ) (x : E) : E :=
  WithLp.toLp 2 (γ x • fluxVector p (metric x) (WithLp.ofLp (gradient u x)))

def wolffAdaptedBackgroundFlux (p h : ℝ) (γ : E → ℝ) (P : E → Mat₂) (a : E → E) (x : E) : E :=
  WithLp.toLp 2 (wolffMetricFluxAt p h (γ x) (P x) x (a x))

def wolffAdaptedLinearFlux {Ω : Opens E} (p h : ℝ) (γ : E → ℝ) (P : E → Mat₂)
    (a : E → E) (r : ChartH Ω 4) (x : E) : E :=
  WithLp.toLp 2 (fderiv ℝ (wolffMetricFluxAt p h (γ x) (P x) x) (a x)
    (physicalRelativeDisplacement h adaptedCoordinateFrame (wolffCoframeTranspose P) r x))

theorem wolff_corrected_physicalFlux_ae
    {Ω : Opens E} {h : ℝ} {r : ChartH Ω 4} (J : PhysicalClosedH4Jet Ω h r)
    {p : ℝ} (hp : 1 < p) (hh : 0 < h)
    (u₀ : E → ℝ) (hu₀ : ∀ x ∈ Ω, DifferentiableAt ℝ u₀ x)
    (γ : E → ℝ) (P metric : E → Mat₂) (a : E → E)
    (Ptranspose : closure (Ω : Set E) → E →L[ℝ] E)
    (hTrans : ∀ (x : closure (Ω : Set E)) (v : E),
      WithLp.ofLp (Ptranspose x v) = (P x)ᵀ *ᵥ WithLp.ofLp v)
    (ha : ∀ x : closure (Ω : Set E),
      (h * Real.exp (-(x : E) 0 / h)) • Ptranspose x (gradient u₀ x) = a x)
    (haDiff : ∀ x ∈ Ω, DifferentiableAt ℝ (radialPFlux p) (a x))
    (hPdet : ∀ x ∈ Ω, 0 < (P x).det)
    (hMetric : ∀ x ∈ Ω, metric x = (P x)⁻¹ᵀ * (P x)⁻¹) :
    wolffAdaptedPhysicalFlux p γ metric (correctedChartFunction J u₀) =ᵐ[(volume : Measure E).restrict Ω]
      fun x => wolffAdaptedBackgroundFlux p h γ P a x + wolffAdaptedLinearFlux p h γ P a r x +
        physicalWolffFluxWeight p h x • adaptedRadialRemainderFlux h p a
          (wolffCoframeTranspose P) (wolffPiolaWeight P γ) r 0 x := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, wolff_coframe_relativeDisplacement_ae J P,
    adaptedRadialRemainderFlux_piola_ae p h γ a P r] with x hx hz hR
  have he := congrArg WithLp.ofLp
    (normalizedCorrectedClosedGradient_eq J hh u₀ Ptranspose (fun y => a y) ha ⟨x, subset_closure hx⟩)
  simp only [normalizedCorrectedClosedGradient, WithLp.ofLp_smul, WithLp.ofLp_add, hTrans] at he
  rw [← hz hx, ← correctedChartFunction_gradient_eq J le_rfl hh x hx (hu₀ x hx)] at he
  have hsplit := wolff_adapted_metricFlux_split hp hh (hPdet x hx) (γ x) x (a x)
    (physicalRelativeDisplacement h adaptedCoordinateFrame (wolffCoframeTranspose P) r x)
    (gradient (correctedChartFunction J u₀) x) (haDiff x hx) (by simpa only [WithLp.ofLp_add, neg_div] using he)
  apply WithLp.ofLp_injective
  simp only [wolffAdaptedPhysicalFlux, wolffAdaptedBackgroundFlux, wolffAdaptedLinearFlux,
    WithLp.ofLp_toLp, WithLp.ofLp_add, WithLp.ofLp_smul, hMetric x hx, hR]
  rw [smul_comm (physicalWolffFluxWeight p h x)]
  exact hsplit

#print axioms wolff_corrected_physicalFlux_ae
end PLaplaceGenus.Wolff
