import WolffCorrectedPhysicalFluxRead
import WolffFluxDivergenceReads

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal ContDiff BigOperators Matrix Gradient Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

def wolffAdaptedNormalization (p h κ : ℝ) (γ : E → ℝ) (x : E) : ℝ :=
  h ^ p * Real.exp (-((p - 1) * x 0 / h)) / (κ * γ x)

theorem wolffAdaptedNormalization_pos {p h κ : ℝ} (hh : 0 < h) (hκ : 0 < κ)
    {γ : E → ℝ} {x : E} (hγ : 0 < γ x) :
    0 < wolffAdaptedNormalization p h κ γ x :=
  div_pos (mul_pos (Real.rpow_pos_of_pos hh _) (Real.exp_pos _)) (mul_pos hκ hγ)

theorem wolffAdaptedNormalization_contDiffOn {p h κ : ℝ} (hκ : 0 < κ)
    {γ : E → ℝ} {Ω : Opens E} (hγ : ContDiffOn ℝ ∞ γ Ω) (hγpos : ∀ x ∈ Ω, 0 < γ x) :
    ContDiffOn ℝ ∞ (wolffAdaptedNormalization p h κ γ) Ω := by
  have hX : ContDiffOn ℝ ∞ (fun x : E => x 0) (Ω : Set E) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn
  exact (contDiffOn_const.mul ((contDiffOn_const.mul hX).div_const h).neg.exp).div
    (contDiffOn_const.mul hγ) (fun x hx => (mul_pos hκ (hγpos x hx)).ne')

theorem wolffFluxTestIntegrand_eq_fderiv {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (F : E → E) (x : E) :
    wolffFluxTestIntegrand φ F x = fderiv ℝ (φ : E → ℝ) x (F x) := by
  have hrepr : ∑ i, F x i • chartAxis i = F x :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (F x)
  conv_rhs => rw [← hrepr, map_sum]
  simp only [wolffFluxTestIntegrand, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
    map_smul, smul_eq_mul, mul_comm]

/-- A tested solution of the normalized correction equation is a
physical weak p-harmonic function in the adapted chart. The background,
the linear transpose and the rough flux remainder share the same test. -/
theorem wolff_adapted_physical_weak_equation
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
    ∀ φ : 𝓓(Ω, ℝ), (∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (wolffAdaptedPhysicalFlux p γ metric (correctedChartFunction J u₀) x)) = 0 := by
  obtain ⟨D₂, hD₂, hn₂⟩ := wolffTestedFluxDivergence_of_rough_remainder p h κ hh γ a
    (wolffCoframeTranspose P) (wolffPiolaWeight P γ) r w v hw hv
  intro φ
  simp_rw [← wolffFluxTestIntegrand_eq_fderiv φ
    (wolffAdaptedPhysicalFlux p γ metric (correctedChartFunction J u₀))]
  exact physical_weak_flux_of_tested_normalized_correction (wolffAdaptedNormalization p h κ γ)
    (wolffAdaptedNormalization_contDiffOn hκ hγ hγpos)
    (fun x hx => wolffAdaptedNormalization_pos hh hκ (hγpos x hx))
    _ _ _ _ _ D₁ D₂ n₀ n₁ _ (wolffTestedFluxDivergence_of_contDiffOn _ hBg) hLin hD₂
    (wolff_corrected_physicalFlux_ae J hp hh u₀ hu₀ γ P metric a Ptranspose hTrans ha haDiff hPdet hMetric)
    hn₀ hn₁ hn₂ heq φ

#print axioms wolff_adapted_physical_weak_equation
end PLaplaceGenus.Wolff
