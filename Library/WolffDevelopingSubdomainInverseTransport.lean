import WolffDevelopingSubdomainGraph
import WolffDevelopingAtlasChartRead

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {Ω : ι → Opens E}

/-- The same atlas read, expressed on ambient restricted L² classes
for the physical inverse. -/
def developingAmbientChartReadL (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω) (i : ι) :
    Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i) :=
  (developingAtlasChartReadL A i).comp (developingSubdomainLpEquiv μ D).toContinuousLinearEquiv.toContinuousLinearMap

theorem developingAmbientChartReadL_ae (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (f : Lp ℝ 2 (μ.restrict D)) (i : ι) :
    (developingAmbientChartReadL μ D A i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ Subtype.val ∘ A.read i :=
  (developingAtlasChartReadL_ae A (developingSubdomainLpEquiv μ D f) i).trans
    ((A.chartMeasure i).quasiMeasurePreserving.ae_eq_comp
      (ae_mono Measure.restrict_le_self (developingSubdomainLpEquiv_ae μ D f)))

/-- Pulling the physical ambient reads to the subtype recovers the
reads of the original atlas. -/
theorem developingSubdomainChartRead_ambient (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω) :
    developingSubdomainChartRead μ D (developingAmbientChartReadL μ D A) =
      developingAtlasChartReadL A := by
  funext i
  apply ContinuousLinearMap.ext
  intro f
  change developingAtlasChartReadL A i
    (developingSubdomainLpEquiv μ D ((developingSubdomainLpEquiv μ D).symm f)) =
      developingAtlasChartReadL A i f
  rw [LinearIsometryEquiv.apply_symm_apply]

variable [Fintype ι]

/-- Conjugate a physical ambient inverse to the carrier of the developing
atlas, leaving the chart components fixed at both graph orders. -/
def developingSubdomainGraphInverse (μ : Measure M) (D : Opens M)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i)) {k l : ℕ}
    (R : ChartSobolevGraph Ω l J →L[ℝ] ChartSobolevGraph Ω k J) :
    ChartSobolevGraph Ω l (developingSubdomainChartRead μ D J) →L[ℝ]
      ChartSobolevGraph Ω k (developingSubdomainChartRead μ D J) :=
  (developingSubdomainGraphEquiv μ D k J).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp (developingSubdomainGraphEquiv μ D l J).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem developingSubdomainGraphInverse_normalizedBound (μ : Measure M) (D : Opens M)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i)) {k l : ℕ}
    (R : ChartSobolevGraph Ω l J →L[ℝ] ChartSobolevGraph Ω k J) (h C : ℝ)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ C * normalizedSurfaceGraphNorm h f) :
    ∀ f, normalizedSurfaceGraphNorm h (developingSubdomainGraphInverse μ D J R f) ≤
      C * normalizedSurfaceGraphNorm h f := by
  intro f
  let Uₖ := developingSubdomainGraphEquiv μ D k J
  let Uₗ := developingSubdomainGraphEquiv μ D l J
  change normalizedSurfaceGraphNorm h (Uₖ (R (Uₗ.symm f))) ≤ C * normalizedSurfaceGraphNorm h f
  have heₖ := developingSubdomainGraphEquiv_normalizedNorm μ D h J (R (Uₗ.symm f))
  have heₗ := developingSubdomainGraphEquiv_normalizedNorm μ D h J (Uₗ.symm f)
  change normalizedSurfaceGraphNorm h (Uₗ (Uₗ.symm f)) = _ at heₗ
  rw [Uₗ.apply_symm_apply] at heₗ
  rw [heₖ, heₗ]
  exact hR (Uₗ.symm f)

theorem developingSubdomainGraphInverse_tested (μ : Measure M) (D : Opens M)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i)) {k l : ℕ}
    (R : ChartSobolevGraph Ω l J →L[ℝ] ChartSobolevGraph Ω k J)
    {T : Type*} (φ ψ : T → Lp ℝ 2 (μ.restrict D))
    (hR : ∀ f t, ⟪(R f).val.1, ψ t⟫_ℝ = ⟪f.val.1, φ t⟫_ℝ) :
    ∀ f t, ⟪(developingSubdomainGraphInverse μ D J R f).val.1, developingSubdomainLpEquiv μ D (ψ t)⟫_ℝ =
      ⟪f.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ := by
  intro f t
  let Uₖ := developingSubdomainGraphEquiv μ D k J
  let Uₗ := developingSubdomainGraphEquiv μ D l J
  change ⟪(Uₖ (R (Uₗ.symm f))).val.1, developingSubdomainLpEquiv μ D (ψ t)⟫_ℝ =
    ⟪f.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ
  have he : f.val.1 = developingSubdomainLpEquiv μ D (Uₗ.symm f).val.1 :=
    (congrArg (fun g : ChartSobolevGraph Ω l (developingSubdomainChartRead μ D J) => g.val.1)
      (Uₗ.apply_symm_apply f)).symm
  rw [developingSubdomainGraphEquiv_physical, he,
    developingSubdomainLpEquiv_inner, developingSubdomainLpEquiv_inner]
  exact hR (Uₗ.symm f) t

#print axioms developingAmbientChartReadL_ae
#print axioms developingSubdomainChartRead_ambient
#print axioms developingSubdomainGraphInverse_normalizedBound
#print axioms developingSubdomainGraphInverse_tested
end PLaplaceGenus.Wolff
