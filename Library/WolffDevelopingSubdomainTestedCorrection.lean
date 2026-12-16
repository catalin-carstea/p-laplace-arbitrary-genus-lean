import WolffDevelopingSubdomainInverseTransport
import WolffDevelopingCorrectionTested

noncomputable section

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  {Ω : ι → Opens E}

/-- Ambient and subtype graph reads induced by one given developing atlas. -/
abbrev developingSubdomainAtlasChartReadL (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω) :=
  developingSubdomainChartRead μ D (developingAmbientChartReadL μ D A)

set_option maxHeartbeats 1600000 in
/-- The correction on an open subdomain uses the same atlas throughout, with
the physical inverse and both test maps supplied on the ambient restricted
area space. The remaining inputs are the forcing and nonlinear estimates. -/
theorem exists_developingSubdomain_tested_correction
    {T : Type*} [Fintype ι]
    (μ : Measure M) (D : Opens M)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (p : ℝ) (a : D → E) (c P G : (Fin 2 × Fin 2) → D → ℝ) (q : D → ℝ)
    (R : ChartSobolevGraph Ω 2 (developingAmbientChartReadL μ D A) →L[ℝ]
      ChartSobolevGraph Ω 4 (developingAmbientChartReadL μ D A))
    (err : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A))
    (φ ψ : T → Lp ℝ 2 (μ.restrict D))
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hhδ : h ^ 2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ (C_R / h) * normalizedSurfaceGraphNorm h f)
    (hTest : ∀ f t, ⟪(R f).val.1, ψ t⟫_ℝ = ⟪f.val.1, φ t⟫_ℝ)
    (hErr : normalizedSurfaceGraphNorm h err ≤ C_E * h ^ 4)
    (hPair : ∀ r s : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A),
      normalizedSurfaceGraphNorm h r ≤ δ → normalizedSurfaceGraphNorm h s ≤ δ →
      ∃ v : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A),
        DevelopingRemainderRead A p h a c P G q r s v ∧
        normalizedSurfaceGraphNorm h v ≤ C_N *
          (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
          normalizedSurfaceGraphNorm h (r - s))
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1) :
    ∃ (r : ChartSobolevGraph Ω 4 (developingSubdomainAtlasChartReadL μ D A))
      (v : ChartSobolevGraph Ω 2 (developingSubdomainAtlasChartReadL μ D A)),
      normalizedSurfaceGraphNorm h r ≤ h ^ 2 ∧
      normalizedSurfaceGraphNorm h r ≤ C_R * (C_E + C_N) * h ^ 3 ∧
      DevelopingRemainderRead A p h a c P G q r 0 v ∧
      ∀ t, ⟪r.val.1, developingSubdomainLpEquiv μ D (ψ t)⟫_ℝ +
        ⟪err.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ +
        ⟪v.val.1, developingSubdomainLpEquiv μ D (φ t)⟫_ℝ = 0 := by
  have hRead : ∀ (f : Lp ℝ 2 (developingSubdomainMeasure μ D)) i,
      (developingSubdomainAtlasChartReadL μ D A i f : E → ℝ)
        =ᵐ[(volume : Measure E).restrict (Ω i)] (f : D → ℝ) ∘ A.read i := by
    intro f i
    change (developingSubdomainChartRead μ D (developingAmbientChartReadL μ D A) i f : E → ℝ)
      =ᵐ[(volume : Measure E).restrict (Ω i)] _
    rw [developingSubdomainChartRead_ambient]
    exact developingAtlasChartReadL_ae A f i
  refine @exists_developingAtlas_tested_correction D ι T _ _
    (developingSubdomainMeasure μ D) Ω A (developingSubdomainAtlasChartReadL μ D A)
    hRead p a c P G q
    (developingSubdomainGraphInverse μ D (developingAmbientChartReadL μ D A) R) err
    (fun t => developingSubdomainLpEquiv μ D (φ t))
    (fun t => developingSubdomainLpEquiv μ D (ψ t))
    h δ C_R C_E C_N hh h₁ hhδ hR₀ hN₀ ?_ ?_ hErr ?_ hself hcontr
  · intro f
    exact developingSubdomainGraphInverse_normalizedBound μ D
      (developingAmbientChartReadL μ D A) R h (C_R / h) (fun g => hR g) f
  · intro f t
    exact developingSubdomainGraphInverse_tested μ D (developingAmbientChartReadL μ D A)
      R φ ψ (fun g s => hTest g s) f t
  · intro r s hr hs
    exact hPair r s hr hs

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_developingSubdomain_tested_correction
