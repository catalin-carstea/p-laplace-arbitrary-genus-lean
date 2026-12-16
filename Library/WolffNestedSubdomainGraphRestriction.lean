import WolffDevelopingGraphRestriction
import WolffNestedSubdomainLp

noncomputable section

set_option maxHeartbeats 1600000

open Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Read the restriction of actual nested-domain L² representatives on
each of the correspondingly nested developing windows. -/
theorem exists_nestedSubdomain_graph_restrict
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
    (μ : Measure M) {D G : Opens M} (hDG : D ≤ G)
    {Ω U : ι → Opens E} (hΩ : ∀ i, Ω i ≤ U i)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (B : DevelopingScalarAtlas (developingSubdomainMeasure μ G) U)
    {J : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω i)}
    {L : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ G) →L[ℝ] ChartValue (U i)}
    (hJ : ∀ f i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (f : D → ℝ) ∘ A.read i)
    (hL : ∀ f i, (L i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] (f : G → ℝ) ∘ B.read i)
    (k : ℕ)
    (hread : ∀ i, EqOn (B.read i) ((fun x : D => (⟨x.val, hDG x.property⟩ : G)) ∘ A.read i) (Ω i)) :
    ∃ R : ChartSobolevGraph U k L →L[ℝ] ChartSobolevGraph Ω k J,
      ∀ u, (R u).val.1 = developingNestedSubdomainLpRestrictionL μ hDG u.val.1 ∧
        (∀ i, (R u).val.2 i = Wkp.restrictL (hΩ i) k (u.val.2 i)) ∧
        ∀ h : ℝ, 0 < h → normalizedSurfaceGraphNorm h (R u) ≤ normalizedSurfaceGraphNorm h u :=
  exists_developingAtlas_graph_restrict A B.read hJ hL hΩ _ hread
    (developingNestedSubdomainLpRestrictionL μ hDG)
    (developingNestedSubdomainLpRestrictionL_norm_le μ hDG)
    (developingNestedSubdomainLpRestrictionL_ae μ hDG) k

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_nestedSubdomain_graph_restrict
