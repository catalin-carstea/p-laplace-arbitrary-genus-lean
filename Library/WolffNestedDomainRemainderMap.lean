import WolffDistinctDomainRemainderMap
import WolffNestedSubdomainGraphRestriction

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency true

open Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => (Fin 2 × Fin 2)

set_option linter.defProp false in
/-- Exact physical and chart restriction for a nested-subdomain remainder.
The pair bound is measured in the larger correction graph. Infer the result from the
constructed restrictions to share their dependent chart types. -/
def nestedSubdomain_remainderMap_certificate
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
    (μ : Measure M) {D G : Opens M} (hDG : D ≤ G)
    {Ω U : ι → Opens E} (hΩ : ∀ i, Ω i ≤ U i)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (B : DevelopingScalarAtlas (developingSubdomainMeasure μ G) U)
    {J : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω i)}
    {L : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ G) →L[ℝ] ChartValue (U i)}
    (hJ : ∀ f i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (f : D → ℝ) ∘ A.read i)
    (hL : ∀ f i, (L i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] (f : G → ℝ) ∘ B.read i)
    (p : ℝ) {h δ C : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    (a : G → E) (c P W : Mat → G → ℝ) (q : G → ℝ)
    (hPair : ∀ r s : ChartSobolevGraph U 4 L,
      normalizedSurfaceGraphNorm (J := L) h r ≤ δ → normalizedSurfaceGraphNorm (J := L) h s ≤ δ →
      ∃ v : ChartSobolevGraph U 2 L, DevelopingRemainderRead (J := L) B p h a c P W q r s v ∧
        normalizedSurfaceGraphNorm (J := L) h v ≤ C *
          (normalizedSurfaceGraphNorm (J := L) h r + normalizedSurfaceGraphNorm (J := L) h s) *
          normalizedSurfaceGraphNorm (J := L) h (r - s))
    (hread : ∀ i, EqOn (B.read i) ((fun x : D => (⟨x.val, hDG x.property⟩ : G)) ∘ A.read i) (Ω i)) :=
  let h₂ := exists_nestedSubdomain_graph_restrict μ hDG hΩ A B hJ hL 2 hread
  let h₄ := exists_nestedSubdomain_graph_restrict μ hDG hΩ A B hJ hL 4 hread
  And.intro h₄.choose_spec
    (exists_distinctDomain_remainderMap A B hL hΩ _ hread h₂.choose h₄.choose
      (fun u => (h₂.choose_spec u).2.1) (fun u => (h₄.choose_spec u).2.1) p h δ C hδ a c P W q
      (fun u => (h₂.choose_spec u).2.2 h hh) hPair)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.nestedSubdomain_remainderMap_certificate
