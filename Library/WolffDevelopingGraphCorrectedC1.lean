import WolffDevelopingCorrectedC1

noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology Gradient

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Local C¹ representatives with the compatible chart values of the
single H⁴ correction define a C¹ function on the whole solving domain. -/
theorem exists_developingCorrection_contMDiffOn_one
    (μ : Measure M) {D : Opens M} (hD : Nonempty D)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) 1 κ)
    (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D)
      (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    (hOverlap : ∀ i j, (A.overlap i j : Set E) = κ '' (Subtype.val '' (A.patch i ∩ A.patch j)))
    {h : ℝ} (hh : 0 < h)
    (r : ChartSobolevGraph (fun i => developingBranchDomain ((e i).subtypeRestr hD)) 4
      (developingSubdomainAtlasChartReadL μ D A))
    (J : ∀ i, PhysicalClosedH4Jet (developingBranchDomain ((e i).subtypeRestr hD)) h (r.val.2 i)) :
    ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f D ∧
      ∀ i x, x ∈ ((e i).subtypeRestr hD).target →
        f (A.read i x) = closedJetExtend (J i).value x := by
  have hJ (i : ι) := (J i).contDiffOn_one_value hh
  have hReads : ∀ i, closedJetExtend (J i).value =ᵐ[(volume : Measure E).restrict
      ((e i).subtypeRestr hD).target] (r.val.1 : D → ℝ) ∘ A.read i := by
    intro i
    have hReadGraph : ∀ (v : Lp ℝ 2 (developingSubdomainMeasure μ D)) j,
        (developingSubdomainAtlasChartReadL μ D A j v : E → ℝ) =ᵐ[(volume : Measure E).restrict
          ((e j).subtypeRestr hD).target] (v : D → ℝ) ∘ A.read j := by
      intro v j
      change (developingSubdomainChartRead μ D (developingAmbientChartReadL μ D A) j v : E → ℝ)
        =ᵐ[(volume : Measure E).restrict ((e j).subtypeRestr hD).target] _
      rw [developingSubdomainChartRead_ambient]
      exact developingAtlasChartReadL_ae A v j
    exact (J i).value_ae.symm.trans (developingGraph_value_ae A hReadGraph r i)
  exact exists_developingAtlas_contMDiffOn_one μ hD κ hκ e he A hPatch hRead hOverlap
    (fun i => closedJetExtend (J i).value) r.val.1 (fun i => hJ i) (fun i => hReads i)

#print axioms exists_developingCorrection_contMDiffOn_one
end PLaplaceGenus.Wolff
