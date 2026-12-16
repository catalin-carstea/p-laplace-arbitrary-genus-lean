import WolffDevelopingGraphCorrectedC1
import WolffExponentialDevelopingRead

noncomputable section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology Gradient

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Reconstruct one physical C¹ solution from the compatible H⁴
correction and the common approximate solution. Its local readings are
the exact corrected chart functions. -/
theorem exists_developingCorrected_contMDiffOn_one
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
    (J : ∀ i, PhysicalClosedH4Jet (developingBranchDomain ((e i).subtypeRestr hD)) h (r.val.2 i))
    (u₀ : M → ℝ) (hu₀ : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u₀ D)
    (bg : ι → E → ℝ)
    (hbg : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → u₀ (A.read i x) = bg i x) :
    ∃ u : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 u D ∧
      ∀ i x, x ∈ ((e i).subtypeRestr hD).target →
        u (A.read i x) = correctedChartFunction (J i) (bg i) x := by
  refine exists_developingCorrected_contMDiffOn_one_of_correction hD κ hκ e (fun i => he i)
    A (fun i x hx => hRead i x hx) (h := h) (fun i => closedJetExtend (J i).value)
    ?_ u₀ hu₀ bg (fun i x hx => hbg i x hx)
  exact @exists_developingCorrection_contMDiffOn_one M ι _ _ _ _
    μ D hD κ hκ e (fun i => he i) A (fun i => hPatch i) (fun i x hx => hRead i x hx)
    (fun i k => hOverlap i k) h hh r (fun i => J i)

#print axioms exists_developingCorrected_contMDiffOn_one
end PLaplaceGenus.Wolff
