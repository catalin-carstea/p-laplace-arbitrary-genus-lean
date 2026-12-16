import ReconstructionCallers
import ReconstructionSmoothBackground

/-!
# Reconstruction callers with the step-2 smoothness discharged

`ReconstructionSmoothDensity` (step 2, separate worker) proves that the actual linearized
densities are `IsSmooth` once the background representative is smooth, and
`ReconstructionSmoothBackground` isolates the remaining regularity input as
`ReconstructionSmoothBackgroundPremise` (smooth part of `prop:reg`). This module shows that
this premise implies `ReconstructionLinearizedSmoothPremise`, and restates the two callers with
it.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

omit [CompactSpace M] [ConnectedSpace M] in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The background regularity premise gives the smoothness premise of the callers. -/
theorem reconstructionLinearizedSmoothPremise_of_smoothBackground
    (hreg : ReconstructionSmoothBackgroundPremise hc horient hp hpTop) :
    ReconstructionLinearizedSmoothPremise hc horient hp hpTop := by
  intro g hg ρ hρ u F hs hw hr
  exact reconstructionSmooth_background_linearized_isSmooth hc horient hp hpTop hreg
    (SurfaceMetricInCharts.ofIntrinsic c hc g) hg (fun _ => 1) contMDiff_const continuous_const
    (fun _ => zero_lt_one) ρ hρ u hs hr.1 hr.2.1 hr.2.2 hw _

/-- **Theorem 1.1, inverse implication**, with the step-2 smoothness reduced to the background
regularity premise. -/
theorem reconstruction_theorem_1_1_inverse_of_regularity
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (witness : ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g₁)
    (transfer : ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (hreg : ReconstructionSmoothBackgroundPremise hc horient hp hpTop)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_1_inverse hc horient hp hpTop hp₂ hinner root hroot hbd hsat g₁ g₂
    hg₁ hg₂ witness transfer
    (reconstructionLinearizedSmoothPremise_of_smoothBackground hc horient hp hpTop hreg) hDN

/-- **Theorem 1.6**, with the step-2 smoothness reduced to the background regularity
premise. -/
theorem reconstruction_theorem_1_6_of_regularity
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (transfer : ReconstructionResponseTransferPremise hc horient hp hpTop g₁ g₂)
    (hreg : ReconstructionSmoothBackgroundPremise hc horient hp hpTop)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₁ : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient) hpTop)
    (F₁ : M → ℝ)
    (hs₁ : surfaceBoundaryTraceL c hc horient hp hpTop u₁ ∈
      smoothSurfaceTraceSubmodule c hc horient hpTop hp)
    (hw₁ : ReconstructionWeakSolution hc horient hp hpTop g₁ ρ hρ u₁)
    (hr₁ : ReconstructionNoncriticalRep hc horient hpTop u₁ F₁)
    (hresp : ReconstructionSameResponses hc horient hp hpTop g₁ g₂ ρ hρ
      (surfaceBoundaryTraceL c hc horient hp hpTop u₁)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_6 hc horient hp hpTop hp₂ hinner root hroot hbd hsat g₁ g₂ hg₁ hg₂
    transfer (reconstructionLinearizedSmoothPremise_of_smoothBackground hc horient hp hpTop hreg)
    ρ hρ u₁ F₁ hs₁ hw₁ hr₁ hresp

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionLinearizedSmoothPremise_of_smoothBackground
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_of_regularity
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_of_regularity
