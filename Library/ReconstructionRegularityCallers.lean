import ReconstructionRegularityQuasilinear
import ReconstructionCallersSmooth

/-!
# Reconstruction callers with the background regularity premise split

`ReconstructionRegularityReduction` proves `ReconstructionSmoothBackgroundPremise` from the
gradient Hölder premise (`C^{1,β}`, general regularity supplied by the local team) and the planar
noncritical bootstrap premise (ours). This module restates the step-2 smoothness premise and the
two inverse callers of Theorems 1.1 and 1.6 with those two smaller premises in place of
`ReconstructionSmoothBackgroundPremise`.

* `reconstructionLinearizedSmoothPremise_of_split` : `ReconstructionLinearizedSmoothPremise`,
  the input of `reconstruction_theorem_1_1_inverse`, `reconstruction_theorem_1_6`,
  `reconstructionRealize_pDNEffectiveMetricRecoveryPremise` and
  `reconstructionRealize_theorem_11_5` (`smoothP`, `smoothQ`).
* `reconstruction_theorem_1_1_inverse_of_split`, `reconstruction_theorem_1_6_of_split`.
* `reconstructionSmoothBackgroundPremise_of_gradientHolder_quasilinear` and the callers
  `reconstruction_theorem_1_1_inverse_of_gradientHolder_quasilinear`,
  `reconstruction_theorem_1_6_of_gradientHolder_quasilinear`: the same with the `p`-specific
  bootstrap premise replaced by the abstract quasilinear premise
  `ReconstructionQuasilinearChartRegularityPremise`, whose structure conditions for the weighted
  `p`-flux are proved in `ReconstructionRegularityQuasilinear`.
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
/-- The step-2 smoothness premise of the callers from the two split regularity premises. -/
theorem reconstructionLinearizedSmoothPremise_of_split
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (hboot : ReconstructionNoncriticalChartBootstrapPremise p.toReal) :
    ReconstructionLinearizedSmoothPremise hc horient hp hpTop :=
  reconstructionLinearizedSmoothPremise_of_smoothBackground hc horient hp hpTop
    (reconstructionSmoothBackgroundPremise_of_split hc horient hp hpTop hinner hholder hboot)

/-- **Theorem 1.1, inverse implication**, with the background regularity premise replaced by
the gradient Hölder premise (local team) and the noncritical chart bootstrap premise (ours). -/
theorem reconstruction_theorem_1_1_inverse_of_split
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
    (hholder : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (hboot : ReconstructionNoncriticalChartBootstrapPremise p.toReal)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_1_inverse_of_regularity hc horient hp hpTop hp₂ hinner root hroot hbd
    hsat g₁ g₂ hg₁ hg₂ witness transfer
    (reconstructionSmoothBackgroundPremise_of_split hc horient hp hpTop hinner hholder hboot) hDN

/-- **Theorem 1.6**, with the background regularity premise replaced by the gradient Hölder
premise (local team) and the noncritical chart bootstrap premise (ours). -/
theorem reconstruction_theorem_1_6_of_split
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (transfer : ReconstructionResponseTransferPremise hc horient hp hpTop g₁ g₂)
    (hholder : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (hboot : ReconstructionNoncriticalChartBootstrapPremise p.toReal)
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
  reconstruction_theorem_1_6_of_regularity hc horient hp hpTop hp₂ hinner root hroot hbd hsat
    g₁ g₂ hg₁ hg₂ transfer
    (reconstructionSmoothBackgroundPremise_of_split hc horient hp hpTop hinner hholder hboot)
    ρ hρ u₁ F₁ hs₁ hw₁ hr₁ hresp

omit [CompactSpace M] [ConnectedSpace M] in
/-- `ReconstructionSmoothBackgroundPremise` from the gradient Hölder premise (local team) and the
abstract quasilinear chart regularity premise. -/
theorem reconstructionSmoothBackgroundPremise_of_gradientHolder_quasilinear
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (hquasi : ReconstructionQuasilinearChartRegularityPremise) :
    ReconstructionSmoothBackgroundPremise hc horient hp hpTop :=
  reconstructionSmoothBackgroundPremise_of_split hc horient hp hpTop hinner hholder
    (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear hquasi)

/-- **Theorem 1.1, inverse implication**, with the regularity input reduced to the gradient
Hölder premise (local team) and the abstract quasilinear chart regularity premise. -/
theorem reconstruction_theorem_1_1_inverse_of_gradientHolder_quasilinear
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
    (hholder : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (hquasi : ReconstructionQuasilinearChartRegularityPremise)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_1_inverse_of_split hc horient hp hpTop hp₂ hinner root hroot hbd hsat
    g₁ g₂ hg₁ hg₂ witness transfer hholder
    (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear hquasi) hDN

/-- **Theorem 1.6**, with the regularity input reduced to the gradient Hölder premise (local
team) and the abstract quasilinear chart regularity premise. -/
theorem reconstruction_theorem_1_6_of_gradientHolder_quasilinear
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (transfer : ReconstructionResponseTransferPremise hc horient hp hpTop g₁ g₂)
    (hholder : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (hquasi : ReconstructionQuasilinearChartRegularityPremise)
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
  reconstruction_theorem_1_6_of_split hc horient hp hpTop hp₂ hinner root hroot hbd hsat
    g₁ g₂ hg₁ hg₂ transfer hholder
    (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear hquasi) ρ hρ u₁ F₁ hs₁ hw₁ hr₁
    hresp

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionLinearizedSmoothPremise_of_split
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_of_split
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_of_split
#print axioms PLaplaceGenus.reconstructionSmoothBackgroundPremise_of_gradientHolder_quasilinear
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_of_gradientHolder_quasilinear
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_of_gradientHolder_quasilinear
