import ReconstructionGradientHolderStreamCallers
import ReconstructionDivHolderClosed
import ReconstructionStreamHolderBridge
import ReconstructionStreamFunction

/-!
# Reconstruction callers with the smoothness upgrade fully proved

The three linear inputs of the noncritical gradient-Hölder chain are proved:
`reconstructionFlatDivergenceHolderPremise_holds` (boundary De Giorgi–Nash, Dirichlet),
`reconstructionFlatStreamHolderPremise_holds` (conjugate conormal problem) and
`reconstructionStreamFunctionPremise` (Poincaré lemma). With G1, G2 and the noncritical bootstrap
already proved, Theorems 1.1, 1.6 and 11.5 carry no smoothness premise: their remaining inputs are
the local team's noncritical witness and transfer premises.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti Metric
open scoped Manifold ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

section Split

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

/-- `ReconstructionSmoothBackgroundPremise` with no smoothness premise. -/
theorem reconstructionSmoothBackgroundPremise_of_noncritical
    (hinner : (⋃ i, (c i).innerSource) = univ) :
    ReconstructionSmoothBackgroundPremise hc ho hp hpTop :=
  reconstructionSmoothBackgroundPremise_of_chartGradientHolder hc ho hp hpTop hinner
    (reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_flux reconstructionFlatDivergenceHolderPremise_holds
      (reconstructionFaceFluxHolderStep_of_stream reconstructionFlatStreamHolderPremise_holds reconstructionStreamFunctionPremise))

/-- The linearized smoothness premise, proved from the local team's inputs only. -/
theorem reconstructionLinearizedSmoothPremise_of_noncritical
    (hinner : (⋃ i, (c i).innerSource) = univ) :
    ReconstructionLinearizedSmoothPremise hc ho hp hpTop :=
  reconstructionLinearizedSmoothPremise_of_chartGradientHolder hc ho hp hpTop hinner
    (reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_flux reconstructionFlatDivergenceHolderPremise_holds
      (reconstructionFaceFluxHolderStep_of_stream reconstructionFlatStreamHolderPremise_holds reconstructionStreamFunctionPremise))

end Split

section Callers

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

/-- **Theorem 1.1, inverse implication**, with no smoothness premise. -/
theorem reconstruction_theorem_1_1_inverse_of_noncritical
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
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_1_inverse_of_chartGradientHolder hc horient hp hpTop hp₂ hinner root
    hroot hbd hsat g₁ g₂ hg₁ hg₂ witness transfer
    (reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_flux reconstructionFlatDivergenceHolderPremise_holds
      (reconstructionFaceFluxHolderStep_of_stream reconstructionFlatStreamHolderPremise_holds reconstructionStreamFunctionPremise)) hDN

/-- **Theorem 1.6**, with no smoothness premise. -/
theorem reconstruction_theorem_1_6_of_noncritical
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (transfer : ReconstructionResponseTransferPremise hc horient hp hpTop g₁ g₂)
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
  reconstruction_theorem_1_6_of_chartGradientHolder hc horient hp hpTop hp₂ hinner root hroot
    hbd hsat g₁ g₂ hg₁ hg₂ transfer
    (reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_flux reconstructionFlatDivergenceHolderPremise_holds
      (reconstructionFaceFluxHolderStep_of_stream reconstructionFlatStreamHolderPremise_holds reconstructionStreamFunctionPremise))
    ρ hρ u₁ F₁ hs₁ hw₁ hr₁ hresp

end Callers

/-- **Theorem 11.5 (conditional caller)** with no smoothness premise at either exponent. -/
theorem reconstruction_theorem_11_5_of_noncritical {M ι : Type*} [TopologicalSpace M]
    [T2Space M] [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (witnessP : ∀ g : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g)
    (transferP : ∀ g₁ g₂ : IntrinsicMetric M,
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth →
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth →
      ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (witnessQ : ∀ g : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
      ReconstructionNoncriticalWitnessPremise hc horient hq hqTop g)
    (transferQ : ∀ g₁ g₂ : IntrinsicMetric M,
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth →
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth →
      ReconstructionNoncriticalTransferPremise hc horient hq hqTop g₁ g₂)
    (G₁ G₂ : IntrinsicMetric M) (hG₁ : (SurfaceMetricInCharts.ofIntrinsic c hc G₁).IsSmooth)
    (hG₂ : (SurfaceMetricInCharts.ofIntrinsic c hc G₂).IsSmooth)
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    (∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
      (hρ : ρ.IsSubordinate (fun i => (c i).source)),
      ∀ f ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc G₁)
          (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) f k =
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc G₂)
          (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ) f k) ↔
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x, α₂ (Φ x) = α₁ x) ∧
      MetricPullbackInCharts c Φ
        ((SurfaceMetricInCharts.ofIntrinsic c hc G₁).effectiveMetric r σ₁ hσ₁.continuous hσ₁pos)
        ((SurfaceMetricInCharts.ofIntrinsic c hc G₂).effectiveMetric r σ₂ hσ₂.continuous
          hσ₂pos) :=
  reconstruction_theorem_11_5_of_chartGradientHolder hc horient hcover root hroot hbd hsat
    hp hpTop hq hqTop hlt hr hpType hqType witnessP transferP
    (reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_flux reconstructionFlatDivergenceHolderPremise_holds
      (reconstructionFaceFluxHolderStep_of_stream reconstructionFlatStreamHolderPremise_holds reconstructionStreamFunctionPremise))
    witnessQ transferQ
    (reconstructionNoncriticalChartGradientHolderPremise_of_flatHolder_flux reconstructionFlatDivergenceHolderPremise_holds
      (reconstructionFaceFluxHolderStep_of_stream reconstructionFlatStreamHolderPremise_holds reconstructionStreamFunctionPremise))
    G₁ G₂ hG₁ hG₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionSmoothBackgroundPremise_of_noncritical
#print axioms PLaplaceGenus.reconstructionLinearizedSmoothPremise_of_noncritical
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_of_noncritical
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_of_noncritical
#print axioms PLaplaceGenus.reconstruction_theorem_11_5_of_noncritical
