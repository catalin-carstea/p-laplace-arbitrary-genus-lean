import ReconstructionBootstrapTangential
import ReconstructionRegularityCallers
import ReconstructionRealize

/-!
# Reconstruction, task 2: callers with the quasilinear premise discharged

`reconstructionQuasilinearChartRegularityPremise_of_schauder` proves
`ReconstructionQuasilinearChartRegularityPremise` from the two general flat-boundary Schauder
premises (Gilbarg–Trudinger):

* `ReconstructionFlatDivergenceSchauderPremise` (Theorems 8.32/8.33, divergence form,
  `C^{1,β}` estimate up to a flat boundary portion), used for the tangential difference quotients
  (`reconstructionTangentialStep_of_schauder`);
* `ReconstructionFlatNondivergenceSchauderPremise` (Lemma 6.18 and Theorem 6.19, higher
  regularity up to a flat boundary portion), used for the bootstrap
  (`reconstructionHolderBootstrapStep_of_schauder`).

The normal step (`reconstructionNormalStep`) needs no premise. The callers of Theorems 1.1, 1.6
and 11.5 below replace `hquasi` (and, for 11.5, the linearized smoothness premises) accordingly.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus

/-- **The quasilinear chart regularity premise** from the general flat-boundary Schauder
premises. -/
theorem reconstructionQuasilinearChartRegularityPremise_of_schauder
    (hG1 : ReconstructionFlatDivergenceSchauderPremise)
    (hG2 : ReconstructionFlatNondivergenceSchauderPremise) :
    ReconstructionQuasilinearChartRegularityPremise :=
  reconstructionQuasilinearChartRegularityPremise_of_steps
    (reconstructionTangentialStep_of_schauder hG1) reconstructionNormalStep
    (reconstructionHolderBootstrapStep_of_schauder hG2)

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

section Callers

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

omit [CompactSpace M] [ConnectedSpace M] in
/-- `ReconstructionSmoothBackgroundPremise` from the gradient Hölder premise (local team) and the
general flat-boundary Schauder premises. -/
theorem reconstructionSmoothBackgroundPremise_of_gradientHolder_schauder
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (hG1 : ReconstructionFlatDivergenceSchauderPremise)
    (hG2 : ReconstructionFlatNondivergenceSchauderPremise) :
    ReconstructionSmoothBackgroundPremise hc horient hp hpTop :=
  reconstructionSmoothBackgroundPremise_of_gradientHolder_quasilinear hc horient hp hpTop hinner
    hholder (reconstructionQuasilinearChartRegularityPremise_of_schauder hG1 hG2)

omit [CompactSpace M] [ConnectedSpace M] in
/-- The linearized smoothness premise (`smoothP`, `smoothQ` of Theorem 11.5) from the gradient
Hölder premise and the general flat-boundary Schauder premises. -/
theorem reconstructionLinearizedSmoothPremise_of_gradientHolder_schauder
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (hG1 : ReconstructionFlatDivergenceSchauderPremise)
    (hG2 : ReconstructionFlatNondivergenceSchauderPremise) :
    ReconstructionLinearizedSmoothPremise hc horient hp hpTop :=
  reconstructionLinearizedSmoothPremise_of_split hc horient hp hpTop hinner hholder
    (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear
      (reconstructionQuasilinearChartRegularityPremise_of_schauder hG1 hG2))

/-- **Theorem 1.1, inverse implication**, with the regularity input reduced to the gradient
Hölder premise (local team) and the general flat-boundary Schauder premises `ReconstructionFlatDivergenceSchauderPremise` and
`ReconstructionFlatNondivergenceSchauderPremise`. -/
theorem reconstruction_theorem_1_1_inverse_of_gradientHolder_schauder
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
    (hG1 : ReconstructionFlatDivergenceSchauderPremise)
    (hG2 : ReconstructionFlatNondivergenceSchauderPremise)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_1_inverse_of_split hc horient hp hpTop hp₂ hinner root hroot hbd hsat
    g₁ g₂ hg₁ hg₂ witness transfer hholder
    (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear
      (reconstructionQuasilinearChartRegularityPremise_of_schauder hG1 hG2)) hDN

/-- **Theorem 1.6**, with the regularity input reduced to the gradient Hölder premise (local
team) and the general flat-boundary Schauder premises `ReconstructionFlatDivergenceSchauderPremise` and
`ReconstructionFlatNondivergenceSchauderPremise`. -/
theorem reconstruction_theorem_1_6_of_gradientHolder_schauder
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
    (hG1 : ReconstructionFlatDivergenceSchauderPremise)
    (hG2 : ReconstructionFlatNondivergenceSchauderPremise)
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
    (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear
      (reconstructionQuasilinearChartRegularityPremise_of_schauder hG1 hG2)) ρ hρ u₁ F₁ hs₁ hw₁ hr₁
    hresp

end Callers

/-- **Theorem 11.5 (conditional caller)** with the linearized smoothness premises at both exponents
replaced by the gradient Hölder premises and the general flat-boundary Schauder premises. -/
theorem reconstruction_theorem_11_5_of_gradientHolder_schauder {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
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
    (holderP : ReconstructionGradientHolderPremise hc horient hp hpTop)
    (witnessQ : ∀ g : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
      ReconstructionNoncriticalWitnessPremise hc horient hq hqTop g)
    (transferQ : ∀ g₁ g₂ : IntrinsicMetric M,
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth →
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth →
      ReconstructionNoncriticalTransferPremise hc horient hq hqTop g₁ g₂)
    (holderQ : ReconstructionGradientHolderPremise hc horient hq hqTop)
    (hG1 : ReconstructionFlatDivergenceSchauderPremise)
    (hG2 : ReconstructionFlatNondivergenceSchauderPremise)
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
  reconstructionRealize_theorem_11_5 hc horient hcover root hroot hbd hsat hp hpTop hq hqTop hlt
    hr hpType hqType witnessP transferP
    (reconstructionLinearizedSmoothPremise_of_split hc horient hp hpTop hcover holderP
      (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear
        (reconstructionQuasilinearChartRegularityPremise_of_schauder hG1 hG2)))
    witnessQ transferQ
    (reconstructionLinearizedSmoothPremise_of_split hc horient hq hqTop hcover holderQ
      (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear
        (reconstructionQuasilinearChartRegularityPremise_of_schauder hG1 hG2)))
    G₁ G₂ hG₁ hG₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionQuasilinearChartRegularityPremise_of_schauder
#print axioms PLaplaceGenus.reconstructionSmoothBackgroundPremise_of_gradientHolder_schauder
#print axioms PLaplaceGenus.reconstructionLinearizedSmoothPremise_of_gradientHolder_schauder
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_of_gradientHolder_schauder
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_of_gradientHolder_schauder
#print axioms PLaplaceGenus.reconstruction_theorem_11_5_of_gradientHolder_schauder
