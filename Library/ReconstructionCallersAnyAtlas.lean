import ReconstructionCallersSmooth
import ReconstructionAnyAtlas

/-!
# Reconstruction callers without the transported-chart hypothesis

The callers of `ReconstructionCallers` and `ReconstructionCallersSmooth` with the hypothesis
`hsat` (charts transported by a self-diffeomorphism are atlas charts) removed. Steps 4 and 5
are taken from `reconstruction_background_and_metric_of_pullbackEq_anyAtlas`, which runs the
argument in the saturated atlas. The other premises are unchanged.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Tp" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "Xp" => BoundaryTraceSpace (p := p) c hc

variable [CompactSpace M] [ConnectedSpace M]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The common assembly: from equal nonlinear data at two noncritical backgrounds with the same
smooth trace, and smoothness of the two linearized densities, the reconstruction holds. -/
theorem reconstruction_of_backgrounds_anyAtlas
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g₁ g₂ : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₁ u₂ : Vp) (F₁ F₂ : M → ℝ) (hbase : Tp u₁ = Tp u₂)
    (hw₁ : ReconstructionWeakSolution hc horient hp hpTop g₁ ρ hρ u₁)
    (hw₂ : ReconstructionWeakSolution hc horient hp hpTop g₂ ρ hρ u₂)
    (hr₁ : ReconstructionNoncriticalRep hc horient hpTop u₁ F₁)
    (hr₂ : ReconstructionNoncriticalRep hc horient hpTop u₂ F₂)
    (hsmooth₁ : (SurfaceConductivityDensity.linearized hc horient
        (by simpa using ENNReal.toReal_strict_mono hpTop hp : 1 < p.toReal)
        (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (fun _ => 1) continuous_const
        (fun _ => zero_lt_one)
        (NoncriticalCovectors.ofC1Representative hc horient F₁ hr₁.1 hr₁.2.1)).IsSmooth c)
    (hsmooth₂ : (SurfaceConductivityDensity.linearized hc horient
        (by simpa using ENNReal.toReal_strict_mono hpTop hp : 1 < p.toReal)
        (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) continuous_const
        (fun _ => zero_lt_one)
        (NoncriticalCovectors.ofC1Representative hc horient F₂ hr₂.1 hr₂.2.1)).IsSmooth c)
    (hdata : (∀ f : Xp, fderiv ℝ (reconstructionEnergy hc horient hp hpTop g₁ ρ hρ) f =
        fderiv ℝ (reconstructionEnergy hc horient hp hpTop g₂ ρ hρ) f) ∨
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp, ∀ r₁ r₂ : ℝ,
        Tendsto (symmetricSecondQuotient (reconstructionEnergy hc horient hp hpTop g₁ ρ hρ)
          (Tp u₁) k) (𝓝[≠] 0) (𝓝 r₁) →
        Tendsto (symmetricSecondQuotient (reconstructionEnergy hc horient hp hpTop g₂ ρ hρ)
          (Tp u₂) k) (𝓝[≠] 0) (𝓝 r₂) → r₁ = r₂) :
    ReconstructionConclusion hc g₁ g₂ := by
  obtain ⟨hF₁, hnc₁, hval₁⟩ := hr₁
  obtain ⟨hF₂, hnc₂, hval₂⟩ := hr₂
  have hDN := reconstruction_sameWeakLinearDN_of_equalData hc horient hp hpTop hp₂ hinner root
    hroot (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (SurfaceMetricInCharts.ofIntrinsic c hc g₂)
    (fun _ => 1) (fun _ => 1) continuous_const continuous_const (fun _ => zero_lt_one)
    (fun _ => zero_lt_one) ρ hρ u₁ u₂ hbase hF₁ hF₂ hnc₁ hnc₂ hval₁ hval₂ hw₁ hw₂ hdata
  obtain ⟨Φ, hfix, hor, hpull⟩ := reconstruction_oneMap hc horient hinner root hroot hbd _ _
    hsmooth₁ hsmooth₂ hDN
  obtain ⟨-, -, hiso⟩ := reconstruction_background_and_metric_of_pullbackEq_anyAtlas hc horient
    hp hpTop hp₂ hinner root hroot g₁ g₂ ρ hρ u₁ u₂ hbase hF₁ hF₂ hnc₁ hnc₂ hval₁ hval₂ hw₁ hw₂ Φ
    hfix hpull
  exact ⟨Φ, hfix, hor, hiso, wr_metricPullback_of_preserves hc Φ g₁ g₂ hiso hor⟩

/-- **Theorem 1.1, inverse implication (conditional caller).** For smooth metrics and
`p ≠ 2`, equal nonlinear DN maps give one smooth orientation-preserving boundary-fixing `Φ`
with `Φ^* g₂ = g₁`, given the local noncritical witness and transfer and the smoothness of the
linearized densities. -/
theorem reconstruction_theorem_1_1_inverse_anyAtlas
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (witness : ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g₁)
    (transfer : ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (smooth : ReconstructionLinearizedSmoothPremise hc horient hp hpTop)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ := by
  have hsrc : (⋃ i, (c i).source) = univ := by
    refine eq_univ_of_univ_subset ?_
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hinner ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
    exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_partition c hsrc
  have hE : ∀ f : Xp, fderiv ℝ (reconstructionEnergy hc horient hp hpTop g₁ ρ hρ) f =
      fderiv ℝ (reconstructionEnergy hc horient hp hpTop g₂ ρ hρ) f :=
    fun f => congrFun (hDN ρ hρ) f
  obtain ⟨u₁, F₁, hs₁, hw₁, hr₁⟩ := witness ρ hρ
  obtain ⟨u₂, F₂, hT, hw₂, hr₂⟩ := transfer ρ hρ hE u₁ F₁ hs₁ hw₁ hr₁
  have hs₂ : Tp u₂ ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp := hT ▸ hs₁
  exact reconstruction_of_backgrounds_anyAtlas hc horient hp hpTop hp₂ hinner root hroot hbd g₁ g₂
    ρ hρ u₁ u₂ F₁ F₂ hT.symm hw₁ hw₂ hr₁ hr₂ (smooth g₁ hg₁ ρ hρ u₁ F₁ hs₁ hw₁ hr₁)
    (smooth g₂ hg₂ ρ hρ u₂ F₂ hs₂ hw₂ hr₂) (Or.inl hE)

/-- **Theorem 1.6 (conditional caller).** For smooth metrics and `p ≠ 2`, let the `g₁`
solution with smooth trace `f` be noncritical, and let the symmetric second responses at `f`
exist and agree in every smooth real direction. Then one smooth orientation-preserving
boundary-fixing `Φ` has `Φ^* g₂ = g₁`, given the local transfer and the smoothness of the
linearized densities. -/
theorem reconstruction_theorem_1_6_anyAtlas
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (transfer : ReconstructionResponseTransferPremise hc horient hp hpTop g₁ g₂)
    (smooth : ReconstructionLinearizedSmoothPremise hc horient hp hpTop)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₁ : Vp) (F₁ : M → ℝ) (hs₁ : Tp u₁ ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp)
    (hw₁ : ReconstructionWeakSolution hc horient hp hpTop g₁ ρ hρ u₁)
    (hr₁ : ReconstructionNoncriticalRep hc horient hpTop u₁ F₁)
    (hresp : ReconstructionSameResponses hc horient hp hpTop g₁ g₂ ρ hρ (Tp u₁)) :
    ReconstructionConclusion hc g₁ g₂ := by
  obtain ⟨u₂, F₂, hT, hw₂, hr₂⟩ := transfer ρ hρ u₁ F₁ hs₁ hw₁ hr₁ hresp
  have hs₂ : Tp u₂ ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp := hT ▸ hs₁
  refine reconstruction_of_backgrounds_anyAtlas hc horient hp hpTop hp₂ hinner root hroot hbd g₁ g₂
    ρ hρ u₁ u₂ F₁ F₂ hT.symm hw₁ hw₂ hr₁ hr₂ (smooth g₁ hg₁ ρ hρ u₁ F₁ hs₁ hw₁ hr₁)
    (smooth g₂ hg₂ ρ hρ u₂ F₂ hs₂ hw₂ hr₂) (Or.inr ?_)
  intro k hk r₁ r₂ h₁ h₂
  obtain ⟨r, hr₁', hr₂'⟩ := hresp k hk
  rw [hT] at h₂
  exact (tendsto_nhds_unique h₁ hr₁').trans (tendsto_nhds_unique hr₂' h₂)

/-- **Theorem 1.1, inverse implication**, with the step-2 smoothness reduced to the background
regularity premise. -/
theorem reconstruction_theorem_1_1_inverse_anyAtlas_of_regularity
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (witness : ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g₁)
    (transfer : ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (hreg : ReconstructionSmoothBackgroundPremise hc horient hp hpTop)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_1_inverse_anyAtlas hc horient hp hpTop hp₂ hinner root hroot hbd g₁ g₂
    hg₁ hg₂ witness transfer
    (reconstructionLinearizedSmoothPremise_of_smoothBackground hc horient hp hpTop hreg) hDN

/-- **Theorem 1.6**, with the step-2 smoothness reduced to the background regularity
premise. -/
theorem reconstruction_theorem_1_6_anyAtlas_of_regularity
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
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
  reconstruction_theorem_1_6_anyAtlas hc horient hp hpTop hp₂ hinner root hroot hbd g₁ g₂ hg₁ hg₂
    transfer (reconstructionLinearizedSmoothPremise_of_smoothBackground hc horient hp hpTop hreg)
    ρ hρ u₁ F₁ hs₁ hw₁ hr₁ hresp

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstruction_of_backgrounds_anyAtlas
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_anyAtlas
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_anyAtlas
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_anyAtlas_of_regularity
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_anyAtlas_of_regularity
