import ReconstructionLinearData
import ReconstructionBackgroundMetric
import WeightRecoveryIntrinsic

/-!
# Reconstruction, step 6: conditional callers for the inverse implications of 1.1 and 1.6

The two callers assemble steps 1, 3, 4 and 5 for unit weights and intrinsic metrics on one
oriented atlas. They isolate the outstanding local inputs as named `Prop`-valued premises.

* `ReconstructionNoncriticalWitnessPremise g` (local team, Theorem 1.2): a weak solution for
  `g` with smooth trace and a `C¹` noncritical representative.
* `ReconstructionNoncriticalTransferPremise g₁ g₂` (local team, Proposition 4.x, used for 1.1):
  under equal nonlinear DN maps, the `g₂` solution with the same trace exists and has a `C¹`
  noncritical representative.
* `ReconstructionResponseTransferPremise g₁ g₂` (local team, used for 1.6): the same transfer
  from existence and equality of the symmetric second responses at the one voltage.
* `ReconstructionLinearizedSmoothPremise` (step 2, being proved separately): the actual
  linearized density at a noncritical solution with smooth data is smooth up to the boundary
  (`SurfaceConductivityDensity.IsSmooth`).
* `hsat`: the charts transported by any smooth self-diffeomorphism are atlas charts (as in
  `theorem_11_5_mixedRecovery_quad`); this holds for a saturated atlas
  (`reconstruction_pulledCharts_mem_atlas`).

The linearized boundary-map producers are not premises: they are the checked
`exists_commonLinearizedDN_of_equalData` (through `ReconstructionLinearData`). Nonlinear inverse
uniqueness is not assumed.

`reconstruction_weight_eq_of_effectiveConclusion` shows the feed into the known-metric weight
recovery of Theorem 1.3 (`eq_id_and_weight_eq_of_preserves_effectiveMetric`, the geometric
step of `weight_eq_of_sameSurfacePDN_of_premise`).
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

set_option synthInstance.maxHeartbeats 240000 in
/-- The unit-weight weak p-Laplace equation for the intrinsic metric `g`. -/
def ReconstructionWeakSolution (g : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : Vp) : Prop :=
  ∀ w : Vp, Tp w = 0 →
    (a).metricFluxIntegral
      (surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g)
        (fun _ => 1) ρ hρ).metric
      (surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g)
        (fun _ => 1) ρ hρ).weighted u.1 w.1 = 0

/-- `F` is a `C¹` noncritical representative of the section `u`. -/
def ReconstructionNoncriticalRep (u : Vp) (F : M → ℝ) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F x ≠ 0) ∧
    ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F ∘ (c i).coordinates.symm

/-- The reduced unit-weight energy of the intrinsic metric `g`. -/
abbrev reconstructionEnergy (g : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    Xp → ℝ :=
  surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g)
    (fun _ => 1) ρ hρ

/-- **Local input (Theorem 1.2).** A noncritical solution for `g` with smooth trace. -/
def ReconstructionNoncriticalWitnessPremise (g : IntrinsicMetric M) : Prop :=
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)),
    ∃ (u : Vp) (F : M → ℝ), Tp u ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp ∧
      ReconstructionWeakSolution hc horient hp hpTop g ρ hρ u ∧
      ReconstructionNoncriticalRep hc horient hpTop u F

/-- **Local input (transfer of noncriticality, Theorem 1.1).** Under equal nonlinear DN maps,
the second metric has a solution with the same trace, with a `C¹` noncritical representative. -/
def ReconstructionNoncriticalTransferPremise (g₁ g₂ : IntrinsicMetric M) : Prop :=
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)),
    (∀ f : Xp, fderiv ℝ (reconstructionEnergy hc horient hp hpTop g₁ ρ hρ) f =
      fderiv ℝ (reconstructionEnergy hc horient hp hpTop g₂ ρ hρ) f) →
    ∀ (u₁ : Vp) (F₁ : M → ℝ), Tp u₁ ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp →
      ReconstructionWeakSolution hc horient hp hpTop g₁ ρ hρ u₁ →
      ReconstructionNoncriticalRep hc horient hpTop u₁ F₁ →
      ∃ (u₂ : Vp) (F₂ : M → ℝ), Tp u₂ = Tp u₁ ∧
        ReconstructionWeakSolution hc horient hp hpTop g₂ ρ hρ u₂ ∧
        ReconstructionNoncriticalRep hc horient hpTop u₂ F₂

/-- Existence and equality of the symmetric second responses at the voltage `f` in every
smooth real direction (Theorem 1.6 data). -/
def ReconstructionSameResponses (g₁ g₂ : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : Xp) : Prop :=
  ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp, ∃ r : ℝ,
    Tendsto (symmetricSecondQuotient (reconstructionEnergy hc horient hp hpTop g₁ ρ hρ) f k)
      (𝓝[≠] 0) (𝓝 r) ∧
    Tendsto (symmetricSecondQuotient (reconstructionEnergy hc horient hp hpTop g₂ ρ hρ) f k)
      (𝓝[≠] 0) (𝓝 r)

/-- **Local input (transfer of noncriticality, Theorem 1.6).** From the response data at the
trace of a noncritical `g₁` solution, the `g₂` solution with that trace exists and has a `C¹`
noncritical representative. -/
def ReconstructionResponseTransferPremise (g₁ g₂ : IntrinsicMetric M) : Prop :=
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₁ : Vp) (F₁ : M → ℝ), Tp u₁ ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp →
    ReconstructionWeakSolution hc horient hp hpTop g₁ ρ hρ u₁ →
    ReconstructionNoncriticalRep hc horient hpTop u₁ F₁ →
    ReconstructionSameResponses hc horient hp hpTop g₁ g₂ ρ hρ (Tp u₁) →
    ∃ (u₂ : Vp) (F₂ : M → ℝ), Tp u₂ = Tp u₁ ∧
      ReconstructionWeakSolution hc horient hp hpTop g₂ ρ hρ u₂ ∧
      ReconstructionNoncriticalRep hc horient hpTop u₂ F₂

/-- **Step 2 (being proved separately).** At a noncritical solution with smooth trace for a
smooth metric, the actual linearized density is smooth up to the boundary. -/
def ReconstructionLinearizedSmoothPremise : Prop :=
  ∀ (g : IntrinsicMetric M), (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : Vp) (F : M → ℝ), Tp u ∈ smoothSurfaceTraceSubmodule c hc horient hpTop hp →
    ReconstructionWeakSolution hc horient hp hpTop g ρ hρ u →
    ∀ h : ReconstructionNoncriticalRep hc horient hpTop u F,
      (SurfaceConductivityDensity.linearized hc horient
        (by simpa using ENNReal.toReal_strict_mono hpTop hp : 1 < p.toReal)
        (SurfaceMetricInCharts.ofIntrinsic c hc g) (fun _ => 1) continuous_const
        (fun _ => zero_lt_one)
        (NoncriticalCovectors.ofC1Representative hc horient F h.1 h.2.1)).IsSmooth c

/-- The conclusion of the inverse implications: one smooth orientation-preserving
diffeomorphism fixing every boundary point with `Φ^* g₂ = g₁`, intrinsically and in charts. -/
def ReconstructionConclusion (g₁ g₂ : IntrinsicMetric M) : Prop :=
  ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
    SurfaceOrientationPreserving c Φ ∧
    PreservesIntrinsicMetric Φ.toHomeomorph g₁ g₂ ∧
    MetricPullbackInCharts c Φ (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂)

variable [CompactSpace M] [ConnectedSpace M]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The common assembly: from equal nonlinear data at two noncritical backgrounds with the same
smooth trace, and smoothness of the two linearized densities, the reconstruction holds. -/
theorem reconstruction_of_backgrounds
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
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
  have hd := hsat Φ
  obtain ⟨-, -, hiso⟩ := reconstruction_background_and_metric_of_pullbackEq hc horient hp hpTop
    hp₂ hinner root hroot g₁ g₂ ρ hρ u₁ u₂ hbase hF₁ hF₂ hnc₁ hnc₂ hval₁ hval₂ hw₁ hw₂ Φ hfix hd
    hpull
  exact ⟨Φ, hfix, hor, hiso, wr_metricPullback_of_preserves hc Φ g₁ g₂ hiso hor⟩

/-- **Theorem 1.1, inverse implication (conditional caller).** For smooth metrics and
`p ≠ 2`, equal nonlinear DN maps give one smooth orientation-preserving boundary-fixing `Φ`
with `Φ^* g₂ = g₁`, given the local noncritical witness and transfer and the smoothness of the
linearized densities. -/
theorem reconstruction_theorem_1_1_inverse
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
  exact reconstruction_of_backgrounds hc horient hp hpTop hp₂ hinner root hroot hbd hsat g₁ g₂
    ρ hρ u₁ u₂ F₁ F₂ hT.symm hw₁ hw₂ hr₁ hr₂ (smooth g₁ hg₁ ρ hρ u₁ F₁ hs₁ hw₁ hr₁)
    (smooth g₂ hg₂ ρ hρ u₂ F₂ hs₂ hw₂ hr₂) (Or.inl hE)

/-- **Theorem 1.6 (conditional caller).** For smooth metrics and `p ≠ 2`, let the `g₁`
solution with smooth trace `f` be noncritical, and let the symmetric second responses at `f`
exist and agree in every smooth real direction. Then one smooth orientation-preserving
boundary-fixing `Φ` has `Φ^* g₂ = g₁`, given the local transfer and the smoothness of the
linearized densities. -/
theorem reconstruction_theorem_1_6
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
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
  refine reconstruction_of_backgrounds hc horient hp hpTop hp₂ hinner root hroot hbd hsat g₁ g₂
    ρ hρ u₁ u₂ F₁ F₂ hT.symm hw₁ hw₂ hr₁ hr₂ (smooth g₁ hg₁ ρ hρ u₁ F₁ hs₁ hw₁ hr₁)
    (smooth g₂ hg₂ ρ hρ u₂ F₂ hs₂ hw₂ hr₂) (Or.inr ?_)
  intro k hk r₁ r₂ h₁ h₂
  obtain ⟨r, hr₁', hr₂'⟩ := hresp k hk
  rw [hT] at h₂
  exact (tendsto_nhds_unique h₁ hr₁').trans (tendsto_nhds_unique hr₂' h₂)

omit [Fintype ι] in
include horient in
/-- **Feed into Theorem 1.3 (known metric).** If the unit-weight reconstruction conclusion holds
for the two effective metrics `σₖ^{2/(2-p)} g` of a known metric `g`, the weights agree. With
`reconstruction_theorem_1_1_inverse` applied to the effective metrics, the only further input
is the conformal identification of the weighted DN maps with the unit-weight DN maps of the
effective metrics (`surface_metricFlux_intrinsic_effectiveMetric` at the flux level). -/
theorem reconstruction_weight_eq_of_effectiveConclusion
    (hinner : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : IntrinsicMetric M) (hg : (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth)
    {r : ℝ} (hr : r ≠ 2)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (h : ReconstructionConclusion hc (g.effectiveMetric r σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric r σ₂ hσ₂ hσ₂pos)) :
    σ₁ = σ₂ := by
  obtain ⟨Φ, hfix, hor, hiso, -⟩ := h
  exact (eq_id_and_weight_eq_of_preserves_effectiveMetric hc horient hinner hbd g hg hr σ₁ σ₂
    hσ₁ hσ₂ hσ₁pos hσ₂pos Φ hfix hor hiso).2

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstruction_of_backgrounds
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse
#print axioms PLaplaceGenus.reconstruction_theorem_1_6
#print axioms PLaplaceGenus.reconstruction_weight_eq_of_effectiveConclusion
