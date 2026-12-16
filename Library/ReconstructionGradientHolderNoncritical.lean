import ReconstructionSmoothnessProved

/-!
# The noncritical gradient Hölder premise

`reconstructionSmoothBackgroundPremise_of_split` uses the gradient Hölder premise
`ReconstructionGradientHolderPremise` (Tolksdorf/Lieberman, no noncriticality) only for a `C¹`
representative `F` with `dF ≠ 0` at every point of the surface: the premise it proves,
`ReconstructionSmoothBackgroundPremise`, assumes `∀ x, mfderiv F x ≠ 0`.

This module records the strictly weaker input that the chain actually needs.

* `ReconstructionNoncriticalGradientHolderPremise`: the gradient Hölder premise with the extra
  hypothesis `∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0`. The general premise implies it
  (`reconstructionNoncriticalGradientHolderPremise_of_gradientHolder`).
* `reconstructionSmoothBackgroundPremise_of_noncriticalHolder_split`: the split of the background
  regularity premise, with the noncritical premise in place of the general one.
* Callers, with the planar bootstrap proved (`reconstructionQuasilinearChartRegularityPremise_holds`):
  `reconstructionSmoothBackgroundPremise_of_noncriticalGradientHolder`,
  `reconstructionLinearizedSmoothPremise_of_noncriticalGradientHolder`,
  `reconstruction_theorem_1_1_inverse_of_noncriticalGradientHolder`,
  `reconstruction_theorem_1_6_of_noncriticalGradientHolder`,
  `reconstruction_theorem_11_5_of_noncriticalGradientHolder`.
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

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

set_option synthInstance.maxHeartbeats 240000 in
/-- **Noncritical gradient Hölder premise.** `ReconstructionGradientHolderPremise` restricted to
`C¹` representatives `F` with `dF ≠ 0` at every point of the closed surface: for smooth chart
metric and weight, a weak solution of the weighted `p`-Laplace equation (zero-trace tests) whose
trace is the trace of a smooth surface function, and a noncritical `C¹` representative `F`, the
chart covector of `F` is Hölder on every closed chart core. -/
def ReconstructionNoncriticalGradientHolderPremise : Prop :=
  ∀ (g : SurfaceMetricInCharts c),
    (∀ i k l, ContDiffOn ℝ ∞ (fun q => g.coeff i q k l) (c i).coordinateClosure) →
  ∀ (σ : M → ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ → (∀ x, 0 < σ x) →
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V), T u ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp →
    (let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0) →
  ∀ (F : M → ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F →
    (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) →
    (∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F ∘ (c i).coordinates.symm) →
    ∀ i, ∃ β K : ℝ≥0, 0 < β ∧
      HolderOnWith K β (surfaceChartCovector F (c i)) (c i).coordinateClosure

/-- The general gradient Hölder premise implies the noncritical one. -/
theorem reconstructionNoncriticalGradientHolderPremise_of_gradientHolder
    (hholder : ReconstructionGradientHolderPremise hc ho hp hpTop) :
    ReconstructionNoncriticalGradientHolderPremise hc ho hp hpTop :=
  fun g hg σ hσs hσpos ρ hρ u htr hweak F hF _ hval =>
    hholder g hg σ hσs hσpos ρ hρ u htr hweak F hF hval

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The split with the noncritical premise.** The noncritical gradient Hölder premise and the
planar noncritical bootstrap premise imply `ReconstructionSmoothBackgroundPremise` for every
atlas whose inner sources cover the surface. The proof is that of
`reconstructionSmoothBackgroundPremise_of_split`; the noncriticality hypothesis of the target
premise is passed on to the Hölder premise. -/
theorem reconstructionSmoothBackgroundPremise_of_noncriticalHolder_split
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionNoncriticalGradientHolderPremise hc ho hp hpTop)
    (hboot : ReconstructionNoncriticalChartBootstrapPremise p.toReal) :
    ReconstructionSmoothBackgroundPremise hc ho hp hpTop := by
  intro g hg σ hσs hσpos ρ hρ u htr hweak F hF hnc hval
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  have hσ : Continuous σ := hσs.continuous
  obtain ⟨z, ⟨f, hf, hfz⟩, hTz⟩ := htr
  have hbd : EqOn F f ((𝓡∂ 2).boundary M) :=
    continuousSurface_eqOn_boundary_of_sameTrace c hc ho hpTop hp hinner u z hTz.symm
      hF.continuous hf.continuous hval hfz
  refine contMDiff_of_chartReadings hc hinner fun i x hx => ?_
  obtain ⟨β, K, hβ, hhol⟩ := hholder g hg σ hσs hσpos ρ hρ u ⟨z, ⟨f, hf, hfz⟩, hTz⟩ hweak F hF
    hnc hval i
  obtain ⟨hKsub, hOsub⟩ := rrPatch_subsets (c := c) i hx
  set q₀ := (c i).coordinates x with hq₀
  set r := (c i).radius / 2 with hr
  have hrange : range (𝓡∂ 2) = {q : ChartPlane | 0 ≤ q 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hq₀mem : q₀ ∈ range (𝓡∂ 2) := ⟨(c i).chart x, rfl⟩
  rw [hrange] at hq₀mem
  have hrpos : 0 < r := half_pos (c i).radius_pos
  have hgrad := (weakSection_closedChartCovectors hc ho hpTop u hF hval i).2
  have hv : ∀ᵐ q ∂(a).chartMeasure i, q ∈ rrPatch q₀ r →
      WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceChartCovector F (c i) q := by
    filter_upwards [hgrad] with q hq _ using hq
  rw [hrange]
  refine hboot hpR (g.coeff i) (σ ∘ (c i).coordinates.symm) (F ∘ (c i).coordinates.symm)
    (f ∘ (c i).coordinates.symm) (surfaceChartCovector F (c i)) q₀ r β K hq₀mem hrpos hβ
    (fun k l => (hg i k l).mono hKsub) (fun q hq => g.posDef i q (hKsub hq))
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσs i).mono hKsub)
    (fun q _ => hσpos _)
    (hF.continuous.comp_continuousOn ((c i).continuousOn_coordinateClosure_inverse.mono hKsub))
    (fun q hq => rrDifferentiableAt_and_chartDifferential_eq (c i) (hc i) hF (hOsub hq))
    (hhol.mono hKsub)
    (fun q hq => surfaceChartCovector_ne_zero_at (c i) (hc i) F (hKsub hq) (hnc _))
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hf i).mono hKsub)
    ?_ ?_
  · intro q hq h0
    have hqt : q ∈ (c i).coordinates.target := coordinateClosure_subset_target (c i) (hKsub hq)
    have hsrc : (c i).coordinates.symm q ∈ (c i).chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using
        (c i).coordinates.map_target hqt
    have hval0 : ((c i).chart ((c i).coordinates.symm q)).val 0 = 0 := by
      have h := (c i).coordinates.right_inv hqt
      change ((c i).chart ((c i).coordinates.symm q)).val = q at h
      rw [h, h0]
    exact hbd ((surfaceBoundaryPoint_iff_chart_zero (hc i) hsrc).2 hval0)
  · intro φ hφ hφs
    exact surfacePChartFlux_weak_divergence_zero hc ho hp hpTop g σ hσ hσpos ρ hρ u hweak i
      (rrPatch q₀ r) (isOpen_rrPatch q₀ r) hOsub (surfaceChartCovector F (c i)) hv φ hφ hφs

/-- `ReconstructionSmoothBackgroundPremise` from the noncritical gradient Hölder premise, the
planar bootstrap being proved. -/
theorem reconstructionSmoothBackgroundPremise_of_noncriticalGradientHolder
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionNoncriticalGradientHolderPremise hc ho hp hpTop) :
    ReconstructionSmoothBackgroundPremise hc ho hp hpTop :=
  reconstructionSmoothBackgroundPremise_of_noncriticalHolder_split hc ho hp hpTop hinner hholder
    (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear
      reconstructionQuasilinearChartRegularityPremise_holds)

/-- The linearized smoothness premise (`smoothP`, `smoothQ` of Theorem 11.5) from the noncritical
gradient Hölder premise. -/
theorem reconstructionLinearizedSmoothPremise_of_noncriticalGradientHolder
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionNoncriticalGradientHolderPremise hc ho hp hpTop) :
    ReconstructionLinearizedSmoothPremise hc ho hp hpTop :=
  reconstructionLinearizedSmoothPremise_of_smoothBackground hc ho hp hpTop
    (reconstructionSmoothBackgroundPremise_of_noncriticalGradientHolder hc ho hp hpTop hinner
      hholder)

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

/-- **Theorem 1.1, inverse implication**, with the regularity input reduced to the noncritical
gradient Hölder premise. -/
theorem reconstruction_theorem_1_1_inverse_of_noncriticalGradientHolder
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
    (hholder : ReconstructionNoncriticalGradientHolderPremise hc horient hp hpTop)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_1_inverse_of_regularity hc horient hp hpTop hp₂ hinner root hroot hbd
    hsat g₁ g₂ hg₁ hg₂ witness transfer
    (reconstructionSmoothBackgroundPremise_of_noncriticalGradientHolder hc horient hp hpTop hinner
      hholder) hDN

/-- **Theorem 1.6**, with the regularity input reduced to the noncritical gradient Hölder
premise. -/
theorem reconstruction_theorem_1_6_of_noncriticalGradientHolder
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (transfer : ReconstructionResponseTransferPremise hc horient hp hpTop g₁ g₂)
    (hholder : ReconstructionNoncriticalGradientHolderPremise hc horient hp hpTop)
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
    (reconstructionSmoothBackgroundPremise_of_noncriticalGradientHolder hc horient hp hpTop hinner
      hholder)
    ρ hρ u₁ F₁ hs₁ hw₁ hr₁ hresp

end Callers

/-- **Theorem 11.5 (conditional caller)** with the linearized smoothness premises at both exponents
replaced by the noncritical gradient Hölder premises. -/
theorem reconstruction_theorem_11_5_of_noncriticalGradientHolder {M ι : Type*} [TopologicalSpace M]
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
    (holderP : ReconstructionNoncriticalGradientHolderPremise hc horient hp hpTop)
    (witnessQ : ∀ g : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
      ReconstructionNoncriticalWitnessPremise hc horient hq hqTop g)
    (transferQ : ∀ g₁ g₂ : IntrinsicMetric M,
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth →
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth →
      ReconstructionNoncriticalTransferPremise hc horient hq hqTop g₁ g₂)
    (holderQ : ReconstructionNoncriticalGradientHolderPremise hc horient hq hqTop)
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
    (reconstructionLinearizedSmoothPremise_of_noncriticalGradientHolder hc horient hp hpTop hcover
      holderP)
    witnessQ transferQ
    (reconstructionLinearizedSmoothPremise_of_noncriticalGradientHolder hc horient hq hqTop hcover
      holderQ)
    G₁ G₂ hG₁ hG₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionNoncriticalGradientHolderPremise_of_gradientHolder
#print axioms PLaplaceGenus.reconstructionSmoothBackgroundPremise_of_noncriticalHolder_split
#print axioms PLaplaceGenus.reconstructionSmoothBackgroundPremise_of_noncriticalGradientHolder
#print axioms PLaplaceGenus.reconstructionLinearizedSmoothPremise_of_noncriticalGradientHolder
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_of_noncriticalGradientHolder
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_of_noncriticalGradientHolder
#print axioms PLaplaceGenus.reconstruction_theorem_11_5_of_noncriticalGradientHolder
