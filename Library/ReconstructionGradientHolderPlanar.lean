import ReconstructionGradientHolderNoncritical

/-!
# The noncritical gradient Hölder input as a planar statement

`reconstructionSmoothBackgroundPremise_of_noncriticalHolder_split` uses the noncritical gradient
Hölder premise only on the closed patch `rrClosedPatch q₀ (radius / 2)` at the chart reading `q₀`
of an inner-source point, and only to feed the planar bootstrap
`ReconstructionNoncriticalChartBootstrapPremise`. The bootstrap concludes smoothness at the centre
`q₀`, so it may equally be applied on a smaller patch. This module therefore replaces the
surface premise by a purely planar, local one.

* `ReconstructionNoncriticalChartGradientHolderPremise p` (**planar, local**): on one closed patch
  `K = closedBall q₀ r ∩ {0 ≤ q 0}`, with smooth positive definite metric `G` and smooth weight
  `s > 0` on `K`, let `u` be continuous on `K` and differentiable on the open part `O` with
  gradient `v`, where `v` is **continuous** and nowhere zero on `K`, `u` agrees on the flat face
  with a function `ψ` smooth on `K`, and the weighted planar `p`-flux of `v` is weakly divergence
  free against smooth tests supported in `O`. Then `v` is Hölder on a smaller closed patch
  `rrClosedPatch q₀ r'`, `0 < r' ≤ r`. This is the noncritical case of the local boundary
  gradient Hölder estimate (Lieberman, Theorem 1; for `C¹` noncritical solutions it is the
  classical `C¹ → C^{1,β}` step of the quasilinear theory).
* `ReconstructionNoncriticalChartC1BootstrapPremise p`: the planar bootstrap with `v` only
  continuous. It follows from the planar Hölder premise and the bootstrap
  (`reconstructionNoncriticalChartC1BootstrapPremise_of_holder`).
* `reconstructionSmoothBackgroundPremise_of_c1Bootstrap`: the surface-to-chart reduction with no
  Hölder input at all; the continuity of the chart covector of a `C¹` function on the closed
  chart core is `weakSection_closedChartCovectors`.
* Callers with only the planar premise:
  `reconstructionSmoothBackgroundPremise_of_chartGradientHolder`,
  `reconstructionLinearizedSmoothPremise_of_chartGradientHolder`,
  `reconstruction_theorem_1_1_inverse_of_chartGradientHolder`,
  `reconstruction_theorem_1_6_of_chartGradientHolder`,
  `reconstruction_theorem_11_5_of_chartGradientHolder`.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti Metric
open scoped Manifold ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

/-- **Planar noncritical gradient Hölder premise** (local, boundary or interior centre). The
hypotheses are those of `ReconstructionNoncriticalChartBootstrapPremise` with the Hölder
hypothesis on the gradient `v` weakened to continuity; the conclusion is that `v` is Hölder on a
smaller closed patch. -/
def ReconstructionNoncriticalChartGradientHolderPremise (p : ℝ) : Prop :=
  1 < p →
  ∀ (G : ChartPlane → Mat₂) (s u ψ : ChartPlane → ℝ) (v : ChartPlane → Covector)
    (q₀ : ChartPlane) (r : ℝ),
    0 ≤ q₀ 0 → 0 < r →
    (∀ k l, ContDiffOn ℝ ∞ (fun q => G q k l) (rrClosedPatch q₀ r)) →
    (∀ q ∈ rrClosedPatch q₀ r, (G q).PosDef) →
    ContDiffOn ℝ ∞ s (rrClosedPatch q₀ r) → (∀ q ∈ rrClosedPatch q₀ r, 0 < s q) →
    ContinuousOn u (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q) →
    ContinuousOn v (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, v q ≠ 0) →
    ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) →
    (∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ rrPatch q₀ r →
      (∫ q in rrPatch q₀ r, fderiv ℝ φ q
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (s q) (G q)) (v q)))) = 0) →
    ∃ r' : ℝ, ∃ β K : ℝ≥0, 0 < r' ∧ r' ≤ r ∧ 0 < β ∧
      HolderOnWith K β v (rrClosedPatch q₀ r')

/-- **`C¹` noncritical chart bootstrap premise**: `ReconstructionNoncriticalChartBootstrapPremise`
with the gradient only continuous on the closed patch. -/
def ReconstructionNoncriticalChartC1BootstrapPremise (p : ℝ) : Prop :=
  1 < p →
  ∀ (G : ChartPlane → Mat₂) (s u ψ : ChartPlane → ℝ) (v : ChartPlane → Covector)
    (q₀ : ChartPlane) (r : ℝ),
    0 ≤ q₀ 0 → 0 < r →
    (∀ k l, ContDiffOn ℝ ∞ (fun q => G q k l) (rrClosedPatch q₀ r)) →
    (∀ q ∈ rrClosedPatch q₀ r, (G q).PosDef) →
    ContDiffOn ℝ ∞ s (rrClosedPatch q₀ r) → (∀ q ∈ rrClosedPatch q₀ r, 0 < s q) →
    ContinuousOn u (rrClosedPatch q₀ r) →
    (∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q) →
    ContinuousOn v (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, v q ≠ 0) →
    ContDiffOn ℝ ∞ ψ (rrClosedPatch q₀ r) →
    (∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → u q = ψ q) →
    (∀ φ : ChartPlane → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ rrPatch q₀ r →
      (∫ q in rrPatch q₀ r, fderiv ℝ φ q
        (WithLp.toLp 2 (pChartFlux p (weightedPChartMatrix p (s q) (G q)) (v q)))) = 0) →
    ContDiffWithinAt ℝ ∞ u {q | 0 ≤ q 0} q₀

/-- A test supported in the smaller open patch: its integral over the larger patch is its
integral over the smaller one. -/
theorem rr_setIntegral_patch_eq (q₀ : ChartPlane) {r r' : ℝ} (h : r' ≤ r)
    (φ : ChartPlane → ℝ) (hφ : tsupport φ ⊆ rrPatch q₀ r') (W : ChartPlane → ChartPlane) :
    (∫ q in rrPatch q₀ r, fderiv ℝ φ q (W q)) = ∫ q in rrPatch q₀ r', fderiv ℝ φ q (W q) := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_rrPatch q₀ r).measurableSet
    (rrPatch_mono q₀ h) fun q hq => ?_
  have hns : q ∉ tsupport φ := fun hs => hq.2 (hφ hs)
  rw [fderiv_of_notMem_tsupport ℝ hns]
  rfl

/-- The planar gradient Hölder premise and the noncritical bootstrap give the `C¹` bootstrap:
apply the bootstrap on the smaller patch where the gradient is Hölder. -/
theorem reconstructionNoncriticalChartC1BootstrapPremise_of_holder {p : ℝ}
    (hholder : ReconstructionNoncriticalChartGradientHolderPremise p)
    (hboot : ReconstructionNoncriticalChartBootstrapPremise p) :
    ReconstructionNoncriticalChartC1BootstrapPremise p := by
  intro hp G s u ψ v q₀ r hq₀ hr hG hGpd hs hspos hu hdiff hv hnz hψ hface hweak
  obtain ⟨r', β, K, hr', hrr, hβ, hhol⟩ :=
    hholder hp G s u ψ v q₀ r hq₀ hr hG hGpd hs hspos hu hdiff hv hnz hψ hface hweak
  have hK := rrClosedPatch_mono q₀ hrr
  have hO := rrPatch_mono q₀ hrr
  refine hboot hp G s u ψ v q₀ r' β K hq₀ hr' hβ (fun k l => (hG k l).mono hK)
    (fun q hq => hGpd q (hK hq)) (hs.mono hK) (fun q hq => hspos q (hK hq)) (hu.mono hK)
    (fun q hq => hdiff q (hO hq)) hhol (fun q hq => hnz q (hK hq)) (hψ.mono hK)
    (fun q hq h0 => hface q (hK hq) h0) fun φ hφ hφs => ?_
  rw [← rr_setIntegral_patch_eq q₀ hrr φ hφs]
  exact hweak φ hφ (hφs.trans hO)

/-- The proved bootstrap with the planar gradient Hölder premise. -/
theorem reconstructionNoncriticalChartC1BootstrapPremise_of_chartGradientHolder {p : ℝ}
    (hholder : ReconstructionNoncriticalChartGradientHolderPremise p) :
    ReconstructionNoncriticalChartC1BootstrapPremise p :=
  reconstructionNoncriticalChartC1BootstrapPremise_of_holder hholder
    (reconstructionNoncriticalChartBootstrapPremise_of_quasilinear
      reconstructionQuasilinearChartRegularityPremise_holds)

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

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Surface-to-chart reduction with no Hölder input.** The `C¹` noncritical chart bootstrap
implies `ReconstructionSmoothBackgroundPremise` for every atlas whose inner sources cover the
surface. -/
theorem reconstructionSmoothBackgroundPremise_of_c1Bootstrap
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hboot : ReconstructionNoncriticalChartC1BootstrapPremise p.toReal) :
    ReconstructionSmoothBackgroundPremise hc ho hp hpTop := by
  intro g hg σ hσs hσpos ρ hρ u htr hweak F hF hnc hval
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  have hσ : Continuous σ := hσs.continuous
  obtain ⟨z, ⟨f, hf, hfz⟩, hTz⟩ := htr
  have hbd : EqOn F f ((𝓡∂ 2).boundary M) :=
    continuousSurface_eqOn_boundary_of_sameTrace c hc ho hpTop hp hinner u z hTz.symm
      hF.continuous hf.continuous hval hfz
  refine contMDiff_of_chartReadings hc hinner fun i x hx => ?_
  obtain ⟨hKsub, hOsub⟩ := rrPatch_subsets (c := c) i hx
  set q₀ := (c i).coordinates x with hq₀
  set r := (c i).radius / 2 with hr
  have hrange : range (𝓡∂ 2) = {q : ChartPlane | 0 ≤ q 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hq₀mem : q₀ ∈ range (𝓡∂ 2) := ⟨(c i).chart x, rfl⟩
  rw [hrange] at hq₀mem
  have hrpos : 0 < r := half_pos (c i).radius_pos
  have hcov := weakSection_closedChartCovectors hc ho hpTop u hF hval i
  have hv : ∀ᵐ q ∂(a).chartMeasure i, q ∈ rrPatch q₀ r →
      WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceChartCovector F (c i) q := by
    filter_upwards [hcov.2] with q hq _ using hq
  rw [hrange]
  refine hboot hpR (g.coeff i) (σ ∘ (c i).coordinates.symm) (F ∘ (c i).coordinates.symm)
    (f ∘ (c i).coordinates.symm) (surfaceChartCovector F (c i)) q₀ r hq₀mem hrpos
    (fun k l => (hg i k l).mono hKsub) (fun q hq => g.posDef i q (hKsub hq))
    ((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσs i).mono hKsub)
    (fun q _ => hσpos _)
    (hF.continuous.comp_continuousOn ((c i).continuousOn_coordinateClosure_inverse.mono hKsub))
    (fun q hq => rrDifferentiableAt_and_chartDifferential_eq (c i) (hc i) hF (hOsub hq))
    (hcov.1.mono hKsub)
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

/-- `ReconstructionSmoothBackgroundPremise` from the planar noncritical gradient Hölder premise
alone. -/
theorem reconstructionSmoothBackgroundPremise_of_chartGradientHolder
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionNoncriticalChartGradientHolderPremise p.toReal) :
    ReconstructionSmoothBackgroundPremise hc ho hp hpTop :=
  reconstructionSmoothBackgroundPremise_of_c1Bootstrap hc ho hp hpTop hinner
    (reconstructionNoncriticalChartC1BootstrapPremise_of_chartGradientHolder hholder)

/-- The linearized smoothness premise from the planar noncritical gradient Hölder premise. -/
theorem reconstructionLinearizedSmoothPremise_of_chartGradientHolder
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (hholder : ReconstructionNoncriticalChartGradientHolderPremise p.toReal) :
    ReconstructionLinearizedSmoothPremise hc ho hp hpTop :=
  reconstructionLinearizedSmoothPremise_of_smoothBackground hc ho hp hpTop
    (reconstructionSmoothBackgroundPremise_of_chartGradientHolder hc ho hp hpTop hinner hholder)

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

/-- **Theorem 1.1, inverse implication**, with the regularity input reduced to the planar
noncritical gradient Hölder premise. -/
theorem reconstruction_theorem_1_1_inverse_of_chartGradientHolder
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
    (hholder : ReconstructionNoncriticalChartGradientHolderPremise p.toReal)
    (hDN : SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1)) :
    ReconstructionConclusion hc g₁ g₂ :=
  reconstruction_theorem_1_1_inverse_of_regularity hc horient hp hpTop hp₂ hinner root hroot hbd
    hsat g₁ g₂ hg₁ hg₂ witness transfer
    (reconstructionSmoothBackgroundPremise_of_chartGradientHolder hc horient hp hpTop hinner
      hholder) hDN

/-- **Theorem 1.6**, with the regularity input reduced to the planar noncritical gradient Hölder
premise. -/
theorem reconstruction_theorem_1_6_of_chartGradientHolder
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hsat : ∀ (Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) i,
      ((c i).pullbackChart Ψ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (g₁ g₂ : IntrinsicMetric M)
    (hg₁ : (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth)
    (hg₂ : (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth)
    (transfer : ReconstructionResponseTransferPremise hc horient hp hpTop g₁ g₂)
    (hholder : ReconstructionNoncriticalChartGradientHolderPremise p.toReal)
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
    (reconstructionSmoothBackgroundPremise_of_chartGradientHolder hc horient hp hpTop hinner
      hholder)
    ρ hρ u₁ F₁ hs₁ hw₁ hr₁ hresp

end Callers

/-- **Theorem 11.5 (conditional caller)** with the linearized smoothness premises at both exponents
replaced by the planar noncritical gradient Hölder premises at `p` and `q`. -/
theorem reconstruction_theorem_11_5_of_chartGradientHolder {M ι : Type*} [TopologicalSpace M]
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
    (holderP : ReconstructionNoncriticalChartGradientHolderPremise p.toReal)
    (witnessQ : ∀ g : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
      ReconstructionNoncriticalWitnessPremise hc horient hq hqTop g)
    (transferQ : ∀ g₁ g₂ : IntrinsicMetric M,
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth →
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth →
      ReconstructionNoncriticalTransferPremise hc horient hq hqTop g₁ g₂)
    (holderQ : ReconstructionNoncriticalChartGradientHolderPremise q.toReal)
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
    (reconstructionLinearizedSmoothPremise_of_chartGradientHolder hc horient hp hpTop hcover
      holderP)
    witnessQ transferQ
    (reconstructionLinearizedSmoothPremise_of_chartGradientHolder hc horient hq hqTop hcover
      holderQ)
    G₁ G₂ hG₁ hG₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.rr_setIntegral_patch_eq
#print axioms PLaplaceGenus.reconstructionNoncriticalChartC1BootstrapPremise_of_holder
#print axioms PLaplaceGenus.reconstructionNoncriticalChartC1BootstrapPremise_of_chartGradientHolder
#print axioms PLaplaceGenus.reconstructionSmoothBackgroundPremise_of_c1Bootstrap
#print axioms PLaplaceGenus.reconstructionSmoothBackgroundPremise_of_chartGradientHolder
#print axioms PLaplaceGenus.reconstructionLinearizedSmoothPremise_of_chartGradientHolder
#print axioms PLaplaceGenus.reconstruction_theorem_1_1_inverse_of_chartGradientHolder
#print axioms PLaplaceGenus.reconstruction_theorem_1_6_of_chartGradientHolder
#print axioms PLaplaceGenus.reconstruction_theorem_11_5_of_chartGradientHolder
