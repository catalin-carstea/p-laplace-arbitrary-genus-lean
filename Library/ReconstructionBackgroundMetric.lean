import ReconstructionOneMap
import SurfaceMatchedBackgroundMetricReconstruction
import SurfaceContinuousTracePointwiseEquality
import SurfaceCommonCoverFlux
import SurfaceCoverBoundaryCoordinates
import SurfaceAtlasRestriction
import SurfaceFixedBoundaryCharts

/-!
# Reconstruction, steps 4 and 5: backgrounds and metric for the same map

Let `Φ` be a smooth diffeomorphism of the surface fixing every boundary point with
`Φ^* C₂ = C₁`, where `Cₖ` is the actual linearized density of the unweighted p-Laplacian for
the intrinsic metric `gₖ` at the noncritical background `Fₖ`, and the two backgrounds have the
same boundary trace. `reconstruction_background_and_metric_of_pullbackEq` proves, for this
same `Φ`,

* `F₁ = F₂ ∘ Φ` (that is `u₂ = u₁ ∘ Φ⁻¹`) and `Φ^* dF₂ = dF₁`;
* `Φ^* g₂ = g₁` (`PreservesIntrinsicMetric Φ g₁ g₂`).

The transported charts `(c i) ∘ Φ` must lie in the atlas (`hd`); this holds for a saturated
atlas (`reconstruction_pulledCharts_mem_atlas`).

Proof. The first background is read on the combined atlas `c ⊔ Φ^* c`
(oriented by `reconstruction_combinedAtlas_orientation`). Its restriction to the charts of
`c` is the given `u₁` (uniqueness of the atlas section of a `C¹` function); its restriction to
the transported charts is the transported background. The weak p-Laplace equation transfers
to the transported charts by `metricFluxIntegral_eq_of_commonSections` and the trace
identification `exists_atlasCoverTraceEquiv_preservingCoordinates`. The linearized density of
the first problem on the combined atlas has the readings of `C₂` in the transported charts
(`reconstruction_transportedCoeff_eq_of_pullbackEq`). Equal traces give equal continuous
boundary values (`continuousSurface_eqOn_boundary_of_sameTrace`), and since `Φ` fixes the
boundary the transported trace matches (`surface_backgroundTrace_matches_of_physicalBoundary`).
Finally `surface_matchedBackground_and_intrinsicMetric_of_linearizedPullback` identifies the
backgrounds through the quadratic problem and reconstructs the metric pointwise.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

/-- In a saturated atlas the transported charts are atlas charts. -/
theorem reconstruction_pulledCharts_mem_atlas {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hsat : IsManifold.maximalAtlas (𝓡∂ 2) ∞ M ⊆ atlas (EuclideanHalfSpace 2) M)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) :
    ∀ i, ((c i).pullbackChart Φ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M :=
  fun i => hsat ((c i).pullbackChart_mem_maximalAtlas Φ (IsManifold.subset_maximalAtlas (hc i)))

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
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

set_option hygiene false in
local notation "dΦ" => (fun i => RelativelyCompactSurfaceChart.pullbackChart (c i) (Diffeomorph.toHomeomorph Φ))
set_option hygiene false in
local notation "KΦ" => Sum.elim c dΦ

set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Steps 4 and 5.** For the same boundary-fixing `Φ` with `Φ^* C₂ = C₁` between the actual
linearized densities, the backgrounds correspond (`F₁ = F₂ ∘ Φ`, `Φ^* dF₂ = dF₁`) and
`Φ^* g₂ = g₁`. -/
theorem reconstruction_background_and_metric_of_pullbackEq
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₁ g₂ : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₁ u₂ : Vp) (hbase : Tp u₁ = Tp u₂)
    {F₁ F₂ : M → ℝ} (hF₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₁) (hF₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₂)
    (hnc₁ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₁ x ≠ 0) (hnc₂ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₂ x ≠ 0)
    (hval₁ : ∀ i, (W1p.value (u₁.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F₁ ∘ (c i).coordinates.symm)
    (hval₂ : ∀ i, (W1p.value (u₂.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F₂ ∘ (c i).coordinates.symm)
    (hweak₁ : let part := surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (fun _ => 1) ρ hρ
      ∀ w : Vp, Tp w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.1 w.1 = 0)
    (hweak₂ : let part := surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) ρ hρ
      ∀ w : Vp, Tp w = 0 → (a).metricFluxIntegral part.metric part.weighted u₂.1 w.1 = 0)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hd : ∀ i, ((c i).pullbackChart Φ.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M) :
    let hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
    let C₁ := SurfaceConductivityDensity.linearized hc horient hpR
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (fun _ => 1) continuous_const
      (fun _ => zero_lt_one) (NoncriticalCovectors.ofC1Representative hc horient F₁ hF₁ hnc₁)
    let C₂ := SurfaceConductivityDensity.linearized hc horient hpR
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) continuous_const
      (fun _ => zero_lt_one) (NoncriticalCovectors.ofC1Representative hc horient F₂ hF₂ hnc₂)
    SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ →
    F₁ = F₂ ∘ Φ ∧
      (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₁ x =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ) F₂ (Φ x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x)) ∧
      PreservesIntrinsicMetric Φ.toHomeomorph g₁ g₂ := by
  intro hpR C₁ C₂ hpull
  have hK : ∀ k, (KΦ k).chart ∈ atlas (EuclideanHalfSpace 2) M := by
    rintro (i | i)
    exacts [hc i, hd i]
  have hall := reconstruction_combinedAtlas_orientation hc horient Φ hinner hpull
  have horient' : ∀ i j, ∀ q ∈ ((dΦ i).coordinateChange (dΦ j)).source,
      0 < (fderivWithin ℝ ((dΦ i).coordinateChange (dΦ j))
        ((dΦ i).coordinateChange (dΦ j)).source q).det :=
    fun i j => hall (Sum.inr i) (Sum.inr j)
  have hsrc : (⋃ i, (c i).source) = univ := by
    refine eq_univ_of_univ_subset ?_
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hinner ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
    exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩
  have hinner' : (⋃ i, (dΦ i).innerSource) = univ :=
    pullbackChart_innerSource_cover c Φ.toHomeomorph hinner
  have hfix' : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → Φ.toHomeomorph x = x :=
    fun x hx => hfix x hx
  -- the first background on the combined atlas
  obtain ⟨vK, hvK, -⟩ := existsUnique_contMDiffOneAtlasSection KΦ hK hall hpTop hF₁
  let u' := restrictAtlasSectionL KΦ hK hall Sum.inr hpTop vK
  have hvalue' : ∀ i, (W1p.value (u'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F₁ ∘ (dΦ i).coordinates.symm := fun i => hvK (Sum.inr i)
  have hvL : ∀ i, vK.1 (Sum.inl i) = u₁.1 i := by
    have hl := (existsUnique_contMDiffOneAtlasSection c hc horient hpTop hF₁).unique
      (y₁ := restrictAtlasSectionL KΦ hK hall Sum.inl hpTop vK) (y₂ := u₁)
      (fun i => hvK (Sum.inl i)) hval₁
    intro i
    exact congrArg (fun z => z.1 i) hl
  have hvR : ∀ j, vK.1 (Sum.inr j) = u'.1 j := fun _ => rfl
  -- the weak p-Laplace equation on the transported charts
  obtain ⟨E, D, hD, hcommon, -⟩ :=
    exists_atlasCoverTraceEquiv_preservingCoordinates KΦ hK hall hp hpTop hinner hinner'
      (fun i => (c i).pullbackChart_innerBoundaryWindow Φ.toHomeomorph)
      (fun i => (c i).innerBoundaryOverlap_pullbackChart_eq Φ.toHomeomorph (hc i) hfix')
      (fun i => (c i).surfaceBoundaryTransition_pullbackChart_eqOn_id Φ.toHomeomorph (hc i) hfix')
  let ρ' := ρ.pullbackSurface Φ
  have hρ' : ρ'.IsSubordinate (fun i => (dΦ i).source) := by
    simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using
      ρ.pullbackSurface_isSubordinate Φ hρ
  let gK := SurfaceMetricInCharts.ofIntrinsic KΦ hK g₁
  have hweak' : let part := surfaceWeightedPartition dΦ hd horient' (SurfaceMetricInCharts.ofIntrinsic dΦ hd g₁) (fun _ => 1) ρ' hρ'
      ∀ w' : SobolevChartFamily.compatibleSubmodule (p := p)
          (toSobolevChartFamily dΦ hd horient') hpTop,
        surfaceBoundaryTraceL dΦ hd horient' hp hpTop w' = 0 →
        (toSobolevChartFamily dΦ hd horient').metricFluxIntegral part.metric part.weighted
          u'.1 w'.1 = 0 := by
    intro part w' hw'
    obtain ⟨z, hzl, hzr⟩ := hcommon (E.symm w')
    have hTw : Tp (E.symm w') = 0 := by
      apply D.injective
      refine (hD (E.symm w')).trans ?_
      rw [E.apply_symm_apply, map_zero]
      exact hw'
    have key := metricFluxIntegral_eq_of_commonSections KΦ hK hall hpTop hp gK (fun _ => 1)
      continuous_const (fun _ => zero_le_one) ρ ρ' hρ hρ' u₁ (E.symm w') u' (E (E.symm w'))
      vK z hvL hzl hvR hzr
    rw [E.apply_symm_apply] at key
    exact key.symm.trans (hweak₁ (E.symm w') hTw)
  -- the transported coefficients
  let DK := SurfaceConductivityDensity.linearized hK hall hpR gK (fun _ => 1) continuous_const
    (fun _ => zero_lt_one) (NoncriticalCovectors.ofC1Representative hK hall F₁ hF₁ hnc₁)
  have hC := reconstruction_transportedCoeff_eq_of_pullbackEq hc Φ hd hsrc hpull DK
    (fun _ _ _ => rfl)
  -- the matched boundary trace
  have hbdry : EqOn F₁ F₂ ((𝓡∂ 2).boundary M) :=
    continuousSurface_eqOn_boundary_of_sameTrace c hc horient hpTop hp hinner u₁ u₂ hbase
      hF₁.continuous hF₂.continuous hval₁ hval₂
  have hB : EqOn F₁ (F₂ ∘ Φ) ((𝓡∂ 2).boundary M) := by
    intro x hx
    change F₁ x = F₂ (Φ x)
    rw [hfix x hx]
    exact hbdry hx
  have htrace := surface_backgroundTrace_matches_of_physicalBoundary Φ c hc hd horient horient'
    hp hpTop u₂ u' hF₂.continuous hF₁.continuous hB hval₂ hvalue'
  exact surface_matchedBackground_and_intrinsicMetric_of_linearizedPullback Φ c hc hd horient
    horient' hp hpTop hp₂ hinner root hroot g₂ g₁ ρ hρ u₂ u' hF₂ hF₁ hnc₂ hnc₁ hval₂ hvalue'
    htrace hC hweak₂ hweak'

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstruction_pulledCharts_mem_atlas
#print axioms PLaplaceGenus.reconstruction_background_and_metric_of_pullbackEq
