import MixedGaugeKnownMetric

/-!
# The quadratic reduced response is the weak linear DN map

`MixedQuadraticLinearDNPremise` (stated in `MixedGaugeForward.lean`) holds on every compact
connected surface whose finite oriented atlas has covering inner sources and a boundary root
chart (`mixedQuadraticLinearDNPremise_holds`). These are exactly the standing hypotheses of
every caller of the premise.

Proof. At `e.toReal = 2` the exponent is `e = 2`. Choose any subordinate partition `ρ`. For each
`(g_k, α_k)`, `exists_surfaceQuadraticMetric_linearBoundaryResponse` gives a bounded harmonic
lift `H_k` and a bounded bilinear response `Λ_k` with `Λ_k f (T w)` equal to the weak flux of
`ofQuadraticMetric g_k α_k` and `Λ_k f = D E_k(f)`. Equal derivatives of the reduced energies
give `Λ₁ = Λ₂`, which is `SameWeakLinearDN`.

The hypotheses on the atlas cannot be dropped from the premise as a bare `Prop`: with no charts
(e.g. `ι` empty on a nonempty surface) there is no subordinate partition of unity, so
`SameSurfacePDN` holds vacuously while `SameWeakLinearDN` (which asserts the existence of a
partition) fails.

The callers `mixed_common_map_of_sameMixedDN_quad`, `theorem_11_5_mixedRecovery_quad` and
`mixedRecovery_knownMetric_quad` restate the forward geometric assembly with the quadratic
premise discharged; only the nonlinear premise `PDNEffectiveMetricRecoveryPremise` remains.
-/

open Set
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- **The quadratic premise holds.** On a compact preconnected surface with covering inner
sources and a boundary root chart, equal derivatives of the reduced quadratic energies of
`(g₁, α₁)` and `(g₂, α₂)` give equal weak linear DN maps of `α_k g_k⁻¹ dV_{g_k}`. -/
theorem mixedQuadraticLinearDNPremise_holds [CompactSpace M] [PreconnectedSpace M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0) :
    MixedQuadraticLinearDNPremise hc horient := by
  intro e _ he heTop h2 g₁ g₂ _ _ α₁ α₂ hα₁ hα₂ hα₁pos hα₂pos hDN
  have he2 : e = 2 := by
    rw [← ENNReal.ofReal_toReal heTop, h2]
    norm_num
  subst he2
  have hsrc : (⋃ i, (c i).source) = univ := by
    refine eq_univ_of_univ_subset ?_
    intro x _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩
  obtain ⟨ρ, hρ⟩ := exists_surfaceChart_partition c hsrc
  obtain ⟨H₁, Λ₁, hH₁, hΛ₁, hD₁⟩ := exists_surfaceQuadraticMetric_linearBoundaryResponse hc
    horient hcover root hroot g₁ α₁ hα₁.continuous hα₁pos ρ hρ
  obtain ⟨H₂, Λ₂, hH₂, hΛ₂, hD₂⟩ := exists_surfaceQuadraticMetric_linearBoundaryResponse hc
    horient hcover root hroot g₂ α₂ hα₂.continuous hα₂pos ρ hρ
  have hΛ : Λ₁ = Λ₂ := by
    ext1 f
    rw [hD₁, hD₂]
    exact congrFun (hDN ρ hρ) f
  refine ⟨ρ, hρ, H₁, H₂, Λ₁, hH₁, hH₂, hΛ₁, fun f w => ?_⟩
  rw [hΛ]
  exact hΛ₂ f w

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- **Theorem 11.5, forward direction, quadratic premise discharged.** As
`mixed_common_map_of_sameMixedDN`, with `MixedQuadraticLinearDNPremise` supplied by
`mixedQuadraticLinearDNPremise_holds`; only the nonlinear premise remains. -/
theorem mixed_common_map_of_sameMixedDN_quad [CompactSpace M] [ConnectedSpace M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (nonlinPremiseP : PDNEffectiveMetricRecoveryPremise hc horient hp hpTop)
    (nonlinPremiseQ : PDNEffectiveMetricRecoveryPremise hc horient hq hqTop)
    (g₁ g₂ : SurfaceMetricInCharts c) (hg₁ : g₁.IsSmooth) (hg₂ : g₂.IsSmooth)
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hmix : ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
      (hρ : ρ.IsSubordinate (fun i => (c i).source)),
      ∀ f ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc horient hqTop hq,
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient g₁
          (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) f k =
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient g₂
          (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ) f k) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x, α₂ (Φ x) = α₁ x) ∧
      MetricPullbackInCharts c Φ (g₁.effectiveMetric r σ₁ hσ₁.continuous hσ₁pos)
        (g₂.effectiveMetric r σ₂ hσ₂.continuous hσ₂pos) :=
  mixed_common_map_of_sameMixedDN hc horient hcover root hroot hbd hp hpTop hq hqTop hlt hr
    hpType hqType (mixedQuadraticLinearDNPremise_holds hc horient hcover root hroot)
    nonlinPremiseP nonlinPremiseQ g₁ g₂ hg₁ hg₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos
    hσ₁pos hσ₂pos hmix

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- **Theorem 11.5 (`th:mixedrecovery`), quadratic premise discharged.** As
`theorem_11_5_mixedRecovery`, without the hypothesis `quadPremise`; the forward implication
remains conditional only on `PDNEffectiveMetricRecoveryPremise` at the two exponents (vacuous
at the exponent `2`). -/
theorem theorem_11_5_mixedRecovery_quad [CompactSpace M] [ConnectedSpace M]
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
    (nonlinPremiseP : PDNEffectiveMetricRecoveryPremise hc horient hp hpTop)
    (nonlinPremiseQ : PDNEffectiveMetricRecoveryPremise hc horient hq hqTop)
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
  theorem_11_5_mixedRecovery hc horient hcover root hroot hbd hsat hp hpTop hq hqTop hlt hr
    hpType hqType (mixedQuadraticLinearDNPremise_holds hc horient hcover root hroot)
    nonlinPremiseP nonlinPremiseQ G₁ G₂ hG₁ hG₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos
    hσ₁pos hσ₂pos

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- **Theorem 11.5 for a known metric, quadratic premise discharged.** As
`mixedRecovery_knownMetric`, without the hypothesis `quadPremise`. -/
theorem mixedRecovery_knownMetric_quad [CompactSpace M] [ConnectedSpace M]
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
    (nonlinPremiseP : PDNEffectiveMetricRecoveryPremise hc horient hp hpTop)
    (nonlinPremiseQ : PDNEffectiveMetricRecoveryPremise hc horient hq hqTop)
    (G : IntrinsicMetric M) (hG : (SurfaceMetricInCharts.ofIntrinsic c hc G).IsSmooth)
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
          (SurfaceMetricInCharts.ofIntrinsic c hc G)
          (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) f k =
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc G)
          (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ) f k) ↔
    α₁ = α₂ ∧ σ₁ = σ₂ :=
  mixedRecovery_knownMetric hc horient hcover root hroot hbd hsat hp hpTop hq hqTop hlt hr
    hpType hqType (mixedQuadraticLinearDNPremise_holds hc horient hcover root hroot)
    nonlinPremiseP nonlinPremiseQ G hG α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.mixedQuadraticLinearDNPremise_holds
#print axioms PLaplaceGenus.mixed_common_map_of_sameMixedDN_quad
#print axioms PLaplaceGenus.theorem_11_5_mixedRecovery_quad
#print axioms PLaplaceGenus.mixedRecovery_knownMetric_quad
