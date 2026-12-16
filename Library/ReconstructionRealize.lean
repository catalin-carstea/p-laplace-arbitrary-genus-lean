import ReconstructionRealizeMetric
import ReconstructionEffective
import QuadraticDNBridge

/-!
# `PDNEffectiveMetricRecoveryPremise` for arbitrary chart metrics

`exists_intrinsicMetric_realizing` realizes every chart metric on a covering atlas family as the
chart reading of a continuous intrinsic metric, on every closed chart core. The data consumed by
`PDNEffectiveMetricRecoveryPremise` (smoothness on the closed cores, the reduced energies on the
chart domains, the pullback identity at chart points) read the coefficients only on the closed
cores, so they transfer between `g` and the chart reading of its realization. Hence the
premise follows from `reconstruction_pDNEffectiveMetricRecovery_ofIntrinsic`, under the local
premises of the 1.1 caller (noncritical witness, transfer, linearized smoothness).

* `reconstructionRealize_pDNEffectiveMetricRecoveryPremise`: the discharge.
* `reconstructionRealize_pDNEffectiveMetricRecoveryPremise_of_two`: vacuous at exponent `2`.
* `reconstructionRealize_theorem_11_5`: Theorem 11.5 with the nonlinear premise replaced by the
  local 1.1 premises at both exponents.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

section Congr

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Smoothness on the closed cores depends only on the coefficients there. -/
theorem reconstructionRealize_isSmooth_congr {g g' : SurfaceMetricInCharts c}
    (e : ∀ i, EqOn (g.coeff i) (g'.coeff i) (c i).coordinateClosure) (hg : g.IsSmooth) :
    g'.IsSmooth := fun i k l =>
  (hg i k l).congr fun q hq => by rw [e i hq]

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- Effective metrics of chart metrics that agree on the closed cores agree there. -/
theorem reconstructionRealize_effectiveMetric_congr {g g' : SurfaceMetricInCharts c}
    {S : ι → Set ChartPlane} (e : ∀ i, EqOn (g.coeff i) (g'.coeff i) (S i)) (r : ℝ)
    (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x) (i : ι) :
    EqOn ((g.effectiveMetric r σ hσ hσpos).coeff i) ((g'.effectiveMetric r σ hσ hσpos).coeff i)
      (S i) := fun q hq => by
  change _ • g.coeff i q = _ • g'.coeff i q
  rw [e i hq]

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The chart pullback identity reads the coefficients only on the closed cores. -/
theorem reconstructionRealize_metricPullback_congr {Φ : M → M}
    {h₁ h₁' h₂ h₂' : SurfaceMetricInCharts c}
    (e₁ : ∀ i, EqOn (h₁.coeff i) (h₁'.coeff i) (c i).coordinateClosure)
    (e₂ : ∀ i, EqOn (h₂.coeff i) (h₂'.coeff i) (c i).coordinateClosure)
    (h : MetricPullbackInCharts c Φ h₁ h₂) : MetricPullbackInCharts c Φ h₁' h₂' := by
  intro i j x hx hΦ hint
  obtain ⟨hJ, hE⟩ := h i j x hx hΦ hint
  refine ⟨hJ, ?_⟩
  rw [← e₁ i (realize_coordinates_mem_closure hx), ← e₂ j (realize_coordinates_mem_closure hΦ)]
  exact hE

variable [Fintype ι]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reduced energy reads the coefficients only on the chart domains. -/
theorem reconstructionRealize_reducedEnergy_congr [CompactSpace M]
    {g g' : SurfaceMetricInCharts c}
    (e : ∀ i, EqOn (g.coeff i) (g'.coeff i) (c i).domain) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    surfaceReducedEnergy hp hpTop c hc horient g σ ρ hρ =
      surfaceReducedEnergy hp hpTop c hc horient g' σ ρ hρ := by
  have hbulk : (fun u => surfaceBulk hpTop c hc horient g σ ρ hρ u) =
      (fun u => surfaceBulk hpTop c hc horient g' σ ρ hρ u) := by
    funext u
    unfold surfaceBulk
    refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun
      (c i).domain.isOpen.measurableSet fun x hx => ?_
    change _ * SobolevChartFamily.chartEnergyDensity (g.coeff i) _ x =
      _ * SobolevChartFamily.chartEnergyDensity (g'.coeff i) _ x
    simp only [SobolevChartFamily.chartEnergyDensity, e i hx]
    rfl
  funext f
  change sInf ((fun u => surfaceBulk hpTop c hc horient g σ ρ hρ u) ''
      {v | surfaceBoundaryTraceL c hc horient hp hpTop v = f}) =
    sInf ((fun u => surfaceBulk hpTop c hc horient g' σ ρ hρ u) ''
      {v | surfaceBoundaryTraceL c hc horient hp hpTop v = f})
  rw [hbulk]

/-- Equal `p`-DN maps transfer along chart metrics that agree on the chart domains. -/
theorem reconstructionRealize_sameSurfacePDN_congr [CompactSpace M]
    {g₁ g₁' g₂ g₂' : SurfaceMetricInCharts c}
    (e₁ : ∀ i, EqOn (g₁.coeff i) (g₁'.coeff i) (c i).domain)
    (e₂ : ∀ i, EqOn (g₂.coeff i) (g₂'.coeff i) (c i).domain) {σ₁ σ₂ : M → ℝ}
    (h : SameSurfacePDN hc horient hp hpTop g₁ σ₁ g₂ σ₂) :
    SameSurfacePDN hc horient hp hpTop g₁' σ₁ g₂' σ₂ := by
  intro ρ hρ
  rw [← reconstructionRealize_reducedEnergy_congr hc horient hp hpTop e₁ σ₁ ρ hρ,
    ← reconstructionRealize_reducedEnergy_congr hc horient hp hpTop e₂ σ₂ ρ hρ]
  exact h ρ hρ

include horient in
/-- The realization of a chart metric, read back on the closed cores. -/
theorem reconstructionRealize_exists [CompactSpace M] (hinner : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) :
    ∃ G : IntrinsicMetric M, ∀ i,
      EqOn ((SurfaceMetricInCharts.ofIntrinsic c hc G).coeff i) (g.coeff i)
        (c i).coordinateClosure := by
  have hcover : (⋃ i, (c i).source) = univ :=
    eq_univ_of_univ_subset (hinner ▸ iUnion_mono fun i => (c i).innerSource_subset_source)
  exact exists_intrinsicMetric_realizing horient hc hcover g

variable [CompactSpace M] [ConnectedSpace M]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- **`PDNEffectiveMetricRecoveryPremise` for arbitrary chart metrics**, under the local premises
of the 1.1 caller for (smooth) intrinsic metrics: the noncritical witness, its transfer, and
linearized smoothness. -/
theorem reconstructionRealize_pDNEffectiveMetricRecoveryPremise
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (witness : ∀ g : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
      ReconstructionNoncriticalWitnessPremise hc horient hp hpTop g)
    (transfer : ∀ g₁ g₂ : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth →
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth →
      ReconstructionNoncriticalTransferPremise hc horient hp hpTop g₁ g₂)
    (smooth : ReconstructionLinearizedSmoothPremise hc horient hp hpTop) :
    PDNEffectiveMetricRecoveryPremise hc horient hp hpTop := by
  intro hp₂ g₁ g₂ hg₁ hg₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos hDN
  obtain ⟨G₁, e₁⟩ := reconstructionRealize_exists hc horient hinner g₁
  obtain ⟨G₂, e₂⟩ := reconstructionRealize_exists hc horient hinner g₂
  have s₁ := reconstructionRealize_isSmooth_congr (fun i => (e₁ i).symm) hg₁
  have s₂ := reconstructionRealize_isSmooth_congr (fun i => (e₂ i).symm) hg₂
  have d₁ := fun i => ((e₁ i).symm).mono ((c i).domain_subset_coordinateClosure (hc i))
  have d₂ := fun i => ((e₂ i).symm).mono ((c i).domain_subset_coordinateClosure (hc i))
  obtain ⟨Φ, hfix, hpull⟩ := reconstruction_pDNEffectiveMetricRecovery_ofIntrinsic hc horient hp
    hpTop hp₂ hinner root hroot hbd witness transfer smooth G₁ G₂ s₁ s₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos
    hσ₂pos (reconstructionRealize_sameSurfacePDN_congr hc horient hp hpTop d₁ d₂ hDN)
  exact ⟨Φ, hfix, reconstructionRealize_metricPullback_congr
    (reconstructionRealize_effectiveMetric_congr e₁ _ _ _ _)
    (reconstructionRealize_effectiveMetric_congr e₂ _ _ _ _) hpull⟩

/-- At the exponent `2` the premise is vacuous. -/
theorem reconstructionRealize_pDNEffectiveMetricRecoveryPremise_of_two (h₂ : p.toReal = 2) :
    PDNEffectiveMetricRecoveryPremise hc horient hp hpTop := fun hp₂ => absurd h₂ hp₂

end Congr

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- **Theorem 11.5 (conditional caller).** `theorem_11_5_mixedRecovery_quad` with the nonlinear
premise `PDNEffectiveMetricRecoveryPremise` at both exponents replaced by the local premises of
the 1.1 caller (noncritical witness, transfer, linearized smoothness) at those exponents. -/
theorem reconstructionRealize_theorem_11_5 {M ι : Type*} [TopologicalSpace M] [T2Space M]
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
    (smoothP : ReconstructionLinearizedSmoothPremise hc horient hp hpTop)
    (witnessQ : ∀ g : IntrinsicMetric M, (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth →
      ReconstructionNoncriticalWitnessPremise hc horient hq hqTop g)
    (transferQ : ∀ g₁ g₂ : IntrinsicMetric M,
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁).IsSmooth →
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂).IsSmooth →
      ReconstructionNoncriticalTransferPremise hc horient hq hqTop g₁ g₂)
    (smoothQ : ReconstructionLinearizedSmoothPremise hc horient hq hqTop)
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
  theorem_11_5_mixedRecovery_quad hc horient hcover root hroot hbd hsat hp hpTop hq hqTop hlt hr
    hpType hqType
    (reconstructionRealize_pDNEffectiveMetricRecoveryPremise hc horient hp hpTop hcover root hroot
      hbd witnessP transferP smoothP)
    (reconstructionRealize_pDNEffectiveMetricRecoveryPremise hc horient hq hqTop hcover root hroot
      hbd witnessQ transferQ smoothQ)
    G₁ G₂ hG₁ hG₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionRealize_isSmooth_congr
#print axioms PLaplaceGenus.reconstructionRealize_effectiveMetric_congr
#print axioms PLaplaceGenus.reconstructionRealize_metricPullback_congr
#print axioms PLaplaceGenus.reconstructionRealize_reducedEnergy_congr
#print axioms PLaplaceGenus.reconstructionRealize_sameSurfacePDN_congr
#print axioms PLaplaceGenus.reconstructionRealize_exists
#print axioms PLaplaceGenus.reconstructionRealize_pDNEffectiveMetricRecoveryPremise
#print axioms PLaplaceGenus.reconstructionRealize_pDNEffectiveMetricRecoveryPremise_of_two
#print axioms PLaplaceGenus.reconstructionRealize_theorem_11_5
