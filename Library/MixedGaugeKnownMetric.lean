import MixedGaugeChart
import MixedGaugeFixedMetric

/-!
# Theorem 11.5, last assertion: a known metric determines both coefficients

For a fixed smooth intrinsic metric `G`, equality of the mixed boundary maps of `(G, α₁, σ₁)`
and `(G, α₂, σ₂)` is equivalent to `α₁ = α₂ ∧ σ₁ = σ₂`, for both `r < 2` and `r > 2`.
The implication `→` goes through `theorem_11_5_mixedRecovery` and is therefore **conditional** on
the open premises `MixedQuadraticLinearDNPremise` and `PDNEffectiveMetricRecoveryPremise`; the
gauge step (`Φ = id`) is `mixedGauge_fixedMetric` and is unconditional.
-/

open Set
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 190000 in
/-- **Theorem 11.5 for a known metric (forward direction conditional).** -/
theorem mixedRecovery_knownMetric [CompactSpace M] [ConnectedSpace M]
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
    (quadPremise : MixedQuadraticLinearDNPremise hc horient)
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
    α₁ = α₂ ∧ σ₁ = σ₂ := by
  constructor
  · intro hmix
    obtain ⟨Φ, hfix, hα, hpull⟩ := (theorem_11_5_mixedRecovery hc horient hcover root hroot hbd
      hsat hp hpTop hq hqTop hlt hr hpType hqType quadPremise nonlinPremiseP nonlinPremiseQ G G
      hG hG α₁ α₂ σ₁ σ₂ hα₁ hα₂ hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos).mp hmix
    obtain ⟨-, hαeq, hσeq⟩ := mixedGauge_fixedMetric hc horient hcover hbd _ hG hr α₁ α₂ σ₁ σ₂
      hσ₁.continuous hσ₂.continuous hσ₁pos hσ₂pos Φ hfix hα hpull
    exact ⟨hαeq, hσeq⟩
  · rintro ⟨rfl, rfl⟩ ρ hρ f _ k _
    rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.mixedRecovery_knownMetric
