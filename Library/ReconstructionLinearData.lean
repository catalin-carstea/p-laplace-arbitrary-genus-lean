import SurfaceCommonLinearizedDN
import SurfaceInverseUniquenessInterface

/-!
# Reconstruction, step 1: linear measurements

From equal nonlinear data at two noncritical backgrounds with the same trace, on one oriented
atlas, the actual linearized conductivity densities have the same weak linear
Dirichlet-to-Neumann map in the sense of `SameWeakLinearDN`.

* `reconstruction_sameWeakLinearDN_of_equalData`: either form of the data (the disjunction of
  `exists_commonLinearizedDN_of_equalData`).
* `reconstruction_sameWeakLinearDN_of_sameNonlinearDN` (Theorem 1.1 data): equality of the full
  nonlinear Dirichlet-to-Neumann maps, i.e. of the derivatives of the reduced energies.
* `reconstruction_sameWeakLinearDN_of_sameResponses` (Theorem 1.6 data): at one voltage, the
  symmetric second responses agree in every smooth real direction whenever both exist.

The subordinate partition, the two trace lifts and the single shared pairing are exactly those
produced by `exists_commonLinearizedDN_of_equalData`; the common trace is the hypothesis
`hbase`.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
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
local notation "X" => BoundaryTraceSpace (p := p) c hc

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Step 1 (one atlas).** Equal nonlinear data at two noncritical backgrounds with the same
trace give the same weak linear DN map for the two actual linearized densities. -/
theorem reconstruction_sameWeakLinearDN_of_equalData
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀pos : ∀ x, 0 < σ₀ x) (hσ₁pos : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    {F₀ F₁ : M → ℝ} (hF₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₀) (hF₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₁)
    (hnc₀ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₀ x ≠ 0)
    (hnc₁ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₁ x ≠ 0)
    (hval₀ : ∀ i, (W1p.value (u₀.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F₀ ∘ (c i).coordinates.symm)
    (hval₁ : ∀ i, (W1p.value (u₁.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F₁ ∘ (c i).coordinates.symm)
    (hweak₀ : let part := surfaceWeightedPartition c hc ho g₀ σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.1 w.1 = 0)
    (hweak₁ : let part := surfaceWeightedPartition c hc ho g₁ σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.1 w.1 = 0) :
    let E₀ := surfaceReducedEnergy hp hpTop c hc ho g₀ σ₀ ρ hρ
    let E₁ := surfaceReducedEnergy hp hpTop c hc ho g₁ σ₁ ρ hρ
    let hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
    let C₀ := SurfaceConductivityDensity.linearized hc ho hpR g₀ σ₀ hσ₀ hσ₀pos
      (NoncriticalCovectors.ofC1Representative hc ho F₀ hF₀ hnc₀)
    let C₁ := SurfaceConductivityDensity.linearized hc ho hpR g₁ σ₁ hσ₁ hσ₁pos
      (NoncriticalCovectors.ofC1Representative hc ho F₁ hF₁ hnc₁)
    ((∀ f : X, fderiv ℝ E₀ f = fderiv ℝ E₁ f) ∨
      ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp, ∀ r₀ r₁ : ℝ,
        Tendsto (symmetricSecondQuotient E₀ (T u₀) k) (𝓝[≠] 0) (𝓝 r₀) →
        Tendsto (symmetricSecondQuotient E₁ (T u₁) k) (𝓝[≠] 0) (𝓝 r₁) → r₀ = r₁) →
    SameWeakLinearDN hc ho C₀ C₁ := by
  intro E₀ E₁ hpR C₀ C₁ hdata
  obtain ⟨H₀, H₁, Λ, hH, hΛ₀, hΛ₁, -⟩ :=
    exists_commonLinearizedDN_of_equalData hc ho hp hpTop hp₂ hinner root hroot g₀ g₁ σ₀ σ₁
      hσ₀ hσ₁ hσ₀pos hσ₁pos ρ hρ u₀ u₁ hbase hF₀ hF₁ hnc₀ hnc₁ hval₀ hval₁ hweak₀ hweak₁ hdata
  exact ⟨ρ, hρ, H₀, H₁, Λ, fun f => (hH f).1, fun f => (hH f).2, hΛ₀, hΛ₁⟩

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Step 1, Theorem 1.1 data.** Equal full nonlinear DN maps (derivatives of the reduced
energies) at two noncritical backgrounds with the same trace. -/
theorem reconstruction_sameWeakLinearDN_of_sameNonlinearDN
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀pos : ∀ x, 0 < σ₀ x) (hσ₁pos : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    {F₀ F₁ : M → ℝ} (hF₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₀) (hF₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₁)
    (hnc₀ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₀ x ≠ 0)
    (hnc₁ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₁ x ≠ 0)
    (hval₀ : ∀ i, (W1p.value (u₀.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F₀ ∘ (c i).coordinates.symm)
    (hval₁ : ∀ i, (W1p.value (u₁.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F₁ ∘ (c i).coordinates.symm)
    (hweak₀ : let part := surfaceWeightedPartition c hc ho g₀ σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.1 w.1 = 0)
    (hweak₁ : let part := surfaceWeightedPartition c hc ho g₁ σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.1 w.1 = 0)
    (hDN : ∀ f : X, fderiv ℝ (surfaceReducedEnergy hp hpTop c hc ho g₀ σ₀ ρ hρ) f =
      fderiv ℝ (surfaceReducedEnergy hp hpTop c hc ho g₁ σ₁ ρ hρ) f) :
    let hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
    SameWeakLinearDN hc ho
      (SurfaceConductivityDensity.linearized hc ho hpR g₀ σ₀ hσ₀ hσ₀pos
        (NoncriticalCovectors.ofC1Representative hc ho F₀ hF₀ hnc₀))
      (SurfaceConductivityDensity.linearized hc ho hpR g₁ σ₁ hσ₁ hσ₁pos
        (NoncriticalCovectors.ofC1Representative hc ho F₁ hF₁ hnc₁)) :=
  reconstruction_sameWeakLinearDN_of_equalData hc ho hp hpTop hp₂ hinner root hroot g₀ g₁ σ₀ σ₁
    hσ₀ hσ₁ hσ₀pos hσ₁pos ρ hρ u₀ u₁ hbase hF₀ hF₁ hnc₀ hnc₁ hval₀ hval₁ hweak₀ hweak₁
    (Or.inl hDN)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Step 1, Theorem 1.6 data.** At one voltage, the two symmetric second responses agree in
every smooth real direction in which both exist. -/
theorem reconstruction_sameWeakLinearDN_of_sameResponses
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀pos : ∀ x, 0 < σ₀ x) (hσ₁pos : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    {F₀ F₁ : M → ℝ} (hF₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₀) (hF₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₁)
    (hnc₀ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₀ x ≠ 0)
    (hnc₁ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₁ x ≠ 0)
    (hval₀ : ∀ i, (W1p.value (u₀.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F₀ ∘ (c i).coordinates.symm)
    (hval₁ : ∀ i, (W1p.value (u₁.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F₁ ∘ (c i).coordinates.symm)
    (hweak₀ : let part := surfaceWeightedPartition c hc ho g₀ σ₀ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₀.1 w.1 = 0)
    (hweak₁ : let part := surfaceWeightedPartition c hc ho g₁ σ₁ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.1 w.1 = 0)
    (hresp : ∀ k ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp, ∀ r₀ r₁ : ℝ,
      Tendsto (symmetricSecondQuotient (surfaceReducedEnergy hp hpTop c hc ho g₀ σ₀ ρ hρ)
        (T u₀) k) (𝓝[≠] 0) (𝓝 r₀) →
      Tendsto (symmetricSecondQuotient (surfaceReducedEnergy hp hpTop c hc ho g₁ σ₁ ρ hρ)
        (T u₁) k) (𝓝[≠] 0) (𝓝 r₁) → r₀ = r₁) :
    let hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
    SameWeakLinearDN hc ho
      (SurfaceConductivityDensity.linearized hc ho hpR g₀ σ₀ hσ₀ hσ₀pos
        (NoncriticalCovectors.ofC1Representative hc ho F₀ hF₀ hnc₀))
      (SurfaceConductivityDensity.linearized hc ho hpR g₁ σ₁ hσ₁ hσ₁pos
        (NoncriticalCovectors.ofC1Representative hc ho F₁ hF₁ hnc₁)) :=
  reconstruction_sameWeakLinearDN_of_equalData hc ho hp hpTop hp₂ hinner root hroot g₀ g₁ σ₀ σ₁
    hσ₀ hσ₁ hσ₀pos hσ₁pos ρ hρ u₀ u₁ hbase hF₀ hF₁ hnc₀ hnc₁ hval₀ hval₁ hweak₀ hweak₁
    (Or.inr hresp)

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstruction_sameWeakLinearDN_of_equalData
#print axioms PLaplaceGenus.reconstruction_sameWeakLinearDN_of_sameNonlinearDN
#print axioms PLaplaceGenus.reconstruction_sameWeakLinearDN_of_sameResponses
