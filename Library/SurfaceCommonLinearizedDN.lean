import Proof.QuadraticResponseDeterminesPairing
import SurfaceLinearizedDNDiagonalResponse
import SurfaceReducedEuler

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem one_lt_twoE : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_finite : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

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
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_finite
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop
local notation "T₂" => surfaceBoundaryTraceL c hc ho one_lt_twoE two_finite
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "X₂" => BoundaryTraceSpace (p := 2) c hc

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the common canonical trace spaces, either equality of the full
nonlinear currents or agreement of the symmetric responses on smooth
directions identifies one full linearized quadratic DN map. -/
theorem exists_commonLinearizedDN_of_equalData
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
    ∃ (H₀ H₁ : X₂ →L[ℝ] V₂) (Λ : X₂ →L[ℝ] X₂ →L[ℝ] ℝ),
      (∀ k, T₂ (H₀ k) = k ∧ T₂ (H₁ k) = k) ∧
      (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C₀ ρ (H₀ k).1 w.1) ∧
      (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C₁ ρ (H₁ k).1 w.1) ∧
      ∀ k l, Λ k l = Λ l k := by
  intro E₀ E₁ hpR C₀ C₁ hdata
  have hsResp (k : X) (hk : k ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp) (r₀ r₁ : ℝ)
      (h₀ : Tendsto (symmetricSecondQuotient E₀ (T u₀) k) (𝓝[≠] 0) (𝓝 r₀))
      (h₁ : Tendsto (symmetricSecondQuotient E₁ (T u₁) k) (𝓝[≠] 0) (𝓝 r₁)) : r₀ = r₁ := by
    rcases hdata with hdata | hresp
    · have hE : E₀ = E₁ := surfaceReducedEnergy_eq_of_currentDiagonal hc ho hp hpTop
        hinner root hroot g₀ g₁ σ₀ σ₁ hσ₀ hσ₁ hσ₀pos hσ₁pos ρ hρ
        (fun f => DFunLike.congr_fun (hdata f) f)
      rw [hE, hbase] at h₀
      exact tendsto_nhds_unique h₀ h₁
    · exact hresp k hk r₀ r₁ h₀ h₁
  obtain ⟨H₀, Λ₀, hH₀, hΛ₀, hsym₀, hQc₀, hmin₀⟩ :=
    exists_surfaceDensity_DN_quadraticMinimum hc ho C₀ g₀ hinner root hroot ρ hρ
  obtain ⟨H₁, Λ₁, hH₁, hΛ₁, hsym₁, hQc₁, hmin₁⟩ :=
    exists_surfaceDensity_DN_quadraticMinimum hc ho C₁ g₁ hinner root hroot ρ hρ
  let D := smoothSurfaceTraceSubmodule c hc ho two_finite one_lt_twoE
  have hDense : Dense (D : Set X₂) :=
    dense_smoothSurfaceTraceSubmodule c hc ho two_finite one_lt_twoE hinner
  have heq : Λ₀ = Λ₁ := by
    apply eq_of_quadratic_response_on_dense_submodule D hDense Λ₀ Λ₁ hsym₀ hsym₁
    intro k hk
    obtain ⟨z₂, ⟨ψ, hψ, hz₂⟩, hTz₂⟩ :=
      (mem_smoothSurfaceTraceSubmodule c hc ho two_finite one_lt_twoE k).mp hk
    obtain ⟨z, hz, _⟩ := existsUnique_smoothAtlasSection c hc ho hpTop hψ
    have hzs : T z ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp :=
      (mem_smoothSurfaceTraceSubmodule c hc ho hpTop hp _).2 ⟨z, ⟨ψ, hψ, hz⟩, rfl⟩
    have hlim₀ := surfaceLinearizedDN_diagonal_is_secondResponse hc ho hp hpTop hp₂
      hinner root hroot g₀ σ₀ hσ₀ hσ₀pos ρ hρ u₀ hF₀ hnc₀ hval₀ hweak₀
      z z₂ ψ hz hz₂ Λ₀ hQc₀ (hmin₀ (T₂ z₂))
    have hlim₁ := surfaceLinearizedDN_diagonal_is_secondResponse hc ho hp hpTop hp₂
      hinner root hroot g₁ σ₁ hσ₁ hσ₁pos ρ hρ u₁ hF₁ hnc₁ hval₁ hweak₁
      z z₂ ψ hz hz₂ Λ₁ hQc₁ (hmin₁ (T₂ z₂))
    rw [← hTz₂]
    exact hsResp (T z) hzs _ _ hlim₀ hlim₁
  exact ⟨H₀, H₁, Λ₀, fun k => ⟨hH₀ k, hH₁ k⟩, hΛ₀, heq.symm ▸ hΛ₁, hsym₀⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_commonLinearizedDN_of_equalData
