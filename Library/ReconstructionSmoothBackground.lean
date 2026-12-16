import ReconstructionSmoothDensity
import SurfaceCommonLinearizedDN

/-!
# Reconstruction, task 2: the background regularity input and the smooth densities

`ReconstructionSmoothDensity` proves that the actual linearized densities are smooth
once the noncritical background representative is smooth up to the boundary. The
remaining analytic input is the smooth part of the manuscript's Proposition `prop:reg`:
a weak solution of the weighted `p`-Laplace equation with smooth metric, weight and
boundary trace, which has a globally noncritical `C¹` representative, has a `C^∞`
representative up to the boundary. Away from critical points the equation is uniformly
elliptic with smooth structure, and the proof is a Schauder bootstrap (difference
quotients in the tangential directions, the equation for the normal direction). No
checked statement of this form is present in the tree, so it is recorded here as the
typed premise `ReconstructionSmoothBackgroundPremise`.

* `ReconstructionSmoothBackgroundPremise` : the premise, for one atlas and one exponent.
* `reconstructionSmooth_background_linearized_isSmooth` : from the premise, the actual
  linearized density of one background is `IsSmooth`.
* `reconstructionSmooth_commonLinearizedDN_of_equalData` : the conclusion of
  `exists_commonLinearizedDN_of_equalData` together with smoothness of both actual
  densities, for smooth data with a smooth common boundary trace.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem rs_one_lt_twoE : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem rs_two_finite : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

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
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a rs_two_finite
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop
local notation "T₂" => surfaceBoundaryTraceL c hc ho rs_one_lt_twoE rs_two_finite
local notation "X" => BoundaryTraceSpace (p := p) c hc
local notation "X₂" => BoundaryTraceSpace (p := 2) c hc

set_option synthInstance.maxHeartbeats 240000 in
/-- **Background regularity premise** (smooth part of `prop:reg`, global noncritical
form). For the exponent `p` and the atlas `c`: let the chart metric `g` and the weight
`σ > 0` be smooth up to the boundary, let `u` be a weak solution of the weighted
`p`-Laplace equation (zero-trace tests, the form of `exists_commonLinearizedDN_of_equalData`)
whose boundary trace is the trace of a globally smooth function, and let `F` be a `C¹`
representative of `u` with `dF ≠ 0` everywhere on the closed surface. Then `F` is `C^∞`
up to the boundary. -/
def ReconstructionSmoothBackgroundPremise : Prop :=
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
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F

omit [CompactSpace M] [PreconnectedSpace M] in
set_option synthInstance.maxHeartbeats 240000 in
/-- From the background regularity premise: the actual linearized density of one
noncritical background with smooth data is smooth on every closed chart core. -/
theorem reconstructionSmooth_background_linearized_isSmooth
    (hreg : ReconstructionSmoothBackgroundPremise hc ho hp hpTop)
    (g : SurfaceMetricInCharts c)
    (hg : ∀ i k l, ContDiffOn ℝ ∞ (fun q => g.coeff i q k l) (c i).coordinateClosure)
    (σ : M → ℝ) (hσs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (htr : T u ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp)
    {F : M → ℝ} (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F)
    (hnc : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F x ≠ 0)
    (hval : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      F ∘ (c i).coordinates.symm)
    (hweak : let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.1 w.1 = 0)
    {pR : ℝ} (hpR : 1 < pR) :
    (SurfaceConductivityDensity.linearized hc ho hpR g σ hσ hσpos
      (NoncriticalCovectors.ofC1Representative hc ho F hF hnc)).IsSmooth c :=
  reconstructionSmooth_linearized_ofC1Representative_isSmooth hc ho hpR g hg hσs hσ hσpos hF
    (hreg g hg σ hσs hσpos ρ hρ u htr hweak F hF hnc hval) hnc

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- The linear measurement step for smooth data, with the regularity of its two actual
densities: from the background regularity premise, the conclusion of
`exists_commonLinearizedDN_of_equalData` holds and both densities are `IsSmooth`. The
second background inherits a smooth trace from `hbase`. -/
theorem reconstructionSmooth_commonLinearizedDN_of_equalData
    (hreg : ReconstructionSmoothBackgroundPremise hc ho hp hpTop)
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c)
    (hg₀ : ∀ i k l, ContDiffOn ℝ ∞ (fun q => g₀.coeff i q k l) (c i).coordinateClosure)
    (hg₁ : ∀ i k l, ContDiffOn ℝ ∞ (fun q => g₁.coeff i q k l) (c i).coordinateClosure)
    (σ₀ σ₁ : M → ℝ)
    (hσ₀s : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₀) (hσ₁s : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσ₀pos : ∀ x, 0 < σ₀ x) (hσ₁pos : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₀ u₁ : V) (hbase : T u₀ = T u₁)
    (htr : T u₀ ∈ smoothSurfaceTraceSubmodule c hc ho hpTop hp)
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
    C₀.IsSmooth c ∧ C₁.IsSmooth c ∧
    ∃ (H₀ H₁ : X₂ →L[ℝ] V₂) (Λ : X₂ →L[ℝ] X₂ →L[ℝ] ℝ),
      (∀ k, T₂ (H₀ k) = k ∧ T₂ (H₁ k) = k) ∧
      (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C₀ ρ (H₀ k).1 w.1) ∧
      (∀ k w, Λ k (T₂ w) = surfaceDensityFlux hc ho C₁ ρ (H₁ k).1 w.1) ∧
      ∀ k l, Λ k l = Λ l k := by
  intro E₀ E₁ hpR C₀ C₁ hdata
  refine ⟨?_, ?_, ?_⟩
  · exact reconstructionSmooth_background_linearized_isSmooth hc ho hp hpTop hreg g₀ hg₀ σ₀
      hσ₀s hσ₀ hσ₀pos ρ hρ u₀ htr hF₀ hnc₀ hval₀ hweak₀ hpR
  · exact reconstructionSmooth_background_linearized_isSmooth hc ho hp hpTop hreg g₁ hg₁ σ₁
      hσ₁s hσ₁ hσ₁pos ρ hρ u₁ (hbase ▸ htr) hF₁ hnc₁ hval₁ hweak₁ hpR
  · exact exists_commonLinearizedDN_of_equalData hc ho hp hpTop hp₂ hinner root hroot g₀ g₁
      σ₀ σ₁ hσ₀ hσ₁ hσ₀pos hσ₁pos ρ hρ u₀ u₁ hbase hF₀ hF₁ hnc₀ hnc₁ hval₀ hval₁ hweak₀ hweak₁
      hdata

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstructionSmooth_background_linearized_isSmooth
#print axioms PLaplaceGenus.reconstructionSmooth_commonLinearizedDN_of_equalData
