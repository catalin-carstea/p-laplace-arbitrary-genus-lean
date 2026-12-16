import Proof.Glue.G17ECData
import Proof.Glue.G17ECEndpoint
import Proof.Glue.G17Main
import SurfaceIntrinsicSmoothDatumTrace
import SurfaceReducedResponse
import SurfaceWeightedTraceEnergyUniqueness
import SurfaceWeakRepresentativeUniqueness
import SurfaceSmoothSections
import BoundaryRiemannianCircleDensity

/-!
# Endpoint clauses for Theorem 1.7: the clauses from the canonical measured maximum

`analyticClauses_of_canonical` derives `AnalyticClauses17` (in the chart family `c` of the
canonical endpoint, with its partition `ρ`) from `CanonicalMeasuredMaximum` and three facts that
relate the endpoint's boundary data `(e, density, μ)` to the user's boundary curves `(γ, dens)`:

* `hμ`: integration against `μ` is `∑ k ∫₀¹ f (γ k t) dens k t dt`;
* `hUniq`: a continuous periodic current is determined by its pairings with smooth boundary tests;
* `hRep`: each `γ k` is `e (τ k) ∘ standardBoundaryCircle ∘ φ_k` for a `C¹` lift `φ_k` with
  `φ_k (t + 1) = φ_k t ± 1` and nonvanishing derivative.
-/

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace TauCeti Bundle Complex
open scoped Manifold ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

namespace PLaplaceGenus.EndpointClauses17

open RelativelyCompactSurfaceChart SurfaceExtension Genus17
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓡 1
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty ↥((HS).boundary M)]
  [MeasurableSpace ↥((HS).boundary M)] [BorelSpace ↥((HS).boundary M)]

local instance boundaryManifoldEC' : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M

set_option linter.unusedSectionVars false in
set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of weighted trace-energy minimizers, in the notation of the clauses. -/
theorem eq_of_minimizers {ι : Type} [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hRoot : (c root).center.val 0 = 0)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₁ u₂ : (toSobolevChartFamily c hc ho).compatibleSubmodule (p := ENNReal.ofReal p)
      ENNReal.ofReal_ne_top)
    (hT : surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top u₁ =
      surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top u₂)
    (h₁ : ∀ w, surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top w =
      surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top u₁ →
      surfaceBulk ENNReal.ofReal_ne_top c hc ho
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ u₁ ≤
      surfaceBulk ENNReal.ofReal_ne_top c hc ho
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ w)
    (h₂ : ∀ w, surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top w =
      surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top u₂ →
      surfaceBulk ENNReal.ofReal_ne_top c hc ho
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ u₂ ≤
      surfaceBulk ENNReal.ofReal_ne_top c hc ho
        (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ w) :
    u₁ = u₂ :=
  eq_of_weightedSurfaceTraceEnergy_minimizers c hc ho (ENNReal.one_lt_ofReal.mpr hp)
    ENNReal.ofReal_ne_top hCover root hRoot _ σ hσ hσpos ρ hρ u₁ u₂ hT h₁ h₂

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
/-- **The analytic clauses from the canonical measured maximum.** -/
theorem analyticClauses_of_canonical {ι : Type} [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hRoot : (c root).center.val 0 = 0)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff HS IR ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    [Fintype (ConnectedComponents ↥((HS).boundary M))]
    (e : ConnectedComponents ↥((HS).boundary M) → C(Circle, ↥((HS).boundary M)))
    (he : ∀ i, IsLocalDiffeomorph IB IB ∞ (e i))
    (density : ConnectedComponents ↥((HS).boundary M) → Circle → ℝ≥0)
    (hdc : ∀ i, Continuous (density i)) (hdpos : ∀ i z, 0 < density i z)
    (μ : Measure ↥((HS).boundary M)) (FSeed : M → ℝ) (hSeed : ContMDiff HS IR ∞ FSeed)
    (hMax : CanonicalMeasuredMaximum c hc ho hp g σ ρ hρ e density μ FSeed)
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff IR HS ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (HS).boundary M)
    (dens : κ → ℝ → ℝ) (hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (hdenspos : ∀ k t, 0 < dens k t)
    (hμ : ∀ f : C(↥((HS).boundary M), ℝ), ∫ y, f y ∂μ =
      ∑ k, ∫ t in (0 : ℝ)..1, f ⟨γ k t, hγboundary k t⟩ * dens k t)
    (hUniq : ∀ J₁ J₂ : κ → ℝ → ℝ, (∀ k, Continuous (J₁ k)) → (∀ k, Continuous (J₂ k)) →
      (∀ k t, J₁ k (t + 1) = J₁ k t) → (∀ k t, J₂ k (t + 1) = J₂ k t) →
      (∀ φ : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯,
        ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * J₁ k t * dens k t =
          ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * J₂ k t * dens k t) → J₁ = J₂)
    (hRep : ∃ τ : κ ≃ ConnectedComponents ↥((HS).boundary M), ∀ k, ∃ (φ φ' : ℝ → ℝ) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ (∀ t, φ (t + 1) = φ t + ε) ∧ (∀ t, HasDerivAt φ (φ' t) t) ∧
      Continuous φ' ∧ (∀ t, 0 < ε * φ' t) ∧
      ∀ t, (⟨γ k t, hγboundary k t⟩ : ↥((HS).boundary M)) = e (τ k) (standardBoundaryCircle (φ t))) :
    ∃ hCW : FiniteCWType M,
      AnalyticClauses17 c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top g σ ρ hρ γ
        dens (@eulerChar M _ hCW) := by
  have hp' : (1 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp
  unfold CanonicalMeasuredMaximum at hMax
  obtain ⟨u, Fc, Λ, Jc, L, j, dt, hAll, hCW, b₀, z, m, hb₀, hm, hw₀, -, hle, hiff⟩ := hMax
  refine ⟨hCW, ?_⟩
  rw [Transport17.analyticClauses17_eq]
  have hF1 := fun b => (hAll b).1
  have hFb := fun b => (hAll b).2.1
  have hRead := fun b => (hAll b).2.2.1
  have hMin := fun b => (hAll b).2.2.2.1
  have hflux := fun b => (hAll b).2.2.2.2.1
  have hPair := fun b => (hAll b).2.2.2.2.2.1
  have hLφ := fun b => (hAll b).2.2.2.2.2.2.1
  have hjd := fun b => (hAll b).2.2.2.2.2.2.2.2.1
  have hadm := fun b => (hAll b).2.2.2.2.2.2.2.2.2
  clear hAll
  refine clauses_of_data _ _ _ _ e he density hdc hdpos μ FSeed hSeed u Fc Λ Jc
    (fun b φ => L b φ) j dt hF1 hFb hRead hMin hPair hLφ hjd hadm _ b₀ z m hb₀ hm hw₀ hle hiff
    ?hrep ?htrace ?hderiv ?hext ?huniqmin ?hcontrep γ hγ hγperiodic hγboundary dens hdens
    hdensperiodic hdenspos hμ hUniq hRep
  case hrep =>
    exact fun F hF =>
      (existsUnique_smoothAtlasSection c hc ho (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hF).exists
  case htrace =>
    intro b F₁ F₂ z₁ z₂ h1 h2 hb1 hb2 hz1 hz2
    obtain ⟨f, z0, -, -, -, h⟩ :=
      exists_intrinsicSmoothDatum_trace c hc ho hp' ENNReal.ofReal_ne_top b.contMDiff
    exact (h F₁ z₁ h1 hb1 hz1).trans (h F₂ z₂ h2 hb2 hz2).symm
  case hderiv =>
    intro b w
    rw [hflux b w]
    exact surfaceReducedEnergy_fderiv_eq_flux_of_weak hp' ENNReal.ofReal_ne_top c hc ho hCover
      root hRoot _ σ hσ.continuous hσpos ρ hρ (u b) w
      (fun z hz => by rw [← hflux b z, hz, map_zero])
  case hext =>
    intro φ
    obtain ⟨f, zf, hf, hfb, hzf, -⟩ :=
      exists_intrinsicSmoothDatum_trace c hc ho hp' ENNReal.ofReal_ne_top φ.contMDiff
    exact ⟨f, zf, hf, hfb, hzf⟩
  case huniqmin =>
    intro u₁ u₂ hT h₁ h₂
    exact eq_of_minimizers c hc ho hCover root hRoot hp g σ hσ.continuous hσpos ρ hρ u₁ u₂ hT h₁ h₂
  case hcontrep =>
    intro U F z hU hF hzU hzF
    exact continuousSurface_eq_of_chartAE c hc hCover hU hF (fun i => (hzU i).symm.trans (hzF i))

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.analyticClauses_of_canonical
