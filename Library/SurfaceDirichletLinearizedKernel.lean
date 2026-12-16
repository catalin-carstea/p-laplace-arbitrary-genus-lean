import SurfaceDensityWeakUniqueness
import SurfaceJetZeroTrace
import SurfaceLinearizedFluxDifferentiable
import SurfaceResidualDerivative
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set Matrix TauCeti TopologicalSpace
open scoped NNReal ENNReal Manifold ContDiff BigOperators Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "a" => toSobolevChartFamily c hc horient

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp

local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)
  (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)

local notation "J" => SurfaceJets α c
local notation "D₀" => SurfaceDirichletJets α c

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

omit [CompactSpace M] [PreconnectedSpace M] [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] in
theorem surfaceJetCovector_dirichletIncl (w : D₀) (i : ι) (x : E) :
    surfaceJetCovector c (surfaceDirichletJetsToSurfaceJets c w) i x = surfaceJetCovector c w i x := by
  funext j
  change (domainRead (c i).coordinateClosure
      (((surfaceDirichletJetsToSurfaceJets c w).val i).val.2.1) x) (e j) =
    (domainRead (c i).coordinateClosure ((w.val i).val.2.1) x) (e j)
  rw [surfaceDirichletJetsToSurfaceJets_apply_reading]

include coeff hσ hσpos in
/-- The actual linearized residual on homogeneous Dirichlet jets has
trivial kernel. Its conductivity equation transfers to the quadratic
weak problem, and the zero Sobolev section determines the zero closed jet. -/
theorem surfaceDirichletResidual_linearized_injective
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (D : D₀ →L[ℝ] SurfaceHolder c α)
    (hD : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (D w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
          (surfaceDirichletJetsToSurfaceJets c w) hnc) i x) :
    Injective D := by
  have hker (w : D₀) (hw : D w = 0) : w = 0 := by
    let v := surfaceJetCovector c (surfaceDirichletJetsToSurfaceJets c w)
    let C : SurfaceConductivityDensity c := SurfaceConductivityDensity.linearized hc horient hp g σ hσ hσpos
      (surfaceJetNoncriticalCovectors c hc horient z₀ hnc)
    let L := surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
      (surfaceDirichletJetsToSurfaceJets c w) hnc
    obtain ⟨u, htu, hvu, hgu⟩ := exists_surfaceZeroTraceSobolev_of_dirichletJet c hc horient
      oneLT twoFinite hcover w
    have hgrad (i : ι) : ∀ᵐ q ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = v i q := by
      filter_upwards [hgu i] with q hq
      exact hq.trans (surfaceJetCovector_dirichletIncl c w i q).symm
    have hd i : DifferentiableOn ℝ (L i) (c i).domain :=
      surfaceJetLinearizedChartFlux_differentiableOn c hc horient coeff p z₀
        (surfaceDirichletJetsToSurfaceJets c w) hnc i
    have hdiv i q (hq : q ∈ (c i).domain) : coordinateDivergence (L i) q = 0 := by
      let x : (c i).coordinateClosure := ⟨q, (c i).domain_subset_coordinateClosure (hc i) hq⟩
      have hn : normalizedChartResidual c reference L i q = 0 := by
        rw [← hD w i x hq, hw]
        rfl
      unfold normalizedChartResidual at hn
      exact (div_eq_zero_iff.mp hn).resolve_right
        (Real.sqrt_pos.2 (reference.posDef i q x.2).det_pos).ne'
    have huweak := surfaceDensityWeak_of_coordinateDivergence c hc horient
      C reference ρ hρ hcover u v hgrad hd hdiv
    have huu := surfaceDensityWeak_eq_zero_of_trace_zero c hc horient
      C reference hcover root hroot ρ hρ u htu huweak
    apply surfaceJet_eq_zero_of_ae_chartValues c hc w
    intro i
    have he := hvu i
    rw [huu] at he
    have hzero : W1p.value (0 : W1p volume (c i).domain 2) = 0 :=
      map_zero (W1p.valueL : W1p volume (c i).domain 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict ((c i).domain : Set E)))
    change (W1p.value (0 : W1p volume (c i).domain 2) : E → ℝ) =ᵐ[_] _ at he
    rw [hzero] at he
    exact he.symm.trans (Lp.coeFn_zero _ _ _)
  intro w₁ w₂ h
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, h, sub_self]

set_option maxHeartbeats 4900000 in
include coeff hσ hσpos in
/-- The actual Dirichlet nonlinear residual germ has a checked injective
Fréchet derivative at the noncritical reference. -/
theorem exists_analyticAt_surfaceDirichletResidual_injectiveDerivative
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :
    ∃ (F : D₀ → SurfaceHolder c α) (D : D₀ →L[ℝ] SurfaceHolder c α),
      AnalyticAt ℝ F 0 ∧ HasFDerivAt F D 0 ∧ Injective D ∧
      (∀ᶠ w in 𝓝 (0 : D₀), ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
        (F w).val i x = normalizedChartResidual c reference
          (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (z₀ + surfaceDirichletJetsToSurfaceJets c w))) i x) ∧
      ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
        (D w).val i x = normalizedChartResidual c reference
          (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
            (surfaceDirichletJetsToSurfaceJets c w) hnc) i x := by
  obtain ⟨F, hFa, hF, D, hFd, hD⟩ := exists_analyticAt_surfaceJetAffineResidual_linearized
    c hc horient coeff hα (surfaceDirichletJetsToSurfaceJets c) hcover hp z₀ hnc
  have hDinj := surfaceDirichletResidual_linearized_injective
    c hc horient coeff hσ hσpos hcover root hroot ρ hρ hp z₀ hnc D hD
  exact ⟨F, D, hFa, hFd, hDinj, hF, hD⟩

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceDirichletResidual_linearized_injective

#print axioms PLaplaceGenus.DirichletHolder.exists_analyticAt_surfaceDirichletResidual_injectiveDerivative
