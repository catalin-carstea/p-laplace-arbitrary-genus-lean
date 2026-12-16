import SurfaceFlatMetricCoefficient
import SurfaceFlatImmersionJetUnoriented
import SurfaceMetricFixedTraceVariational
import SurfaceFluxPartition
import SurfaceTraceDirichlet
import SurfaceSmoothDirichletSolvability
import SurfaceDirichletDerivativeApplication

noncomputable section

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric MeasureTheory Matrix TauCeti
open scoped NNReal ENNReal ContDiff Manifold Topology BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M] [PreconnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local notation "MetricParam" => surfaceMetricCoefficientSpace c α
local notation "J" => SurfaceJets α c
local notation "D" => SurfaceDirichletJets α c
local notation "Y" => SurfaceHolder c α
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule a
local notation "T" => surfaceBoundaryTraceL c hc horient

omit [T2Space M] [Fintype ι] [CompactSpace M] [PreconnectedSpace M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem flatReference_metric_eq_of_coeff_eq {r g : SurfaceMetricInCharts c}
    (h : r.coeff = g.coeff) : r = g := by
  cases r
  cases g
  cases h
  rfl

/-- The flat reference coefficient graph supplies the actual homogeneous
linearized Dirichlet operator and its surjectivity. -/
theorem exists_surfaceMetricSmoothReference_dirichletOperator
    (hα : 0 < α) (hα₁ : α < 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (A₀ : MetricParam) (hA₀ : ∀ i (x : (c i).coordinateClosure),
      (metricCoefficientAtL c α i x A₀.val).PosDef)
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    {ℓ : M → ℝ} (hℓ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ℓ)
    (hRead : ∀ i (x : (c i).coordinateClosure),
      surfaceJetChartValue c z₀ i x = ℓ ((c i).coordinates.symm x))
    (hrS : ∀ i j k, ContDiffOn ℝ ∞
      (fun x => (surfaceMetricOfCoefficientJets c α A₀ hA₀).coeff i x j k) (c i).coordinateClosure) :
    let r := surfaceMetricOfCoefficientJets c α A₀ hA₀
    ∃ L : D →L[ℝ] Y, Surjective L ∧
      ∀ w i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
        (L w).val i x = normalizedChartResidual c r
          (surfaceJetLinearizedChartFlux c hc horient (g := r) (σ := fun _ => 1) p z₀
            (surfaceDirichletJetsToSurfaceJets c w) hnc) i x := by
  intro r
  obtain ⟨V, hV⟩ := exists_surfaceCoefficientReferenceDensity c hc A₀ hA₀
  obtain ⟨g, Q, _, hg, _⟩ :=
    exists_surfaceMetricJointResidual_analytic c hc horient hα₁.le hcover
      r V hV A₀ hA₀ hp z₀ hnc
  have hgEq : (g A₀).coeff = r.coeff := funext fun i => funext fun x => hg.self_of_nhds i x
  have he : g A₀ = r := flatReference_metric_eq_of_coeff_eq c hgEq
  let Q₀ : SurfaceResidualCoefficients c α r r (fun _ => 1) := he ▸ Q A₀
  obtain ⟨_, _, _, L, _, hL⟩ := exists_surfaceDirichletJetsResidual_linearized
    c hc horient Q₀ hα₁.le hcover hp z₀ hnc
  exact ⟨L, surfaceLinearizedDirichlet_surjective_of_smoothBackground c hc horient Q₀
    hα hα₁ hp contMDiff_const (fun _ => zero_lt_one) z₀ hnc hℓ hRead hrS hrS L hL
    hcover root hroot ρ hρ, hL⟩

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceMetricSmoothReference_dirichletOperator
