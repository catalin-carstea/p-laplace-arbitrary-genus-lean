import SurfaceMetricFixedTraceVariational
import SurfaceTraceEnergyUniqueness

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

/-- The unweighted variational Dirichlet solution with an exact continuous
representative and the prescribed affine trace. -/
structure SurfaceFlatFixedTraceSolution
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hfin : p ≠ ⊤)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (A : MetricParam) (z : J) (ℓ : M → ℝ) where
  metric : SurfaceMetricInCharts c
  metric_read : ∀ i x, metric.coeff i x = metricCoefficientAtL c α i x A.val
  value : M → ℝ
  continuous_value : Continuous value
  chart_value : ∀ i (x : (c i).coordinateClosure),
    value ((c i).coordinates.symm x) = surfaceJetChartValue c z i x
  boundary_value : EqOn value ℓ ((𝓡∂ 2).interior M)ᶜ
  weakSolution : U hfin
  lift : U hfin
  section_value : ∀ i, (W1p.value (weakSolution.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
    value ∘ (c i).coordinates.symm
  lift_value : ∀ i, (W1p.value (lift.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
    ℓ ∘ (c i).coordinates.symm
  section_gradient : ∀ i, ∀ᵐ x ∂(a).chartMeasure i,
    WithLp.ofLp (W1p.gradient (weakSolution.val i) x) = surfaceJetCovector c z i x
  trace_eq : T hp hfin weakSolution = T hp hfin lift
  minimizer :
    let part := surfaceWeightedPartition c hc horient metric (fun _ => 1) ρ hρ
    let E (v : U hfin) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.val i) x
    ∀ v, T hp hfin v = T hp hfin lift → E weakSolution ≤ E v
  unique_minimizer :
    let part := surfaceWeightedPartition c hc horient metric (fun _ => 1) ρ hρ
    let E (v : U hfin) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
      part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.val i) x
    ∀ v, T hp hfin v = T hp hfin lift →
      (∀ w, T hp hfin w = T hp hfin lift → E v ≤ E w) → v = weakSolution

theorem nonempty_surfaceFlatFixedTraceSolution_of_strong
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (p : ℝ) (hp : 1 < p) {r : SurfaceMetricInCharts c} {z₀ z : J} {s : ℝ}
    {A : MetricParam} {ℓ : M → ℝ}
    (hRead : ∀ i (x : (c i).coordinateClosure), surfaceJetChartValue c z₀ i x = ℓ ((c i).coordinates.symm x))
    (hStrong : SurfaceMetricStrongFixedTrace c r z₀ s p A z) :
    let pₑ := ENNReal.ofReal p
    let hfin : pₑ ≠ ⊤ := ENNReal.ofReal_ne_top
    let hpₑ : 1 < pₑ := by
      have h : ENNReal.ofReal 1 < ENNReal.ofReal p :=
        (ENNReal.ofReal_lt_ofReal_iff ((zero_lt_one : (0 : ℝ) < 1).trans hp)).mpr hp
      simpa only [ENNReal.ofReal_one] using h
    letI : Fact (1 ≤ pₑ) := ⟨hpₑ.le⟩
    Nonempty (SurfaceFlatFixedTraceSolution c hc horient hpₑ hfin ρ hρ A z ℓ) := by
  intro pₑ hfin hpₑ
  let _ : Fact (1 ≤ pₑ) := ⟨hpₑ.le⟩
  obtain ⟨g, f, f₀, u, u₀, hg, hf, _, hread, hu, hu₀, hgrad, hboundary, hT, hMin⟩ :=
    exists_surfaceVariational_of_metricStrongFixedTrace c hc horient hα hcover ρ hρ hp hStrong
  have hf₀ : f₀ = ℓ := by
    funext x
    have hx : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hxS := (c i).innerSource_subset_source hi
    let q : (c i).coordinateClosure := ⟨(c i).coordinates x, ⟨x, subset_closure hxS, rfl⟩⟩
    have hq : (c i).coordinates.symm q = x := (c i).coordinates.left_inv (by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxS)
    rw [← hq, (hread i q).2, hRead i q]
  subst f₀
  refine ⟨⟨g, hg, f, hf, fun i x => (hread i x).1, hboundary, u, u₀, hu, hu₀, hgrad, hT, hMin, ?_⟩⟩
  intro part E v hv hvMin
  exact eq_of_surfaceTraceEnergy_minimizers c hc horient (p := pₑ) hpₑ hfin hcover root hroot g ρ hρ
    u u₀ v hT hv hMin hvMin

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.nonempty_surfaceFlatFixedTraceSolution_of_strong
