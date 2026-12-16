import SurfaceMetricUniformStrongBranch
import SurfaceJetWeakSolution

noncomputable section

set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric MeasureTheory TauCeti
open scoped ENNReal NNReal BigOperators ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local notation "MetricParam" => surfaceMetricCoefficientSpace c α
local notation "J" => SurfaceJets α c
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (a)
local notation "T" => surfaceBoundaryTraceL c hc horient

include hc horient in
/-- A strong fixed-trace perturbation solves the actual variational
problem, on the same fractional Sobolev trace fiber as its reference jet. -/
theorem exists_surfaceVariational_of_metricStrongFixedTrace
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {reference : SurfaceMetricInCharts c} {z₀ z : J} {s p : ℝ} (hp : 1 < p)
    {A : MetricParam} (h : SurfaceMetricStrongFixedTrace c reference z₀ s p A z) :
    let pₑ := ENNReal.ofReal p
    let hpₑ : 1 < pₑ := by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_lt_ofReal_iff ((zero_lt_one : (0 : ℝ) < 1).trans hp)).mpr hp
    let hfin : pₑ ≠ ⊤ := ENNReal.ofReal_ne_top
    letI : Fact (1 ≤ pₑ) := ⟨hpₑ.le⟩
    ∃ (g : SurfaceMetricInCharts c) (f f₀ : M → ℝ) (u u₀ : U hfin),
      (∀ i x, g.coeff i x = metricCoefficientAtL c α i x A.val) ∧
      Continuous f ∧ Continuous f₀ ∧
      (∀ i (x : (c i).coordinateClosure),
        f ((c i).coordinates.symm x) = surfaceJetChartValue c z i x ∧
        f₀ ((c i).coordinates.symm x) = surfaceJetChartValue c z₀ i x) ∧
      (∀ i, (W1p.value (u.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      (∀ i, (W1p.value (u₀.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i] f₀ ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ x ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) x) = surfaceJetCovector c z i x) ∧
      EqOn f f₀ ((𝓡∂ 2).interior M)ᶜ ∧ T hpₑ hfin u = T hpₑ hfin u₀ ∧
      let part := surfaceWeightedPartition c hc horient g (fun _ => 1) ρ hρ
      let energy (v : U hfin) := ∑ i, ∫ x in ((a).domain i : Set ChartPlane),
        part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (v.val i) x
      ∀ v, T hpₑ hfin v = T hpₑ hfin u₀ → energy u ≤ energy v := by
  intro pₑ hpₑ hfin
  let _ : Fact (1 ≤ pₑ) := ⟨hpₑ.le⟩
  obtain ⟨hBoundary, _, g, hg, ⟨coeff⟩, hnc, hstrong⟩ := h
  have hp' : pₑ.toReal = p := ENNReal.toReal_ofReal ((zero_lt_one : (0 : ℝ) < 1).trans hp).le
  have hstrong' : ∀ i x, x ∈ (c i).domain →
      normalizedChartResidual c reference
        (weightedSurfaceChartFlux c pₑ.toReal g (fun _ => 1) (surfaceJetCovector c z)) i x = 0 := by
    rw [hp']
    exact hstrong
  obtain ⟨f, u, hf, hread, hu, hgrad, hTrace, hWeak⟩ :=
    exists_surfaceWeakSolution_of_surfaceJet c hc horient hpₑ hfin coeff hα
      continuous_const (fun _ => zero_lt_one) ρ hρ hcover z hnc hstrong'
  obtain ⟨f₀, u₀, hf₀, hread₀, hu₀, _⟩ :=
    exists_surfaceSobolev_of_jet c hc horient hfin hcover z₀
  have hEq : EqOn f f₀ ((𝓡∂ 2).interior M)ᶜ := by
    intro x hx
    have hxc : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxc
    have hs := (c i).innerSource_subset_source hi
    let q : (c i).coordinateClosure := ⟨(c i).coordinates x, ⟨x, subset_closure hs, rfl⟩⟩
    have he : (c i).coordinates.symm q = x := (c i).coordinates.left_inv (by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hs)
    rw [← he, hread i q, hread₀ i q]
    exact hBoundary i q (he.symm ▸ hx)
  have hT : T hpₑ hfin u = T hpₑ hfin u₀ := by
    apply boundaryTraceCoordinatesL_injective (p := pₑ) c hc
    funext i
    apply Lp.ext
    filter_upwards [hTrace i,
      surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hpₑ hfin u₀ hf₀ hu₀ i,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (c i).isOpen_innerBoundaryWindow.measurableSet]
      with y hy hy₀ hy'
    rw [hy, hy₀]
    obtain ⟨x, hx, he⟩ := hy'
    have hxs := ((c i).mem_innerSource_iff.1 hx).1
    rw [← he, (c i).chart.left_inv hxs]
    apply hEq
    intro hI
    apply (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hI)
    rw [surfaceBoundaryPoint_iff_chart_zero (hc i) hxs, he]
    simp [surfaceBoundaryModelPoint, surfaceBoundaryLine]
  refine ⟨g, f, f₀, u, u₀, hg, hf, hf₀, fun i q => ⟨hread i q, hread₀ i q⟩,
    hu, hu₀, hgrad, hEq, hT, ?_⟩
  intro part energy v hv
  exact (surfaceTrace_minimal_iff_weak hpₑ hfin c hc horient g (fun _ => 1)
    continuous_const (fun _ => zero_lt_one) ρ hρ u).mpr hWeak v (hv.trans hT.symm)

#print axioms exists_surfaceVariational_of_metricStrongFixedTrace

end PLaplaceGenus.DirichletHolder
