import SurfaceJetSobolev
import SurfaceSmoothTraceValues
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped NNReal ENNReal Manifold ContDiff BoundedContinuousFunction Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "E" => ChartPlane
local notation "a" => toSobolevChartFamily c hc horient

variable {α : ℝ≥0} {B : (i : ι) → Set ((c i).coordinateClosure)}

include hc in
/-- The stored value on the open chart domains determines the entire closed
jet. If those values vanish almost everywhere, the value, gradient and
Hessian fields vanish on every compact chart core. -/
theorem surfaceJet_eq_zero_of_ae_chartValues
    (z : SurfaceChartJets c α B)
    (hz : ∀ i, surfaceJetChartValue c z i =ᵐ[volume.restrict ((c i).domain : Set E)] 0) :
    z = 0 := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  let Ω : Set E := (c i).domain
  let K : Set E := (c i).coordinateClosure
  have hΩK : Ω ⊆ K := (c i).domain_subset_coordinateClosure (hc i)
  have hKΩ : K ⊆ closure Ω := ((c i).coordinateClosure_eq_closure_domain (hc i)).le
  have hcval : ContinuousOn (surfaceJetChartValue c z i) K := continuousOn_domainRead _ _
  have hcfirst : ContinuousOn (surfaceJetFirst c z i) K := continuousOn_domainRead _ _
  have hcsecond : ContinuousOn (surfaceJetSecond c z i) K := continuousOn_domainRead _ _
  have hval : EqOn (surfaceJetChartValue c z i) (fun _ => 0) Ω :=
    Measure.eqOn_open_of_ae_eq (hz i) (c i).domain.isOpen (hcval.mono hΩK) continuousOn_const
  have hfirst : EqOn (surfaceJetFirst c z i) (fun _ => 0) Ω := by
    intro x hx
    have he : surfaceJetChartValue c z i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      ((c i).domain.isOpen.eventually_mem hx).mono fun _ hy => hval hy
    rw [surfaceJetFirst_eq_fderiv c hc z i hx, he.fderiv_eq (𝕜 := ℝ)]
    simp
  have hsecond : EqOn (surfaceJetSecond c z i) (fun _ => 0) Ω := by
    intro x hx
    have he : surfaceJetFirst c z i =ᶠ[𝓝 x] (fun _ => (0 : E →L[ℝ] ℝ)) :=
      ((c i).domain.isOpen.eventually_mem hx).mono fun _ hy => hfirst hy
    rw [← (surfaceJetFirst_hasFDerivAt c hc z i hx).fderiv, he.fderiv_eq (𝕜 := ℝ)]
    simp
  have hv := hval.of_subset_closure hcval continuousOn_const hΩK hKΩ
  have hg := hfirst.of_subset_closure hcfirst continuousOn_const hΩK hKΩ
  have hh := hsecond.of_subset_closure hcsecond continuousOn_const hΩK hKΩ
  change (z.val i).val = 0
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply BoundedContinuousFunction.ext
    intro x
    have h := hv x.2
    rw [surfaceJetChartValue, domainRead_of_mem _ _ x.2] at h
    exact h
  · apply BoundedContinuousFunction.ext
    intro x
    have h := hg x.2
    rw [surfaceJetFirst, domainRead_of_mem _ _ x.2] at h
    exact h
  · apply HolderSpace.ext
    intro x
    have h := hh x.2
    rw [surfaceJetSecond, domainRead_of_mem _ _ x.2, HolderSpace.toBoundedContinuousFunction_apply] at h
    exact h

variable [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "U" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

/-- The Sobolev representative of a homogeneous Dirichlet jet has zero
fractional trace and retains the chart value and gradient fields. -/
theorem exists_surfaceZeroTraceSobolev_of_dirichletJet
    (hcover : (⋃ i, (c i).innerSource) = univ) (z : SurfaceDirichletJets α c) :
    ∃ u : U, T u = 0 ∧
      (∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] surfaceJetChartValue c z i) ∧
      ∀ i, ∀ᵐ q ∂(a).chartMeasure i,
        WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceJetCovector c z i q := by
  obtain ⟨f, u, hf, hread, hu, hgrad⟩ := exists_surfaceSobolev_of_jet c hc horient hpTop hcover z
  have hread' (i : ι) (q : (c i).coordinateClosure) :
      f ((c i).coordinates.symm q) = (z.val i).val.1 q := by
    rw [hread i q, surfaceJetChartValue, domainRead_of_mem _ _ q.2]
  have hz (x : M) (hx : x ∉ (𝓡∂ 2).interior M) : f x = 0 :=
    surfaceDirichletJetValue_eq_zero_at_boundary c hcover z hread' hx
  refine ⟨u, ?_, ?_, hgrad⟩
  · apply boundaryTraceCoordinatesL_injective (p := p) c hc
    rw [map_zero]
    funext i
    apply Lp.ext
    filter_upwards [surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop u hf hu i,
      Lp.coeFn_zero ℝ p (volume.restrict (c i).innerBoundaryWindow),
      ae_restrict_mem (μ := (volume : Measure ℝ)) (c i).isOpen_innerBoundaryWindow.measurableSet]
      with y hy hzero hy'
    rw [hy]
    change _ = ((0 : Lp ℝ p (volume.restrict (c i).innerBoundaryWindow)) : ℝ → ℝ) y
    rw [hzero]
    obtain ⟨x, hx, he⟩ := hy'
    have hxs := ((c i).mem_innerSource_iff.1 hx).1
    rw [← he, (c i).chart.left_inv hxs]
    apply hz
    intro hI
    apply (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hI)
    rw [surfaceBoundaryPoint_iff_chart_zero (hc i) hxs, he]
    simp [surfaceBoundaryModelPoint, surfaceBoundaryLine]
  · intro i
    filter_upwards [hu i,
      ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet] with q hq hdom
    rw [hq]
    exact hread i ⟨q, (c i).domain_subset_coordinateClosure (hc i) hdom⟩

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceJet_eq_zero_of_ae_chartValues
#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceZeroTraceSobolev_of_dirichletJet
