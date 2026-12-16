import SurfaceDirichletSmoothBoundary
import SurfaceDirichletSmoothClassical
import SurfaceDensityBoundaryRegularity
import SurfaceSmoothDirichletSolvability
import ClosureSmoothness
import IsothermalBoundarySmoothUpgrade
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

/-!
# Smoothness of the weak linear anisotropic Dirichlet solution (plan step 0.2)

On a compact bordered surface with a finite chart family, let `C` be a smooth
conductivity density and `u₀` a smooth surface function with Sobolev section `φ`.
A weak solution `u` of `div (C ∇u) = 0` with `T u = T φ` is represented by a
smooth surface function `ū`, smooth up to the boundary, which solves the density
equation classically in every open chart half ball.

* `contMDiff_of_chartReadings` : the chart criterion for smoothness on the
  bordered surface.
* `surfaceDensity_weakSolution_smooth` : the main result, whose last conjunct is
  the `hdiv` hypothesis of `surfaceDensityFlux_eq_boundaryPairing`.

Proof: `surfaceDensity_smoothLift_reduction` turns `u - φ` into a zero-trace
Poisson solution with smooth forcing; `exists_surfaceDirichletJet_of_smoothDensityPoisson`
gives a continuous global representative; interior smoothness comes from
`surfaceDensityPoisson_chart_exists_smooth` and smoothness up to the face from
`surfaceDensityPoisson_chart_flatBoundary_smooth_of_zeroTrace` together with
`contDiffOn_closure_of_iteratedFDeriv_extend`. The classical equation is
`chartDivergence_eq_zero_of_weak_smooth`.
-/

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory TopologicalSpace Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal Manifold ContDiff BigOperators Distributions Gradient InnerProductSpace Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart DirichletHolder
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a
  (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞))
  (by norm_num : (1 : ℝ≥0∞) < 2) (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)
local notation "E" => ChartPlane

omit [T2Space M] [Fintype ι] in
include hc in
/-- **Chart criterion.** A surface function whose chart readings are smooth
within the model half plane at the image of every inner source point is smooth. -/
theorem contMDiff_of_chartReadings (hcover : (⋃ i, (c i).innerSource) = univ) {f : M → ℝ}
    (h : ∀ i, ∀ x ∈ (c i).innerSource, ContDiffWithinAt ℝ ∞ (f ∘ (c i).coordinates.symm)
      (range (𝓡∂ 2)) ((c i).coordinates x)) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f := by
  intro x
  have hx : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hsrc : x ∈ (c i).chart.source := ((c i).mem_innerSource_iff.mp hi).1
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
    (IsManifold.subset_maximalAtlas (hc i)) hsrc, contMDiffWithinAt_iff_contDiffWithinAt]
  simpa only [preimage_univ, univ_inter, coordinates] using h i x hi

include hc horient in
/-- **Smoothness of the weak linear Dirichlet solution (plan step 0.2).**
Let `C` be a smooth conductivity density and `u₀` a smooth surface function
with Sobolev section `φ`. A weak solution `u` of `div (C ∇u) = 0` with the
boundary trace of `u₀` is represented by a surface function `ū` smooth up to
the boundary, and `ū` solves `div (Cₖ ∇ūₖ) = 0` classically in every open chart
half ball. -/
theorem surfaceDensity_weakSolution_smooth [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {u₀ : M → ℝ} (hu₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₀) (φ u : V)
    (hφ : ∀ i, (W1p.value (φ.1 i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      u₀ ∘ (c i).coordinates.symm)
    (htrace : T u = T φ)
    (hu : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0) :
    ∃ ū : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ū ∧
      (∀ i, (W1p.value (u.1 i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
        ū ∘ (c i).coordinates.symm) ∧
      ∀ k, ∀ q ∈ (c k).domain,
        chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector ū (c k) x) q = 0 := by
  obtain ⟨reference, hRef⟩ := exists_smooth_surfaceMetricInCharts hc
  obtain ⟨F, -, hF2, hT, hw⟩ := surfaceDensity_smoothLift_reduction c hc horient hcover
    (α := 1 / 2) (by norm_num) reference hRef C hC ρ hρ u φ hu hu₀ hφ htrace
  obtain ⟨z, hz⟩ := exists_surfaceDirichletJet_of_smoothDensityPoisson c hc horient
    (α := 1 / 2) (by norm_num) (by norm_num) reference C hcover ρ hρ F (u - φ) hT hw hC hF2
  obtain ⟨fd, ⟨-, hfd⟩, -⟩ := existsUnique_continuous_surfaceJetValue c hcover z
  have hDK (i : ι) : ((c i).domain : Set E) ⊆ (c i).coordinateClosure :=
    (c i).domain_subset_coordinateClosure (hc i)
  have hread (i : ι) : EqOn (fd ∘ (c i).coordinates.symm) (surfaceJetChartValue c z i)
      (c i).coordinateClosure := by
    intro y hy
    simp only [Function.comp, surfaceJetChartValue, domainRead_of_mem _ _ hy]
    exact hfd i ⟨y, hy⟩
  have hcont (i : ι) : ContinuousOn (fd ∘ (c i).coordinates.symm) (c i).coordinateClosure :=
    (continuousOn_domainRead _ _).congr (hread i)
  have hdae (i : ι) : (W1p.value ((u - φ).val i) : E → ℝ)
      =ᵐ[volume.restrict ((c i).domain : Set E)] fd ∘ (c i).coordinates.symm := by
    filter_upwards [hz i, ae_restrict_mem (μ := (volume : Measure E))
      (c i).domain.isOpen.measurableSet] with y hy hyD
    rw [hy, hread i (hDK i hyD)]
  have hfd_smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fd := by
    refine contMDiff_of_chartReadings hc hcover fun i x hx => ?_
    have hsrc : x ∈ (c i).chart.source := ((c i).mem_innerSource_iff.mp hx).1
    have hdist := ((c i).mem_innerSource_iff.mp hx).2
    let q : E := ((c i).chart x).val
    show ContDiffWithinAt ℝ ∞ (fd ∘ (c i).coordinates.symm) (range (𝓡∂ 2)) q
    by_cases hxI : x ∈ (𝓡∂ 2).interior M
    · have hnb : ¬ (𝓡∂ 2).IsBoundaryPoint x :=
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).mp hxI
      have hne : q 0 ≠ 0 := fun h0 => hnb ((surfaceBoundaryPoint_iff_chart_zero (hc i) hsrc).2 h0)
      have hpos : 0 < q 0 := lt_of_le_of_ne ((c i).chart x).property (Ne.symm hne)
      have hqD : q ∈ (c i).domain :=
        ⟨mem_ball.2 (hdist.trans (half_lt_self (c i).radius_pos)), hpos⟩
      obtain ⟨g, hg, hgv⟩ := surfaceDensityPoisson_chart_exists_smooth hc horient reference C
        hcover ρ hρ F (u - φ) hw i (fun k l => (hC i k l).mono (hDK i)) ((hF2 i).mono (hDK i))
      have heq : EqOn (fd ∘ (c i).coordinates.symm) g (c i).domain :=
        Measure.eqOn_open_of_ae_eq (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm (hdae i)) hgv)
          (c i).domain.isOpen ((hcont i).mono (hDK i)) hg.continuousOn
      exact ((hg.congr heq).contDiffAt ((c i).domain.isOpen.mem_nhds hqD)).contDiffWithinAt
    · have hxB : x ∈ (𝓡∂ 2).boundary M :=
        not_not.mp (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).not.mp hxI)
      have hqB : q 0 = 0 := (surfaceBoundaryPoint_iff_chart_zero (hc i) hsrc).1 hxB
      obtain ⟨s, hs, hsub, v, hv, huv, hext⟩ :=
        surfaceDensityPoisson_chart_flatBoundary_smooth_of_zeroTrace hc horient reference C
          hcover ρ hρ F (u - φ) hw hT i x hx hxB (hC i) (hF2 i)
      let O := shiftedFlatHalfBallOpen 0 q s
      have hO : IsOpen O := isOpen_shiftedFlatHalfBallOpen 0 q s
      have hcl : closure O = shiftedFlatHalfBallCore 0 q s := closure_shiftedFlatHalfBallOpen hqB hs
      have hclK : closure O ⊆ (c i).coordinateClosure := by
        rw [(c i).coordinateClosure_eq_closure_domain (hc i)]
        exact closure_mono hsub
      have heq : EqOn (fd ∘ (c i).coordinates.symm) v O :=
        Measure.eqOn_open_of_ae_eq (Filter.EventuallyEq.trans (Filter.EventuallyEq.symm
          (ae_restrict_of_ae_restrict_of_subset hsub (hdae i))) huv) hO
          ((hcont i).mono (subset_closure.trans hclK)) hv.continuousOn
      have hsm : ContDiffOn ℝ ∞ (fd ∘ (c i).coordinates.symm) (shiftedFlatHalfBallCore 0 q s) := by
        rw [← hcl]
        refine contDiffOn_closure_of_iteratedFDeriv_extend hO (convex_shiftedFlatHalfBallOpen 0 q s)
          ((hcont i).mono hclK) (hv.congr heq) fun n => ?_
        obtain ⟨G, hG, hGv⟩ := hext n
        refine ⟨G, by rw [hcl]; exact hG, fun y hy => ?_⟩
        have hev : fd ∘ (c i).coordinates.symm =ᶠ[𝓝 y] v :=
          Filter.eventually_of_mem (hO.mem_nhds hy) heq
        rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, hGv hy]
      have hcore : shiftedFlatHalfBallCore 0 q s = range (𝓡∂ 2) ∩ closedBall q s := by
        rw [range_modelWithCornersEuclideanHalfSpace]
        ext y
        simp only [shiftedFlatHalfBallCore, mem_inter_iff, mem_ofPred_eq]
        exact and_comm
      have hqcore : q ∈ shiftedFlatHalfBallCore 0 q s := ⟨mem_closedBall_self hs.le, hqB.ge⟩
      have hw' := hsm q hqcore
      rw [hcore] at hw'
      exact (contDiffWithinAt_inter (closedBall_mem_nhds q hs)).1 hw'
  let ū : M → ℝ := fun x => fd x + u₀ x
  have hū : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ū := hfd_smooth.add hu₀
  have hrep : ∀ i, (W1p.value (u.1 i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      ū ∘ (c i).coordinates.symm := by
    intro i
    have hsplit : u.val i = (u - φ).val i + φ.val i := by
      change u.val i = (u.val - φ.val) i + φ.val i
      rw [Pi.sub_apply, sub_add_cancel]
    have hval : W1p.value (u.val i) = W1p.value ((u - φ).val i) + W1p.value (φ.val i) := by
      rw [hsplit]
      simpa only [W1p.valueL_apply] using W1p.valueL.map_add ((u - φ).val i) (φ.val i)
    change (W1p.value (u.val i) : E → ℝ) =ᵐ[_] _
    rw [hval]
    filter_upwards [Lp.coeFn_add (W1p.value ((u - φ).val i)) (W1p.value (φ.val i)), hdae i, hφ i]
      with y h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  exact ⟨ū, hū, hrep, fun k q hq =>
    chartDivergence_eq_zero_of_weak_smooth hc horient hcover C hC ρ hρ u hu hū hrep k q hq⟩

include hc horient in
/-- **Caller check.** The weak flux of the Dirichlet solution against a smooth
test section is the boundary pairing of `surfaceDensityFlux_eq_boundaryPairing`,
with the smooth representative `ū` of the solution. -/
theorem surfaceDensityFlux_weakSolution_eq_boundaryPairing [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {u₀ : M → ℝ} (hu₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₀) (φ u : V)
    (hφ : ∀ i, (W1p.value (φ.1 i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
      u₀ ∘ (c i).coordinates.symm)
    (htrace : T u = T φ)
    (hu : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0) :
    ∃ ū : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ū ∧
      (∀ i, (W1p.value (u.1 i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
        ū ∘ (c i).coordinates.symm) ∧
      ∀ {w : M → ℝ}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w → ∀ w' : V,
        (∀ i, (W1p.value (w'.1 i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)]
          w ∘ (c i).coordinates.symm) →
        surfaceDensityFlux hc horient C ρ u.1 w'.1 =
          -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈
              ball (c k).center.val (c k).radius},
            ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
              w ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
              (C.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                surfaceChartCovector ū (c k) (chartProductCoordinates.symm (0, y))) 0 := by
  obtain ⟨ū, hū, hrep, hdiv⟩ := surfaceDensity_weakSolution_smooth hc horient hcover C hC ρ hρ
    hu₀ φ u hφ htrace hu
  exact ⟨ū, hū, hrep, fun hw w' hw' =>
    surfaceDensityFlux_eq_boundaryPairing hc horient C hC ρ hρ hū hw u w' hrep hw' hdiv⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.contMDiff_of_chartReadings
#print axioms PLaplaceGenus.surfaceDensity_weakSolution_smooth
#print axioms PLaplaceGenus.surfaceDensityFlux_weakSolution_eq_boundaryPairing
