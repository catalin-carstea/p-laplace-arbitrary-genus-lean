import SurfaceDirichletSmooth
import SurfaceLinearBoundaryResponse
import SurfaceContinuousSobolevRepresentative
import HolomorphicTraceEnergy
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

/-!
# Smooth Dirichlet problem for the normalized density

For a smooth density `C` and smooth boundary datum `u₀`, there is a function `h` smooth up to
the boundary with `div (normalizedDensity C ∇h) = 0` in every open chart half ball and
`h = u₀` on `∂M`.

Route: `exists_surfaceDensity_linearBoundaryResponse` (weak solution with the trace of the
smooth section of `u₀`, for `C.normalized`), `surfaceDensity_weakSolution_smooth` (smooth
representative, classical equation) and `surface_eq_zero_at_boundary_of_zeroTrace`
(boundary values from the trace).

The weak solvability uses a chart centered on the boundary (`root`, `hroot`), as all weak
Dirichlet existence results of the project do.
-/

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory TopologicalSpace Matrix TauCeti
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
/-- **Smooth Dirichlet problem for `normalizedDensity C`.** -/
theorem exists_normalizedDensity_harmonic_extension [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    {u₀ : M → ℝ} (hu₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u₀) :
    ∃ h : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ k, ∀ q ∈ (c k).domain, chartDivergence
        (fun x => normalizedDensity (C.coeff k x) *ᵥ surfaceChartCovector h (c k) x) q = 0) ∧
      ∀ x ∈ (𝓡∂ 2).boundary M, h x = u₀ x := by
  let N := C.normalized hC hc horient
  have hN : N.IsSmooth c := SurfaceConductivityDensity.normalized_isSmooth hc horient C hC
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) (by
      intro x _
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
      exact mem_iUnion.2 ⟨i, (c i).innerSource_subset_source hi⟩)
  let g : SurfaceMetricInCharts c := (exists_smooth_surfaceMetricInCharts hc).choose
  obtain ⟨H, Λ, hH, hΛ, -, -⟩ :=
    exists_surfaceDensity_linearBoundaryResponse hc horient N g hcover root hroot ρ hρ
  obtain ⟨φ, hφ, -⟩ := existsUnique_smoothAtlasSection c hc horient (p := 2)
    ENNReal.ofNat_ne_top hu₀
  let T := surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) (by norm_num : (1 : ℝ≥0∞) < 2)
    (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)
  let u := H (T φ)
  have htrace : T u = T φ := hH (T φ)
  have hweak : ∀ w, T w = 0 → surfaceDensityFlux hc horient N ρ u.val w.val = 0 := by
    intro w hw
    have e := hΛ (T φ) w
    rw [← e]
    change Λ (T φ) (T w) = 0
    rw [hw, map_zero]
  obtain ⟨h, hh, hrep, hdiv⟩ := surfaceDensity_weakSolution_smooth hc horient hcover N hN ρ hρ
    hu₀ φ u hφ htrace hweak
  refine ⟨h, hh, hdiv, ?_⟩
  have hT0 : T (u - φ) = 0 := by rw [map_sub, htrace, sub_self]
  have hcont : Continuous (fun x => h x - u₀ x) := hh.continuous.sub hu₀.continuous
  have hrep' : ∀ i, (W1p.value ((u - φ).val i) : ChartPlane → ℝ)
      =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
        (fun x => h x - u₀ x) ∘ (c i).coordinates.symm := by
    intro i
    have hsub := Lp.coeFn_sub (W1p.value (u.val i)) (W1p.value (φ.val i))
    filter_upwards [hrep i, hφ i, hsub] with q h₁ h₂ h₃
    change W1p.value (u.val i - φ.val i) q = _
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, h₃, Pi.sub_apply, h₁, h₂]
    rfl
  have hz := DirichletHolder.surface_eq_zero_at_boundary_of_zeroTrace c hc horient
    (p := 2) ENNReal.ofNat_ne_top (by norm_num) hcover (u - φ) hT0 hcont hrep'
  intro x hx
  have hxI : x ∉ (𝓡∂ 2).interior M := by
    intro hI
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hI hx
  exact sub_eq_zero.1 (hz x hxI)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_normalizedDensity_harmonic_extension
