import SurfaceWeakDNBoundaryCurrent
import HarmonicTraceExtensionDirichlet
import ScalarRecoveryIdentity
import SurfaceSmoothGradients
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

/-!
# Lemma 9: the surface-2 solution with the trace of a surface-1 solution, and equal currents

For smooth densities `C₁, C₂` with equal weak linear Dirichlet-to-Neumann maps and a smooth
classical solution `v₁` of `div (C₁ ∇v₁) = 0`, there is a smooth classical solution `v₂` of
`div (C₂ ∇v₂) = 0` with `v₂ = v₁` on `∂M`, and the normal currents agree pointwise on every
inner boundary window: `(C₁ ∇v₁)₀ = (C₂ ∇v₂)₀` at `chartProductCoordinates.symm (0, y)`.

Route: `surfaceDensityWeak_of_smooth_classical` (the Sobolev section `φ₁` of `v₁` is weak),
`exists_surfaceDensity_linearBoundaryResponse` for `C₂` (the weak solution `u₂ = H₂ (T φ₁)`),
`surfaceDensity_weakSolution_smooth` (the smooth representative `v₂`),
`surface_eq_zero_at_boundary_of_zeroTrace` (boundary values), and
`sameBoundaryCurrents_of_weakDN` with the continuous representatives `surfaceChartCovector vⱼ`
of the gradients (`gradient_smoothAtlasSection_ae`, `surfaceChartCovector_continuousOn`).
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
/-- **The surface-2 solution and equal face currents (Lemma 9, real form).** -/
theorem exists_secondSolution_sameFaceCurrent [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂)
    {v₁ : M → ℝ} (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁)
    (hdiv₁ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0) :
    ∃ v₂ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂ ∧
      (∀ k, ∀ q ∈ (c k).domain,
        chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0) ∧
      (∀ x ∈ (𝓡∂ 2).boundary M, v₂ x = v₁ x) ∧
      ∀ j, ∀ y ∈ (c j).innerBoundaryWindow,
        (C₁.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₁ (c j) (chartProductCoordinates.symm (0, y))) 0 =
          (C₂.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₂ (c j) (chartProductCoordinates.symm (0, y))) 0 := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) (by
      intro x _
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
      exact mem_iUnion.2 ⟨i, (c i).innerSource_subset_source hi⟩)
  let g : SurfaceMetricInCharts c := (exists_smooth_surfaceMetricInCharts hc).choose
  obtain ⟨φ, hφ, hweak₁⟩ :=
    surfaceDensityWeak_of_smooth_classical hc horient hcover C₁ h₁ ρ hρ hv₁ hdiv₁
  obtain ⟨H, Λ, hH, hΛ, -, -⟩ :=
    exists_surfaceDensity_linearBoundaryResponse hc horient C₂ g hcover root hroot ρ hρ
  let T := surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) (by norm_num : (1 : ℝ≥0∞) < 2)
    (ENNReal.ofNat_ne_top : (2 : ℝ≥0∞) ≠ ⊤)
  let u := H (T φ)
  have htrace : T u = T φ := hH (T φ)
  have hweak : ∀ w, T w = 0 → surfaceDensityFlux hc horient C₂ ρ u.val w.val = 0 := by
    intro w hw
    have e := hΛ (T φ) w
    rw [← e]
    change Λ (T φ) (T w) = 0
    rw [hw, map_zero]
  obtain ⟨v₂, hv₂, hrep, hdiv₂⟩ := surfaceDensity_weakSolution_smooth hc horient hcover C₂ h₂
    ρ hρ hv₁ φ u hφ htrace hweak
  refine ⟨v₂, hv₂, hdiv₂, ?_, ?_⟩
  · have hT0 : T (u - φ) = 0 := by rw [map_sub, htrace, sub_self]
    have hcont : Continuous (fun x => v₂ x - v₁ x) := hv₂.continuous.sub hv₁.continuous
    have hrep' : ∀ i, (W1p.value ((u - φ).val i) : ChartPlane → ℝ)
        =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
          (fun x => v₂ x - v₁ x) ∘ (c i).coordinates.symm := by
      intro i
      have hsub := Lp.coeFn_sub (W1p.value (u.val i)) (W1p.value (φ.val i))
      filter_upwards [hrep i, hφ i, hsub] with q e₁ e₂ e₃
      change W1p.value (u.val i - φ.val i) q = _
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, e₃, Pi.sub_apply,
        e₁, e₂]
      rfl
    have hz := DirichletHolder.surface_eq_zero_at_boundary_of_zeroTrace c hc horient
      (p := 2) ENNReal.ofNat_ne_top (by norm_num) hcover (u - φ) hT0 hcont hrep'
    intro x hx
    have hxI : x ∉ (𝓡∂ 2).interior M := by
      intro hI
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hI hx
    exact sub_eq_zero.1 (hz x hxI)
  · intro j y hy
    have hcur := sameBoundaryCurrents_of_weakDN hc horient g hcover root hroot C₁ C₂ hDN
    exact hcur ρ hρ φ u htrace.symm hweak₁ hweak j (surfaceChartCovector v₁ (c j))
      (surfaceChartCovector v₂ (c j))
      (gradient_smoothAtlasSection_ae c hc horient ENNReal.ofNat_ne_top hv₁ φ hφ j)
      (gradient_smoothAtlasSection_ae c hc horient ENNReal.ofNat_ne_top hv₂ u hrep j)
      (surfaceChartCovector_continuousOn v₁ hv₁ (c j) (hc j))
      (surfaceChartCovector_continuousOn v₂ hv₂ (c j) (hc j)) y hy

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_secondSolution_sameFaceCurrent
