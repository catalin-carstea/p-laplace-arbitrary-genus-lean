import BoundaryMeasureIdentityGreen
import SurfaceInverseUniquenessCaller

/-!
# DN symmetry for Lemma 11 of `inverse-uniqueness.tex`

With equal weak Dirichlet-to-Neumann maps (`SameWeakLinearDN C₁ C₂`):

* `weakDN_flux_symm` : `flux_{C₁}(v₁, v₂) = flux_{C₂}(v₂, v₁)` for a weak
  `C₁`-solution `v₁` and a weak `C₂`-solution `v₂` with arbitrary traces. Both
  sides equal `Λ(T v₁, T v₂)`, and `Λ` is symmetric because the `C₁`-flux is.
* `boundaryCurrentPairing_symm` : the boundary form
  `∫_{∂M} v₂ j_{v₁} = ∫_{∂M} v₁ j_{v₂}` for smooth classical solutions, with
  the flat-face currents `-(Cⱼ∇vⱼ)₀ dy`.
-/
open Set MeasureTheory TopologicalSpace Matrix TauCeti Filter Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem bm_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem bm_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a bm_two_ne_top
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) bm_one_lt_two bm_two_ne_top

section DN

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000

variable [CompactSpace M] [PreconnectedSpace M]

include hc horient in
/-- **DN symmetry for weak solutions.** If the weak DN maps of `C₁` and `C₂`
agree, then for a weak `C₁`-solution `v₁` and a weak `C₂`-solution `v₂` with
arbitrary traces, `flux_{C₁}(v₁, v₂) = flux_{C₂}(v₂, v₁)`: both equal the
symmetric common response `Λ(T v₁, T v₂)`. -/
theorem weakDN_flux_symm
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    {C₁ C₂ : SurfaceConductivityDensity c} (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (θ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hθ : θ.IsSubordinate (fun i => (c i).source))
    (v₁ v₂ : V)
    (hv₁ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₁ θ v₁.val w.val = 0)
    (hv₂ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₂ θ v₂.val w.val = 0) :
    surfaceDensityFlux hc horient C₁ θ v₁.val v₂.val =
      surfaceDensityFlux hc horient C₂ θ v₂.val v₁.val := by
  obtain ⟨ρ, hρ, H₁, H₂, Λ, hH₁, hH₂, hΛ₁, hΛ₂⟩ := hDN
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  have e₁ := weakDN_response_eq_flux hc horient g hcover root hroot C₁ ρ θ hρ hθ H₁ Λ hH₁ hΛ₁
    v₁ hv₁ v₂
  have e₂ := weakDN_response_eq_flux hc horient g hcover root hroot C₂ ρ θ hρ hθ H₂ Λ hH₂ hΛ₂
    v₂ hv₂ v₁
  have hsymm : ∀ f f', Λ f f' = Λ f' f := by
    intro f f'
    have h₁ := hΛ₁ f (H₁ f')
    have h₂ := hΛ₁ f' (H₁ f)
    rw [hH₁] at h₁ h₂
    rw [h₁, h₂, surfaceDensityFlux_comm hc horient]
  rw [← e₁, ← e₂, hsymm]

include hc horient in
/-- **DN symmetry for smooth classical solutions, boundary form.**
`∫_{∂M} v₂ j_{v₁} = ∫_{∂M} v₁ j_{v₂}`, with the outward current
`j_{vⱼ} = -(Cⱼ∇vⱼ)₀ dy` on the flat chart faces. -/
theorem boundaryCurrentPairing_symm
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsSmooth c) (hC₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {v₁ v₂ : M → ℝ} (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁) (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂)
    (v₁' v₂' : V)
    (hrep₁ : ∀ i, (W1p.value (v₁'.1 i) : ChartPlane → ℝ)
      =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v₁ ∘ (c i).coordinates.symm)
    (hrep₂ : ∀ i, (W1p.value (v₂'.1 i) : ChartPlane → ℝ)
      =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v₂ ∘ (c i).coordinates.symm)
    (hweak₁ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₁ ρ v₁'.val w.val = 0)
    (hweak₂ : ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C₂ ρ v₂'.val w.val = 0)
    (hdiv₁ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0)
    (hdiv₂ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0) :
    (∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          v₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C₁.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₁ (c k) (chartProductCoordinates.symm (0, y))) 0) =
      ∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          v₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C₂.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₂ (c k) (chartProductCoordinates.symm (0, y))) 0 := by
  have h := weakDN_flux_symm hc horient hcover root hroot hDN ρ hρ v₁' v₂' hweak₁ hweak₂
  rw [surfaceDensityFlux_eq_smooth hc horient C₁ ρ hv₁ hv₂ v₁' v₂' hrep₁ hrep₂,
    surfaceDensityFlux_eq_smooth hc horient C₂ ρ hv₂ hv₁ v₂' v₁' hrep₂ hrep₁,
    smoothSurfaceDensityFlux_eq_boundaryPairing hc horient C₁ hC₁ ρ hρ hv₁ hv₂ hdiv₁,
    smoothSurfaceDensityFlux_eq_boundaryPairing hc horient C₂ hC₂ ρ hρ hv₂ hv₁ hdiv₂] at h
  exact neg_inj.mp h

end DN

end PLaplaceGenus

#print axioms PLaplaceGenus.weakDN_flux_symm
#print axioms PLaplaceGenus.boundaryCurrentPairing_symm
