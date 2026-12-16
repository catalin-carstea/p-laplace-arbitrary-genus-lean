import SurfaceLinearResponseTransport
import SurfaceLinearBoundaryResponse
import SurfaceCoordinateClosure
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

open Function Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [PreconnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N] [Fintype ι]
    (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N) (c : ι → RelativelyCompactSurfaceChart N)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) N)
    (hd : ∀ i, ((c i).pullbackChart e.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (ho' : ∀ i j, ∀ q ∈ (((c i).pullbackChart e.toHomeomorph).coordinateChange
      ((c j).pullbackChart e.toHomeomorph)).source,
      0 < (fderivWithin ℝ (((c i).pullbackChart e.toHomeomorph).coordinateChange
        ((c j).pullbackChart e.toHomeomorph)) (((c i).pullbackChart e.toHomeomorph).coordinateChange
        ((c j).pullbackChart e.toHomeomorph)).source q).det)

local notation "d" => (fun i => pullbackChart (c i) (Diffeomorph.toHomeomorph e))
local notation "a" => toSobolevChartFamily c hc ho
local notation "b" => toSobolevChartFamily d hd ho'
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top
local notation "W" => SobolevChartFamily.compatibleSubmodule (p := 2) b two_ne_top
local notation "T" => surfaceBoundaryTraceL c hc ho one_lt_two two_ne_top
local notation "S" => surfaceBoundaryTraceL d hd ho' one_lt_two two_ne_top

set_option maxHeartbeats 6600000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact pullback of a positive conductivity and matching true
quadratic traces identify the two entire continuous weak potentials. -/
theorem surfaceDensity_pullback_continuousBackground_eq
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (g' : SurfaceMetricInCharts d)
    (C : SurfaceConductivityDensity c) (C' : SurfaceConductivityDensity d)
    (hC : ∀ i q, q ∈ (c i).domain → C'.coeff i q = C.coeff i q)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (u' : W) {F : N → ℝ} {F' : M → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (hu : ∀ i, (W1p.value (u.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F ∘ (c i).coordinates.symm)
    (hu' : ∀ i, (W1p.value (u'.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F' ∘ (d i).coordinates.symm)
    (htrace : ∀ i, (boundaryTraceCoordinatesL (p := 2) d hd (S u') i : ℝ → ℝ)
      =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := 2) c hc (T u) i : ℝ → ℝ))
    (hw : ∀ w : V, T w = 0 → surfaceDensityFlux hc ho C ρ u.1 w.1 = 0)
    (hw' : ∀ w : W, S w = 0 → surfaceDensityFlux hd ho' C' (ρ.pullbackSurface e) u'.1 w.1 = 0) :
    F' = F ∘ e := by
  have hI : e.toHomeomorph ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M :=
    e.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hcover' := pullbackChart_innerSource_cover c e.toHomeomorph hcover
  let E := pullbackChartSobolevEquiv e.toHomeomorph c hc hd ho ho' two_ne_top hI
  obtain ⟨D, hD, hread⟩ := exists_pullbackChartTraceEquiv e.toHomeomorph c hc hd ho ho'
    two_ne_top one_lt_two hI hcover hcover'
  have htrace' : S u' = D (T u) := by
    apply boundaryTraceCoordinatesL_injective (p := 2) d hd
    funext i
    apply Lp.ext
    simpa only [pullbackChart_innerBoundaryWindow] using (htrace i).trans (hread (T u) i).symm
  let ρ' := ρ.pullbackSurface e
  have hρ' : ρ'.IsSubordinate (fun i => (d i).source) := by
    simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using ρ.pullbackSurface_isSubordinate e hρ
  obtain ⟨H, _, _, _, _, huniq⟩ :=
    exists_surfaceDensity_linearBoundaryResponse hd ho' C' g' hcover' root hroot ρ' hρ'
  have hpair (v w : V) : surfaceDensityFlux hc ho C ρ v.1 w.1 =
      surfaceDensityFlux hd ho' C' ρ' (E v).1 (E w).1 := by
    unfold surfaceDensityFlux
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with q hq
    change ρ i ((c i).coordinates.symm q) *
      (WithLp.ofLp (W1p.gradient (w.1 i) q) ⬝ᵥ C.coeff i q *ᵥ
        WithLp.ofLp (W1p.gradient (v.1 i) q)) =
      ρ' i ((d i).coordinates.symm q) *
      (WithLp.ofLp (W1p.gradient (w.1 i) q) ⬝ᵥ C'.coeff i q *ᵥ
        WithLp.ofLp (W1p.gradient (v.1 i) q))
    rw [hC i q hq]
    simp only [ρ', SmoothPartitionOfUnity.pullbackSurface_apply, pullbackChart_coordinates_symm_apply]
    change _ = ρ i (e.toHomeomorph (e.toHomeomorph.symm ((c i).coordinates.symm q))) * _
    rw [e.toHomeomorph.apply_symm_apply]
  have hEweak (w' : W) (hw0 : S w' = 0) : surfaceDensityFlux hd ho' C' ρ' (E u).1 w'.1 = 0 := by
    obtain ⟨w, rfl⟩ := E.surjective w'
    have hzero : T w = 0 := D.injective ((hD w).trans (hw0.trans D.map_zero.symm))
    exact (hpair u w).symm.trans (hw w hzero)
  have hUE : u' = E u :=
    (huniq (D (T u)) u' htrace' hw').trans ((huniq (D (T u)) (E u) (hD u).symm hEweak).symm)
  have hpull (i : ι) : F' ∘ e.symm ∘ (c i).coordinates.symm
      =ᵐ[volume.restrict (c i).domain] F ∘ (c i).coordinates.symm := by
    have huE := hu' i
    rw [hUE] at huE
    change (W1p.value (u.1 i) : ChartPlane → ℝ)
      =ᵐ[volume.restrict (c i).domain] F' ∘ e.symm ∘ (c i).coordinates.symm at huE
    exact huE.symm.trans (hu i)
  have hclosed (i : ι) : EqOn (F' ∘ e.symm ∘ (c i).coordinates.symm)
      (F ∘ (c i).coordinates.symm) (c i).coordinateClosure := by
    have hA := (hF'.comp e.symm.continuous).comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
    have hB := hF.comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
    have hsub := (c i).domain_subset_coordinateClosure (hc i)
    have hreads := Measure.eqOn_open_of_ae_eq (hpull i) (c i).domain.isOpen (hA.mono hsub) (hB.mono hsub)
    exact hreads.of_subset_closure (fun q hq => hA q hq) (fun q hq => hB q hq)
      hsub (by rw [(c i).coordinateClosure_eq_closure_domain (hc i)])
  funext x
  have hx : e x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; exact mem_univ _
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have hxs := (c i).innerSource_subset_source hi
  have hx' : e x ∈ (c i).coordinates.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hxs
  have heq := hclosed i ⟨e x, subset_closure hxs, rfl⟩
  simpa only [Function.comp_apply, (c i).coordinates.left_inv hx', e.symm_apply_apply] using heq

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDensity_pullback_continuousBackground_eq
