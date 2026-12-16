import SurfaceLinearResponseTransport
import SurfaceLinearBoundaryResponse
import SurfaceLinearizedMetric
import Mathlib.MeasureTheory.Measure.OpenPos

open Function Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

private instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by simp

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N] [Fintype ι]
    (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ N) (c : ι → RelativelyCompactSurfaceChart N)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) N)
    (hd : ∀ i, ((c i).pullbackChart e.toHomeomorph).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (horient' : ∀ i j, ∀ q ∈ (((c i).pullbackChart e.toHomeomorph).coordinateChange
      ((c j).pullbackChart e.toHomeomorph)).source,
      0 < (fderivWithin ℝ (((c i).pullbackChart e.toHomeomorph).coordinateChange
        ((c j).pullbackChart e.toHomeomorph)) (((c i).pullbackChart e.toHomeomorph).coordinateChange
        ((c j).pullbackChart e.toHomeomorph)).source q).det)

local notation "d" => (fun i => pullbackChart (c i) (Diffeomorph.toHomeomorph e))
local notation "a" => toSobolevChartFamily c hc horient
local notation "b" => toSobolevChartFamily d hd horient'
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top
local notation "W" => SobolevChartFamily.compatibleSubmodule (p := 2) b two_ne_top
local notation "X" => BoundaryTraceSpace (p := 2) c hc
local notation "Y" => BoundaryTraceSpace (p := 2) d hd
local notation "T" => surfaceBoundaryTraceL c hc horient one_lt_two two_ne_top
local notation "S" => surfaceBoundaryTraceL d hd horient' one_lt_two two_ne_top

variable [PreconnectedSpace M]

set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identical pulled-back linearized densities and boundary traces identify
the two noncritical backgrounds before pointwise metric reconstruction. -/
theorem surfaceMetric_eq_on_transportedCharts
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2)
    (g : SurfaceMetricInCharts c) (g' : SurfaceMetricInCharts d)
    (v : NoncriticalCovectors c) (v' : NoncriticalCovectors d)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (u' : W)
    (hgrad : ∀ i, (fun q => WithLp.ofLp (W1p.gradient (u.1 i) q))
      =ᵐ[volume.restrict (c i).domain] v.value i)
    (hgrad' : ∀ i, (fun q => WithLp.ofLp (W1p.gradient (u'.1 i) q))
      =ᵐ[volume.restrict (c i).domain] v'.value i)
    (htrace : ∀ i, (boundaryTraceCoordinatesL (p := 2) d hd (S u') i : ℝ → ℝ)
      =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := 2) c hc (T u) i : ℝ → ℝ)) :
    let C := SurfaceConductivityDensity.linearized hc horient hp g (fun _ => 1)
      continuous_const (fun _ => zero_lt_one) v
    let C' := SurfaceConductivityDensity.linearized hd horient' hp g' (fun _ => 1)
      continuous_const (fun _ => zero_lt_one) v'
    (∀ i q, q ∈ (c i).domain → C'.coeff i q = C.coeff i q) →
    (∀ w : V, T w = 0 → surfaceDensityFlux hc horient C ρ u.1 w.1 = 0) →
    (∀ w : W, S w = 0 → surfaceDensityFlux hd horient' C' (ρ.pullbackSurface e) u'.1 w.1 = 0) →
    ∀ i q, q ∈ (c i).domain → g'.coeff i q = g.coeff i q := by
  intro C C' hC hw hw'
  obtain ⟨E, D, hcomm, hread, hEgrad, hpair⟩ :=
    exists_surfaceDensityPullbackEquivs e c hc hd horient horient' hinner C C' hC ρ
  have htrace' : S u' = D (T u) := by
    apply boundaryTraceCoordinatesL_injective (p := 2) d hd
    funext i
    apply Lp.ext
    simpa only [pullbackChart_innerBoundaryWindow] using (htrace i).trans (hread (T u) i).symm
  have hinner' := pullbackChart_innerSource_cover c e.toHomeomorph hinner
  let ρ' := ρ.pullbackSurface e
  have hρ' : ρ'.IsSubordinate (fun i => (d i).source) := by
    simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using ρ.pullbackSurface_isSubordinate e hρ
  obtain ⟨H, _, _, _, _, huniq⟩ :=
    exists_surfaceDensity_linearBoundaryResponse hd horient' C' g' hinner' root hroot ρ' hρ'
  have hEweak (w' : W) (hw0 : S w' = 0) : surfaceDensityFlux hd horient' C' ρ' (E u).1 w'.1 = 0 := by
    obtain ⟨w, rfl⟩ := E.surjective w'
    have hzero : T w = 0 := D.injective ((hcomm w).trans (hw0.trans D.map_zero.symm))
    exact (hpair u w).symm.trans (hw w hzero)
  have hu' : u' = E u :=
    (huniq (D (T u)) u' htrace' hw').trans ((huniq (D (T u)) (E u) (hcomm u).symm hEweak).symm)
  intro i q hq
  have hci := (c i).domain_subset_coordinateClosure (hc i) hq
  have hdi := (d i).domain_subset_coordinateClosure (hd i) hq
  have hav : v.value i =ᵐ[volume.restrict (c i).domain] v'.value i := by
    refine (hgrad i).symm.trans ?_
    simpa only [hu', hEgrad] using hgrad' i
  have hval := Measure.eqOn_open_of_ae_eq hav (c i).domain.isOpen
    ((v.continuousOn i).mono ((c i).domain_subset_coordinateClosure (hc i)))
    ((v'.continuousOn i).mono ((d i).domain_subset_coordinateClosure (hd i))) hq
  have hcond := hC i q hq
  change (1 : ℝ) • conductivity p (g'.coeff i q) (v'.value i q) =
    (1 : ℝ) • conductivity p (g.coeff i q) (v.value i q) at hcond
  rw [one_smul, one_smul, hval] at hcond
  have hr := (pointwise_reconstruction hp hp₂ (g.posDef i q hci) (v.ne_zero i q hci)).2.2
  have hr' := (pointwise_reconstruction hp hp₂ (g'.posDef i q hdi) (v'.ne_zero i q hdi)).2.2
  rw [hval, ← hcond] at hr
  exact hr'.symm.trans hr

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMetric_eq_on_transportedCharts
