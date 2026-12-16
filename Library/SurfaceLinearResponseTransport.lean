import SurfaceBoundaryFixingCurrent
import SurfaceQuadraticDensity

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

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- A pullback of a conductivity density preserves the quadratic current
pairing under the induced Sobolev and boundary identifications. Its coordinate hypothesis
expresses equality of matching density matrices in the transported charts. -/
theorem exists_surfaceDensityPullbackEquivs
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (C : SurfaceConductivityDensity c) (C' : SurfaceConductivityDensity d)
    (hC : ∀ i q, q ∈ (c i).domain → C'.coeff i q = C.coeff i q)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ) :
    ∃ (E : V ≃L[ℝ] W) (D : X ≃L[ℝ] Y),
      (∀ u, D (T u) = S (E u)) ∧
      (∀ f i, (boundaryTraceCoordinatesL (p := 2) d hd (D f) i : ℝ → ℝ)
        =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := 2) c hc f i : ℝ → ℝ)) ∧
      (∀ (u : V) (i : ι), W1p.gradient ((E u).1 i) = W1p.gradient (u.1 i)) ∧
      ∀ (u w : V), surfaceDensityFlux hc horient C ρ u.1 w.1 =
        surfaceDensityFlux hd horient' C' (ρ.pullbackSurface e) (E u).1 (E w).1 := by
  have hI : e.toHomeomorph ⁻¹' (𝓡∂ 2).interior N = (𝓡∂ 2).interior M :=
    e.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
  have hinner' := pullbackChart_innerSource_cover c e.toHomeomorph hinner
  let E := pullbackChartSobolevEquiv e.toHomeomorph c hc hd horient horient' two_ne_top hI
  obtain ⟨D, hD, hcoord⟩ := exists_pullbackChartTraceEquiv e.toHomeomorph c hc hd horient horient'
    two_ne_top one_lt_two hI hinner hinner'
  let F (u w : V) := surfaceDensityFlux hc horient C ρ u.1 w.1
  let G (u w : W) := surfaceDensityFlux hd horient' C' (ρ.pullbackSurface e) u.1 w.1
  have hflux (u w : V) : F u w = G (E u) (E w) := by
    unfold F G surfaceDensityFlux
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ChartPlane)) (c i).domain.isOpen.measurableSet]
      with q hq
    change ρ i ((c i).coordinates.symm q) *
      (WithLp.ofLp (W1p.gradient (w.1 i) q) ⬝ᵥ C.coeff i q *ᵥ
        WithLp.ofLp (W1p.gradient (u.1 i) q)) =
      ρ.pullbackSurface e i ((d i).coordinates.symm q) *
      (WithLp.ofLp (W1p.gradient (w.1 i) q) ⬝ᵥ C'.coeff i q *ᵥ
        WithLp.ofLp (W1p.gradient (u.1 i) q))
    rw [hC i q hq]
    simp only [SmoothPartitionOfUnity.pullbackSurface_apply, pullbackChart_coordinates_symm_apply]
    change _ = ρ i (e.toHomeomorph (e.toHomeomorph.symm ((c i).coordinates.symm q))) * _
    rw [e.toHomeomorph.apply_symm_apply]
  exact ⟨E, D, hD, hcoord, fun _ _ => rfl, hflux⟩

set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- Pulling back a conductivity density preserves the quadratic current
graph under the induced boundary identification. -/
theorem surfaceDensityCurrentGraph_iff_of_pullback
    (hinner : (⋃ i, (c i).innerSource) = univ)
    (C : SurfaceConductivityDensity c) (C' : SurfaceConductivityDensity d)
    (hC : ∀ i q, q ∈ (c i).domain → C'.coeff i q = C.coeff i q)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) N univ) :
    ∃ D : X ≃L[ℝ] Y,
      (∀ f i, (boundaryTraceCoordinatesL (p := 2) d hd (D f) i : ℝ → ℝ)
        =ᵐ[volume.restrict (c i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := 2) c hc f i : ℝ → ℝ)) ∧
      ∀ (f : X) (Λ : X →L[ℝ] ℝ),
        IntrinsicCurrentGraph T (fun u w : V => surfaceDensityFlux hc horient C ρ u.1 w.1) f Λ ↔
        IntrinsicCurrentGraph S (fun u w : W =>
          surfaceDensityFlux hd horient' C' (ρ.pullbackSurface e) u.1 w.1)
          (D f) (Λ.comp D.symm.toContinuousLinearMap) := by
  obtain ⟨E, D, hD, hcoord, _, hflux⟩ :=
    exists_surfaceDensityPullbackEquivs e c hc hd horient horient' hinner C C' hC ρ
  let F (u w : V) := surfaceDensityFlux hc horient C ρ u.1 w.1
  let G (u w : W) := surfaceDensityFlux hd horient' C' (ρ.pullbackSurface e) u.1 w.1
  refine ⟨D, hcoord, fun f Λ => ?_⟩
  have h (u : V) := @boundaryCurrent_witness_iff_of_equiv ↥V ↥W X Y
    (V).addCommGroup (V).module inferInstance (W).addCommGroup (W).module inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    E D T S F G hD hflux f u Λ
  change (∃ u : V, _) ↔ ∃ w : W, _
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨E u, (h u).mp hu⟩
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := E.surjective w
    exact ⟨u, (h u).mpr hw⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDensityCurrentGraph_iff_of_pullback
#print axioms PLaplaceGenus.exists_surfaceDensityPullbackEquivs
