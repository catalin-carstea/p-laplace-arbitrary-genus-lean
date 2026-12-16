import BoundaryMeasuredGlobalRepresentation
import BoundaryMeasuredLocalizedTest

noncomputable section

open Filter Function MeasureTheory Set Metric TauCeti
open scoped ContDiff Manifold ENNReal Topology NNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)
private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Nonempty (Bd M)]
    [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "Test" => C^∞⟮𝓡 1, Bd M; 𝓘(ℝ), ℝ⟯
local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chart face and its smooth inverse determine its current and all
localized tests. The prescribed measure supplies the positive ratio. -/
noncomputable def measuredCurrentRectangle_of_face
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (u : V)
    (j : ι) (r : SurfaceBoundaryRectangle (c j))
    (v : ChartPlane → Covector)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = v q)
    (hvC : ContinuousOn v (c j).coordinateClosure)
    (μ : Measure (Bd M)) {U : Set (Bd M)} (hU : IsOpen U)
    (read : ℝ → Bd M) (inv : Bd M → ℝ)
    (hRead : ContMDiffOn 𝓘(ℝ) (𝓡 1) ∞ read r.face)
    (hInv : ContinuousOn inv U) (hMaps : MapsTo inv U r.face)
    (hLeft : LeftInvOn inv read r.face) (hRight : LeftInvOn read inv U)
    (hReadMaps : MapsTo read r.face U)
    (hSource : ∀ y ∈ r.face, (read y).val ∈ (c j).source)
    (hCoord : ∀ y ∈ r.face, chartProductCoordinates ((c j).coordinates (read y).val) = (0,y))
    (ratio : ℝ → ℝ≥0) (hRatio : Measurable ratio)
    (hRatioC : ContinuousOn (fun y => (ratio y : ℝ)) r.face)
    (hRatioPos : ∀ y ∈ r.face, 0 < (ratio y : ℝ))
    (hReadM : AEMeasurable read (((volume : Measure ℝ).restrict r.face).withDensity
      (fun y => (ratio y : ℝ≥0∞))))
    (hArea : Measure.map read (((volume : Measure ℝ).restrict r.face).withDensity
      (fun y => (ratio y : ℝ≥0∞))) = μ.restrict U) :
    MeasuredCurrentRectangle hc ho hpTop g σ u μ := by
  have hp' : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  have hJ : ContinuousOn (surfaceChartFluxVector p.toReal g σ j v) r.closedPositive := by
    let e := chartProductCoordinates.symm
    have he := r.inverse_maps_closedPositive_coordinateClosure
    have hf : ContinuousOn (fun q => fluxVector p.toReal (g.coeff j q) (v q))
        (c j).coordinateClosure :=
      continuousOn_fluxVector_of_gt_one hp' (g.continuousOn j) hvC (g.posDef j)
    have hj := hf.comp e.continuous.continuousOn he
    have hs := (hσ.comp_continuousOn (c j).continuousOn_coordinateClosure_inverse).comp
      e.continuous.continuousOn he
    exact (hs.mul ((continuous_apply (0 : Fin 2)).comp_continuousOn hj)).prodMk
      (hs.mul ((continuous_apply (1 : Fin 2)).comp_continuousOn hj))
  let f : ℝ → ℝ := fun y => -(surfaceChartFluxVector p.toReal g σ j v (0,y)).1
  have hf : ContinuousOn f r.face := by
    have he : MapsTo (fun y : ℝ => ((0 : ℝ), y)) r.face r.closedPositive :=
      fun _ hy => ⟨⟨le_rfl, r.R_pos.le⟩, Ioo_subset_Icc_self hy⟩
    exact (continuous_fst.comp_continuousOn (hJ.comp
      (continuous_const.prodMk continuous_id).continuousOn he)).neg
  let F : Bd M → ℝ := fun x => f (inv x) / (ratio (inv x) : ℝ)
  have hF : ContinuousOn F U := (hf.comp hInv hMaps).div (hRatioC.comp hInv hMaps)
    (fun x hx => (hRatioPos (inv x) (hMaps hx)).ne')
  have hFread : ∀ y ∈ r.face, (ratio y : ℝ) * F (read y) = f y := by
    intro y hy
    dsimp [F]
    rw [hLeft hy]
    field_simp [(hRatioPos y hy).ne']
  exact ⟨j, r, U, hU, v, hv, hJ, read, hReadMaps, ratio, hRatio, hReadM, hArea,
    F, hF, hFread, fun k hk => exists_surfaceRectangleTest_of_intrinsic_face hc r read inv
      hRead hInv hMaps hLeft hRight hSource hCoord k hk⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.measuredCurrentRectangle_of_face
