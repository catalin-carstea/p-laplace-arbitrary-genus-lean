import BoundaryMeasuredActualFace
import SurfaceSmoothCollar

noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Bd M)]

/-- The physical face coordinates of a rectangle in the prescribed atlas. -/
structure SurfaceMeasuredFaceCoordinates (d : RelativelyCompactSurfaceChart M)
    (r : SurfaceBoundaryRectangle d) where
  window : Set (Bd M)
  open_window : IsOpen window
  read : ℝ → Bd M
  coordinate : Bd M → ℝ
  smooth_read : ContMDiffOn 𝓘(ℝ) (𝓡 1) ∞ read r.face
  continuous_coordinate : ContinuousOn coordinate window
  read_maps : MapsTo read r.face window
  coordinate_maps : MapsTo coordinate window r.face
  read_coordinate : LeftInvOn read coordinate window
  coordinate_read : LeftInvOn coordinate read r.face
  source_read : ∀ y ∈ r.face, (read y).val ∈ d.source
  chart_read : ∀ y ∈ r.face, chartProductCoordinates (d.coordinates (read y).val) = (0,y)
  coordinate_eq : coordinate = fun x => (chartProductCoordinates (d.coordinates x.val)).2
  window_eq : window = {x | x.val ∈ d.innerSource ∧ coordinate x ∈ r.face}

set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 240000 in
set_option backward.isDefEq.respectTransparency false in
/-- Produce the actual face section of the chart admitted by the chosen
Sobolev atlas. The collar is used to obtain smoothness in the intrinsic
boundary structure. Its choice does not change the chart-section values. -/
theorem exists_surfaceMeasuredFaceCoordinates
    (d : RelativelyCompactSurfaceChart M) (hd : d.chart ∈ atlas H M)
    (r : SurfaceBoundaryRectangle d) (hr : r.face ⊆ d.innerBoundaryWindow) :
    Nonempty (SurfaceMeasuredFaceCoordinates d r) := by
  let c := fun x : Bd M => (chartProductCoordinates (d.coordinates x.val)).2
  let U := {x : Bd M | x.val ∈ d.innerSource ∧ c x ∈ r.face}
  let q := fun y => d.chart.symm (surfaceBoundaryModelPoint y)
  have hTarget (y : ℝ) (hy : y ∈ r.face) : surfaceBoundaryModelPoint y ∈ d.chart.target := by
    obtain ⟨x, hx, hxy⟩ := hr hy
    rw [← hxy]
    exact d.chart.map_source (d.source_subset (d.innerSource_subset_source hx))
  have hInner (y : ℝ) (hy : y ∈ r.face) : q y ∈ d.innerSource := by
    obtain ⟨x, hx, hxy⟩ := hr hy
    change d.chart.symm (surfaceBoundaryModelPoint y) ∈ d.innerSource
    rw [← hxy, d.chart.left_inv (d.source_subset (d.innerSource_subset_source hx))]
    exact hx
  have hBoundary (y : ℝ) (hy : y ∈ r.face) : (HS).IsBoundaryPoint (q y) :=
    isBoundaryPoint_chart_symm_surfaceBoundaryModelPoint d hd (hr hy)
  have hqRead (y : ℝ) (hy : y ∈ r.face) : chartProductCoordinates (d.coordinates (q y)) = (0,y) := by
    have he : d.chart (q y) = surfaceBoundaryModelPoint y := d.chart.right_inv (hTarget y hy)
    have hcoord : d.coordinates (q y) = surfaceBoundaryLine y := congrArg Subtype.val he
    rw [hcoord]
    exact Prod.ext (surfaceBoundaryLine_normal y) (surfaceBoundaryLine_tangent y)
  have hC : ContinuousOn c (Subtype.val ⁻¹' d.innerSource) := by
    have hS := d.innerSource_subset_source.trans d.source_subset
    have hChart : ContinuousOn (d.chart ∘ (Subtype.val : Bd M → M))
        (Subtype.val ⁻¹' d.innerSource) := (d.chart.continuousOn.mono hS).comp
      continuous_subtype_val.continuousOn (fun _ hx => hx)
    exact continuous_snd.comp_continuousOn (chartProductCoordinates.continuous.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn hChart))
  have hU : IsOpen U := hC.isOpen_inter_preimage
    (d.isOpen_innerSource.preimage continuous_subtype_val) isOpen_Ioo
  let : IsManifold (𝓡 1) ∞ (Bd M) := isManifold_boundary M
  obtain ⟨_, ε, e, _, _, _, hε, hsrc, hT, hzero, _⟩ :=
    exists_surfaceSmoothCollar_withDefiningFunction (M := M)
  let read := fun y : ℝ => (e.symm (q y)).1
  have hRead (y : ℝ) (hy : y ∈ r.face) : (read y).val = q y := by
    let x : Bd M := ⟨q y, hBoundary y hy⟩
    have hxs : (x, 0) ∈ e.source := by
      rw [hsrc]
      exact ⟨mem_univ _, TauCeti.EuclideanHalfSpace.zero_mem_normalIio hε⟩
    change ((e.symm x.val).1).val = x.val
    have hInv := e.left_inv hxs
    have he : e.symm x.val = (x, 0) := by
      have hzero' : (e (x, 0) : M) = x.val := hzero x
      rw [← hzero']
      exact hInv
    rw [he]
  have hModel : ContMDiff 𝓘(ℝ) HS ∞ surfaceBoundaryModelPoint := by
    have hEq : surfaceBoundaryModelPoint = (HS).symm ∘ surfaceBoundaryLine := by
      funext y
      exact ((HS).left_inv (surfaceBoundaryModelPoint y)).symm
    rw [hEq, ← contMDiffOn_univ]
    exact (HS).contMDiffOn_symm.comp contDiff_surfaceBoundaryLine.contMDiff.contMDiffOn
      (fun y _ => ⟨surfaceBoundaryModelPoint y, rfl⟩)
  have hq : ContMDiffOn 𝓘(ℝ) HS ∞ q r.face :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hd)).comp
      hModel.contMDiffOn hTarget
  have hrSmooth : ContMDiffOn 𝓘(ℝ) (𝓡 1) ∞ read r.face :=
    (contMDiff_fst.comp_contMDiffOn e.symm.contMDiffOn).comp hq
      (fun y hy => hT (hBoundary y hy))
  refine ⟨⟨U, hU, read, c, hrSmooth, hC.mono (fun _ hx => hx.1), ?_, fun _ hx => hx.2,
    ?_, ?_, ?_, ?_, rfl, rfl⟩⟩
  · intro y hy
    exact ⟨by rw [hRead y hy]; exact hInner y hy,
      by change (chartProductCoordinates (d.coordinates (read y).val)).2 ∈ r.face
         rw [hRead y hy, hqRead y hy]; exact hy⟩
  · intro x hx
    apply Subtype.ext
    rw [hRead (c x) hx.2]
    have hxs := d.source_subset (d.innerSource_subset_source hx.1)
    have hn := (surfaceBoundaryPoint_iff_chart_zero hd hxs).1 x.property
    have hqeq : surfaceBoundaryModelPoint (c x) = d.chart x.val :=
      surfaceBoundaryModelPoint_tangent hn
    change d.chart.symm (surfaceBoundaryModelPoint (c x)) = x.val
    rw [hqeq, d.chart.left_inv hxs]
  · intro y hy
    change (chartProductCoordinates (d.coordinates (read y).val)).2 = y
    rw [hRead y hy, hqRead y hy]
  · intro y hy
    rw [hRead y hy]
    exact d.innerSource_subset_source (hInner y hy)
  · intro y hy
    rw [hRead y hy, hqRead y hy]

#print axioms exists_surfaceMeasuredFaceCoordinates

end PLaplaceGenus
