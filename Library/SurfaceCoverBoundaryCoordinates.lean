import SurfaceBoundaryCoverEquivalence

open MeasureTheory Set TauCeti
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι]
  (c : ι ⊕ ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "cl" => (fun i => c (Sum.inl i))
local notation "cr" => (fun i => c (Sum.inr i))
local notation "hcl" => (fun i => hc (Sum.inl i))
local notation "hcr" => (fun i => hc (Sum.inr i))
local notation "hl" => (fun i j => horient (Sum.inl i) (Sum.inl j))
local notation "hr" => (fun i j => horient (Sum.inr i) (Sum.inr j))
local notation "a" => toSobolevChartFamily c hc horient
local notation "al" => toSobolevChartFamily cl hcl hl
local notation "ar" => toSobolevChartFamily cr hcr hr
local notation "Tl" => surfaceBoundaryTraceL cl hcl hl hp hpTop
local notation "Tr" => surfaceBoundaryTraceL cr hcr hr hp hpTop

set_option maxHeartbeats 2500000 in
/-- Two restrictions of the same compatible section have identical scalar boundary
coordinates where the corresponding chart windows and transitions agree. -/
theorem ae_boundaryTraceCoordinates_of_commonSection
    (v : (a).compatibleSubmodule hpTop)
    (u : (al).compatibleSubmodule hpTop) (w : (ar).compatibleSubmodule hpTop)
    (i : ι) (hleft : v.1 (Sum.inl i) = u.1 i) (hright : v.1 (Sum.inr i) = w.1 i)
    (hwindow : (cr i).innerBoundaryWindow = (cl i).innerBoundaryWindow)
    (hoverlap : (cl i).innerBoundaryOverlap (cr i) = (cl i).innerBoundaryWindow)
    (htrans : EqOn (surfaceBoundaryTransition (cl i).chart (cr i).chart) id
      (cl i).innerBoundaryWindow) :
    (boundaryTraceCoordinatesL (p := p) cl hcl (Tl u) i : ℝ → ℝ) =ᵐ[
        volume.restrict (cl i).innerBoundaryWindow]
      (boundaryTraceCoordinatesL (p := p) cr hcr (Tr w) i : ℝ → ℝ) := by
  have h := atlasFractionalTraceL_compatible c hc horient hp hpTop v.1 v.2 (Sum.inl i) (Sum.inr i)
  rw [hoverlap] at h
  have hL := coe_surfaceBoundaryTraceL_ae cl hcl hl hp hpTop u i
  have hR := coe_surfaceBoundaryTraceL_ae cr hcr hr hp hpTop w i
  have hR' := ae_mono (Measure.restrict_mono_set volume hwindow.ge) hR
  have hmem := ae_restrict_mem (μ := volume) ((cl i).isOpen_innerBoundaryWindow.measurableSet)
  filter_upwards [hL, hR', h, hmem] with y hyL hyR hy hyS
  rw [hyL, hyR]
  change ((cl i).chartFractionalTraceL hp hpTop (v.1 (Sum.inl i))).1.1 y =
    ((cr i).chartFractionalTraceL hp hpTop (v.1 (Sum.inr i))).1.1
      (surfaceBoundaryTransition (cl i).chart (cr i).chart y) at hy
  rwa [hleft, hright, htrans hyS] at hy

set_option maxHeartbeats 3000000 in
/-- The cover trace equivalence preserves scalar boundary coordinates when the
corresponding windows agree and the cross transitions are the identity there. -/
theorem exists_atlasCoverTraceEquiv_preservingCoordinates [CompactSpace M]
    (hcoverL : (⋃ i, (cl i).innerSource) = univ)
    (hcoverR : (⋃ i, (cr i).innerSource) = univ)
    (hwindow : ∀ i, (cr i).innerBoundaryWindow = (cl i).innerBoundaryWindow)
    (hoverlap : ∀ i, (cl i).innerBoundaryOverlap (cr i) = (cl i).innerBoundaryWindow)
    (htrans : ∀ i, EqOn (surfaceBoundaryTransition (cl i).chart (cr i).chart) id
      (cl i).innerBoundaryWindow) :
    ∃ (E : (al).compatibleSubmodule hpTop ≃L[ℝ] (ar).compatibleSubmodule hpTop)
      (D : BoundaryTraceSpace (p := p) cl hcl ≃L[ℝ] BoundaryTraceSpace (p := p) cr hcr),
      (∀ u, D (Tl u) = Tr (E u)) ∧
      (∀ u : (al).compatibleSubmodule hpTop, ∃ v : (a).compatibleSubmodule hpTop,
        (∀ i, v.1 (Sum.inl i) = u.1 i) ∧ (∀ j, v.1 (Sum.inr j) = (E u).1 j)) ∧
      ∀ g i, (boundaryTraceCoordinatesL (p := p) cl hcl g i : ℝ → ℝ) =ᵐ[
          volume.restrict (cl i).innerBoundaryWindow]
        (boundaryTraceCoordinatesL (p := p) cr hcr (D g) i : ℝ → ℝ) := by
  obtain ⟨E, D, hD, hcommon⟩ :=
    exists_atlasCoverTraceEquiv c hc horient hp hpTop hcoverL hcoverR
  obtain ⟨R, hR⟩ := exists_surfaceBoundaryTrace_rightInverseL cl hcl hl hp hpTop hcoverL
  refine ⟨E, D, hD, hcommon, fun g i => ?_⟩
  obtain ⟨v, hleft, hright⟩ := hcommon (R g)
  have h := ae_boundaryTraceCoordinates_of_commonSection c hc horient hp hpTop
    v (R g) (E (R g)) i (hleft i) (hright i) (hwindow i) (hoverlap i) (htrans i)
  rw [← hD (R g), hR g] at h
  exact h

end PLaplaceGenus.RelativelyCompactSurfaceChart
