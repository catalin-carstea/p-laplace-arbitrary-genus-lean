import SurfaceBoundaryCoverEquivalence
import SurfaceSmoothTraceValues

noncomputable section

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [Fintype ι] [Fintype κ]
    (c : ι ⊕ κ → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "d" => (fun i => c (Sum.inl i))
local notation "hd" => (fun i => hc (Sum.inl i))
local notation "ho" => (fun i j => horient (Sum.inl i) (Sum.inl j))
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient) hpTop
local notation "V₀" => SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily d hd ho) hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop
local notation "T₀" => surfaceBoundaryTraceL d hd ho hp hpTop

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The section on the original covering atlas has a unique compatible
extension to supplemental charts. If its original trace equals the trace
of a smooth function, the extension has that function's actual scalar
fractional trace on every larger-atlas chart. -/
theorem exists_surfaceSection_supplementWithSmoothTrace
    (hcover : (⋃ i, (d i).innerSource) = univ)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (u z : V₀) (hu : T₀ u = T₀ z)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[
      volume.restrict ((d i).domain : Set ChartPlane)] f ∘ (d i).coordinates.symm) :
    ∃! v : V, (∀ i, v.1 (Sum.inl i) = u.1 i) ∧
      ∀ j, ∀ᵐ y ∂volume.restrict (c j).innerBoundaryWindow,
        ((c j).chartFractionalTraceL hp hpTop (v.1 j)).1.1 y =
          f ((c j).chart.symm (surfaceBoundaryModelPoint y)) := by
  obtain ⟨E, D, hE, hD⟩ := exists_atlasSubcoverTraceEquiv c hc horient Sum.inl hp hpTop hcover
  obtain ⟨w, hw, _⟩ := existsUnique_smoothAtlasSection c hc horient hpTop hf
  obtain ⟨z₀, _, hzuniq⟩ := existsUnique_smoothAtlasSection d hd ho hpTop hf
  have hEz : E w = z := (hzuniq (E w) (fun i => by rw [hE]; exact hw (Sum.inl i))).trans
    (hzuniq z hz).symm
  let v := E.symm u
  have hEv : E v = u := E.apply_symm_apply u
  have hTw : T v = T w := D.injective (by rw [hD, hD, hEv, hEz, hu])
  refine ⟨v, ⟨fun i => (hE v i).symm.trans (congrArg (fun t : V₀ => t.1 i) hEv), ?_⟩, ?_⟩
  · intro j
    have hv := coe_surfaceBoundaryTraceL_ae c hc horient hp hpTop v j
    have hboundary := surfaceBoundaryTraceL_eq_boundary_value_of_continuous c hc horient hp hpTop
      w hf.continuous hw j
    rw [hTw] at hv
    exact hv.symm.trans hboundary
  · intro t ht
    apply E.injective
    rw [hEv]
    apply Subtype.ext
    funext i
    exact (hE t i).trans (ht.1 i)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSection_supplementWithSmoothTrace
