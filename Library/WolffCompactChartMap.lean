import WolffH2ChartMap
import WolffSmoothChartExtension

noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A smooth coordinate change on a neighborhood of a compact patch can
be used by the global-function pullback interface on that patch. -/
theorem exists_H2ChartMap_of_locally_smooth
    {U V : Opens E} {K W : Set E} {g : E → E}
    (hK : IsCompact K) (hW : IsOpen W)
    (hUK : (U : Set E) ⊆ K) (hKW : K ⊆ W)
    (hg : ContDiffOn ℝ ∞ g W)
    (hInj : InjOn g U) (hMap : MapsTo g U V)
    (hDet : ∀ x ∈ K, (fderiv ℝ g x).det ≠ 0) :
    ∃ G : E → E, Nonempty (H2ChartMap U V G) ∧ EqOn G g K := by
  obtain ⟨G, hG, _, _, hNear⟩ :=
    exists_contDiff_compactSupport_eq_near_compact hK hW hKW hg
  have hEq : EqOn G g K := fun x hx => (hNear x hx).eq_of_nhds
  have hInj' : InjOn G U := by
    intro x hx y hy h
    apply hInj hx hy
    rw [← hEq (hUK hx), ← hEq (hUK hy)]
    exact h
  have hMap' : MapsTo G U V := by
    intro x hx
    rw [hEq (hUK hx)]
    exact hMap hx
  have hDet' (x : E) (hx : x ∈ K) : (fderiv ℝ G x).det ≠ 0 := by
    rw [(hNear x hx).fderiv_eq]
    exact hDet x hx
  exact ⟨G, H2ChartMap.nonempty_of_compact hK hUK hG hInj' hMap' hDet', hEq⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_H2ChartMap_of_locally_smooth
