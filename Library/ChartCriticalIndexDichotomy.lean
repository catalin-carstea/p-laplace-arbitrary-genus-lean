import ChartDualGradientCriticalIndex
import Mathlib.Topology.Connected.Basic

open Filter Set TopologicalSpace Metric InnerProductSpace
open scoped Topology Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)

/-- On a connected open chart, an interior region with zero gradient
would force the gradient to vanish everywhere. Thus the nonflat local
index theorem gives an isolated negative index at every critical point
of a chart whose gradient is nonzero somewhere. -/
theorem chartCriticalIndex_dichotomy
    {U : Set E} (hU : IsOpen U) (hConn : IsPreconnected U) {v : E → ℝ}
    (hGrad : ContinuousOn (∇ v) U)
    (hIndex : ∀ x ∈ U, chartDifferential v x = 0 →
      (¬ ∀ᶠ y in 𝓝 x, chartDifferential v y = 0) → HasNegativeChartCriticalIndex U v x) :
    (∀ x ∈ U, chartDifferential v x = 0) ∨
      ∀ x ∈ U, chartDifferential v x = 0 → HasNegativeChartCriticalIndex U v x := by
  let Z := {x | chartDifferential v x = 0}
  let F := U ∩ interior Z
  have hF : IsOpen F := hU.inter isOpen_interior
  have hClosed : ∀ x ∈ U, x ∈ closure F → x ∈ F := by
    intro x hxU hxCl
    by_contra hxF
    have hxZ : chartDifferential v x = 0 := by
      by_contra hxN
      have hGx : ∇ v x ≠ 0 := (chartDifferential_zero_iff_gradient_zero v x).not.mp hxN
      let G := U ∩ (∇ v) ⁻¹' ({0} : Set E)ᶜ
      have hG : IsOpen G := hGrad.isOpen_inter_preimage hU isOpen_compl_singleton
      have hxG : x ∈ G := ⟨hxU, hGx⟩
      obtain ⟨y, hyG, hyF⟩ := mem_closure_iff_nhds.1 hxCl G (hG.mem_nhds hxG)
      have hy₀ := (chartDifferential_zero_iff_gradient_zero v y).1 (interior_subset hyF.2)
      exact hyG.2 hy₀
    have hxNF : ¬ ∀ᶠ y in 𝓝 x, chartDifferential v y = 0 :=
      fun h => hxF ⟨hxU, mem_interior_iff_mem_nhds.2 h⟩
    obtain ⟨m, hm, r, hr, _, hIso, _⟩ := hIndex x hxU hxZ hxNF
    obtain ⟨y, hy, hyF⟩ := mem_closure_iff_nhds.1 hxCl (ball x r) (ball_mem_nhds _ hr)
    have hyx := (hIso y (ball_subset_closedBall hy)).1 (interior_subset hyF.2)
    exact hxF (hyx ▸ hyF)
  have hCover : U ⊆ F ∪ (closure F)ᶜ := by
    intro x hx
    by_cases h : x ∈ closure F
    · exact Or.inl (hClosed x hx h)
    · exact Or.inr h
  obtain hFlat | hDisc := hConn.subset_or_subset hF isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.2 subset_closure) hCover
  · exact Or.inl (fun x hx => interior_subset (hFlat hx).2)
  · exact Or.inr (fun x hx hxZ => hIndex x hx hxZ fun h => hDisc hx
      (subset_closure (show x ∈ F from ⟨hx, mem_interior_iff_mem_nhds.2 h⟩)))

end PLaplaceGenus

#print axioms PLaplaceGenus.chartCriticalIndex_dichotomy
