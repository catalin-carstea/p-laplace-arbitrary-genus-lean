import WolffSmoothChartExtension

noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

/-- If a smooth function vanishes off a closed set within its open
window, its literal zero extension is smooth and has the same support
bound. -/
theorem contDiff_indicator_of_closed_support
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K ⊆ U) {g : E → F} (hg : ContDiffOn ℝ ∞ g U)
    (hzero : ∀ x ∈ U, x ∉ K → g x = 0) :
    ContDiff ℝ ∞ (U.indicator g) ∧ tsupport (U.indicator g) ⊆ K := by
  have hOff (x : E) (hx : x ∉ K) : U.indicator g x = 0 := by
    classical
    by_cases h : x ∈ U
    · rw [indicator_of_mem h, hzero x h hx]
    · exact indicator_of_notMem h g
  refine ⟨contDiff_iff_contDiffAt.2 (fun x => ?_), ?_⟩
  · classical
    by_cases hx : x ∈ U
    · have hn : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
      exact (hg.contDiffAt hn).congr_of_eventuallyEq
        (hn.mono fun y hy => indicator_of_mem hy g)
    · have hxK : x ∉ K := fun h => hx (hKU h)
      have hn : ∀ᶠ y in 𝓝 x, y ∈ Kᶜ := hK.isOpen_compl.mem_nhds hxK
      exact contDiffAt_const.congr_of_eventuallyEq (hn.mono hOff)
  · apply closure_minimal _ hK
    intro x hx
    by_contra h
    exact hx (hOff x h)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contDiff_indicator_of_closed_support
