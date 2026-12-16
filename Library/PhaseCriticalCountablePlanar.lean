import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Bases
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Countable critical set of a holomorphic function in the plane
-/

namespace PLaplaceGenus

open Set Filter Topology

/-- A subset of `ℂ` all of whose points are isolated in it is countable. -/
theorem countable_of_isolated_complex (S : Set ℂ)
    (h : ∀ z ∈ S, ∃ ε > 0, ∀ w ∈ S, dist w z < ε → w = z) : S.Countable := by
  have : DiscreteTopology S := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨z, hz⟩
    obtain ⟨ε, hε, hε'⟩ := h z hz
    rw [isOpen_induced_iff]
    refine ⟨Metric.ball z ε, Metric.isOpen_ball, ?_⟩
    ext ⟨w, hw⟩
    simp only [mem_preimage, Metric.mem_ball, mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨hε' w hw, fun e => by subst e; simpa using hε⟩
  exact (countable_coe_iff).1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

/-- The zeros of the derivative of a function holomorphic on an open set, which does not vanish
identically near any point of the set, form a countable set. -/
theorem countable_deriv_zero_of_not_eventually {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U)
    (hne : ∀ z ∈ U, ¬ ∀ᶠ w in 𝓝 z, deriv g w = 0) :
    {z ∈ U | deriv g z = 0}.Countable := by
  apply countable_of_isolated_complex
  rintro z ⟨hzU, hz0⟩
  have hga : AnalyticAt ℂ g z := hg.analyticOnNhd hU z hzU
  have hd : AnalyticAt ℂ (deriv g) z := hga.deriv
  have hev := hd.eventually_eq_zero_or_eventually_ne_zero
  rcases hev with h | h
  · exact absurd h (hne z hzU)
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
    refine ⟨ε, hε, fun w hw hd => ?_⟩
    by_contra hwz
    exact hball hd (hwz) hw.2

end PLaplaceGenus

#print axioms PLaplaceGenus.countable_deriv_zero_of_not_eventually
