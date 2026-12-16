import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Compactness.Lindelof

open MeasureTheory

namespace PLaplaceGenus

/-- Almost-everywhere equality on closed balls around each point of a set
implies almost-everywhere equality for the measure restricted to the set. -/
theorem ae_eq_restrict_of_locally_closedBall
    {s : Set ℝ} {μ : Measure ℝ} {f g : ℝ → ℝ}
    (h : ∀ y ∈ s, ∃ r > 0, f =ᵐ[μ.restrict (Metric.closedBall y r)] g) :
    f =ᵐ[μ.restrict s] g := by
  classical
  choose r hr heq using fun y : s => h y y.property
  have hcover : s ⊆ ⋃ y : s, Metric.ball (y : ℝ) (r y) := by
    intro y hy
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨t, ht, hsub⟩ :=
    (HereditarilyLindelofSpace.isLindelof s).elim_countable_subcover
      (fun y : s => Metric.ball (y : ℝ) (r y)) (fun _ => Metric.isOpen_ball) hcover
  have hsub' : s ⊆ ⋃ y ∈ t, Metric.closedBall (y : ℝ) (r y) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hsub hx)
    exact Set.mem_iUnion₂.2 ⟨y, hy, Metric.ball_subset_closedBall hxy⟩
  have hAE : f =ᵐ[μ.restrict (⋃ y ∈ t, Metric.closedBall (y : ℝ) (r y))] g :=
    (ae_eq_restrict_biUnion_iff _ ht f g).2 fun y _ => heq y
  exact hAE.filter_mono (ae_mono (Measure.restrict_mono_set μ hsub'))

end PLaplaceGenus
