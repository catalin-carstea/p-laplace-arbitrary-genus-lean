import Proof.FoundationSupplement.TauCeti.Analysis.Holder.Normed
import TauCeti.Topology.MetricSpace.Holder

noncomputable section

open Filter Set Metric TauCeti
open scoped NNReal Topology BoundedContinuousFunction

namespace PLaplaceGenus

/-- A uniform limit preserves a uniform Hölder bound, without requiring
convergence in the full Hölder norm. -/
theorem exists_holderSpace_of_uniformLimit
    {X V I : Type*} [MetricSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter I} [l.NeBot] {α K : ℝ≥0}
    (f : I → HolderSpace α X V) (g : X →ᵇ V)
    (hK : ∀ i, HolderWith K α (f i))
    (h : Tendsto (fun i => (f i).toBoundedContinuousFunction) l (𝓝 g)) :
    ∃ G : HolderSpace α X V, G.toBoundedContinuousFunction = g ∧ HolderWith K α G := by
  have hpt (x : X) : Tendsto (fun i => f i x) l (𝓝 (g x)) := by
    have he : Continuous (fun F : X →ᵇ V => F x) := (BoundedContinuousFunction.evalCLM ℝ x).continuous
    exact (he.tendsto g).comp h
  have hg : HolderWith K α g := by
    rw [← holderOnWith_univ, holderOnWith_iff_dist_le]
    intro x _ y _
    exact le_of_tendsto ((hpt x).dist (hpt y))
      (Eventually.of_forall fun i => (hK i).dist_le x y)
  let G : HolderSpace α X V := HolderSpace.ofBoundedContinuousFunction g ⟨K, hg⟩
  exact ⟨G, rfl, hg⟩

#print axioms exists_holderSpace_of_uniformLimit

end PLaplaceGenus
