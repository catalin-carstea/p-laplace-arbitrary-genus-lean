import WolffFaaDiBrunoPrincipalPartition

noncomputable section

open Finset Function
open scoped ContDiff BigOperators

namespace PLaplaceGenus.Wolff

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The top derivative of the inside map occurs exactly once, multiplied
by the first derivative of the outside map. All the other terms involve
only derivatives of the inside map of order below k. -/
theorem iteratedFDeriv_comp_apply_split {k : ℕ} (hk : 0 < k)
    {a : D → E} {F₀ : E → F} {x : D}
    (ha : ContDiffAt ℝ (k : ℕ∞ω) a x) (hF : ContDiffAt ℝ (k : ℕ∞ω) F₀ (a x))
    (v : Fin k → D) :
    iteratedFDeriv ℝ k (F₀ ∘ a) x v =
      fderiv ℝ F₀ (a x) (iteratedFDeriv ℝ k a x v) +
      ∑ c ∈ Finset.univ.erase (singleBlockPartition k hk),
        iteratedFDeriv ℝ c.length F₀ (a x)
          (fun i => iteratedFDeriv ℝ (c.partSize i) a x (v ∘ c.emb i)) := by
  classical
  rw [iteratedFDeriv_comp hF ha (by simp), FormalMultilinearSeries.taylorComp]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (singleBlockPartition k hk))]
  simp only [add_apply, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  rw [add_comm]
  congr 1
  change iteratedFDeriv ℝ 1 F₀ (a x) (fun _ => iteratedFDeriv ℝ k a x v) = _
  rw [iteratedFDeriv_one_apply]

#print axioms iteratedFDeriv_comp_apply_split
end PLaplaceGenus.Wolff
