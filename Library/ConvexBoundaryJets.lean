import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology

noncomputable section

open Filter Metric Set Asymptotics
open scoped NNReal Topology

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous field of derivatives on the closure of a convex set gives
the one-sided derivative at every boundary point, if it gives the
ordinary derivative on the original set. -/
theorem hasFDerivWithinAt_closure_of_convex
    {s : Set E} (hs : Convex ℝ s) {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure s)) (hD : ContinuousOn D (closure s))
    (hDeriv : ∀ x ∈ s, HasFDerivAt f (D x) x) {x : E} (hx : x ∈ closure s) :
    HasFDerivWithinAt f (D x) (closure s) x := by
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨r, hr, hsmall⟩ := (Metric.continuousWithinAt_iff.1 (hD x hx)) ε hε
  let U := s ∩ ball x r
  let F' (y : E) := f y - D x y
  have hUc : closure U ⊆ closure s := closure_mono inter_subset_left
  have hDsmall (y : E) (hy : y ∈ U) : ‖(D y - D x)‖₊ ≤ (⟨ε, hε.le⟩ : ℝ≥0) := by
    exact_mod_cast (by
      rw [← dist_eq_norm]
      exact (hsmall (subset_closure hy.1) hy.2).le : ‖D y - D x‖ ≤ ε)
  have hLip : LipschitzOnWith (⟨ε, hε.le⟩ : ℝ≥0) F' U :=
    (hs.inter (convex_ball _ _)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun y => D y - D x)
      (fun y hy => ((hDeriv y hy.1).sub (D x).hasFDerivAt).hasFDerivWithinAt)
      hDsmall
  have hFcont : ContinuousOn F' (closure U) :=
    (hf.mono hUc).sub (D x).continuous.continuousOn
  have hLipc := hLip.closure hFcont
  have hxc : x ∈ closure U := isOpen_ball.closure_inter ⟨hx, mem_ball_self hr⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy hyball
  have hyc : y ∈ closure U := isOpen_ball.closure_inter ⟨hy, hyball⟩
  have hh := hLipc.dist_le_mul y hyc x hxc
  rw [dist_eq_norm, dist_eq_norm] at hh
  have hEq : f y - f x - D x (y - x) = F' y - F' x := by
    simp only [F', map_sub]
    abel
  rw [hEq]
  exact hh

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFDerivWithinAt_closure_of_convex
