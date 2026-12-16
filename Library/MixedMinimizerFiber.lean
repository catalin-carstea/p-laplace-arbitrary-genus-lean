import MixedMinimizer
import ReflexiveSubmodule

open NormedSpace
open scoped NNReal

namespace PLaplaceGenus

/-- A coercive gradient on the trace kernel gives a unique minimum of the
mixed energy in every trace fiber that has a lift. -/
theorem existsUnique_minimizer_mixed_gradient_on_fiber {V X E F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (href : Function.Surjective (inclusionInDoubleDual ℝ E))
    (T : V →L[ℝ] X) (f : X) (v₀ : V) (hv₀ : T v₀ = f)
    (A : V →L[ℝ] E) (B : V →L[ℝ] F)
    {C : ℝ≥0} (hA : ∀ z, T z = 0 → ‖z‖ ≤ (C : ℝ) * ‖A z‖)
    {r s : ℝ} (hr : 1 < r) (hs : 1 ≤ s) :
    let energy (v : V) := ‖A v‖ ^ r / r + ‖B v‖ ^ s / s
    ∃! v : V, T v = f ∧ ∀ w : V, T w = f → energy v ≤ energy w := by
  intro energy
  let Z := T.ker
  let : CompleteSpace Z := T.isClosed_ker.completeSpace_coe
  let A₀ := A.comp Z.subtypeL
  let B₀ := B.comp Z.subtypeL
  have hcoercive (z : Z) : ‖z‖ ≤ (C : ℝ) * ‖A₀ z‖ := hA z.1 z.2
  have hRefZ : Function.Surjective (inclusionInDoubleDual ℝ Z) :=
    surjective_inclusionInDoubleDual_of_norm_bound A₀ hcoercive href
  have htranslate (z : Z) : energy (v₀ + z.1) =
      ‖A v₀ + A₀ z‖ ^ r / r + ‖B v₀ + B₀ z‖ ^ s / s := by
    simp only [energy, map_add, A₀, B₀, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  obtain ⟨z, hz, hunique⟩ :=
    existsUnique_minimizer_mixed_gradient hRefZ A₀ B₀ (A v₀) (B v₀) hcoercive hr hs
  simp only [← htranslate] at hz hunique
  have hFiber (w : Z) : T (v₀ + w.1) = f := by
    rw [map_add, hv₀, show T w.1 = 0 from w.2, add_zero]
  have hDiff (v : V) (hv : T v = f) : v - v₀ ∈ Z := by
    change T (v - v₀) = 0
    rw [map_sub, hv, hv₀, sub_self]
  have htranslation (v : V) : v₀ + (v - v₀) = v := by
    rw [add_comm v₀, sub_add_cancel]
  refine ⟨v₀ + z.1, ⟨hFiber z, ?_⟩, ?_⟩
  · intro v hv
    exact (hz ⟨v - v₀, hDiff v hv⟩).trans_eq (congrArg energy (htranslation v))
  · intro v hv
    let w : Z := ⟨v - v₀, hDiff v hv.1⟩
    have hw : ∀ t : Z, energy (v₀ + w.1) ≤ energy (v₀ + t.1) := by
      change ∀ t : Z, energy (v₀ + (v - v₀)) ≤ energy (v₀ + t.1)
      rw [htranslation]
      exact fun t => hv.2 (v₀ + t.1) (hFiber t)
    exact (htranslation v).symm.trans (congrArg (fun t : Z => v₀ + t.1) (hunique w hw))

end PLaplaceGenus

#print axioms PLaplaceGenus.existsUnique_minimizer_mixed_gradient_on_fiber
