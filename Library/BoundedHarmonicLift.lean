import Mathlib.Analysis.Normed.Operator.Banach

namespace PLaplaceGenus

/-- Unique harmonic extension for each trace gives a bounded linear harmonic lift under
separate continuity of the weak form. Continuity in the first slot is only needed for
test vectors of zero trace. -/
theorem exists_bounded_harmonic_lift
    {V X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : V →L[ℝ] X) (B : V →ₗ[ℝ] V →L[ℝ] ℝ)
    (hB : ∀ w : T.ker, Continuous (fun u : V => B u w))
    (hsol : ∀ f : X, ∃! u : V, T u = f ∧ ∀ w : T.ker, B u w = 0) :
    ∃ H : X →L[ℝ] V, ∀ f : X, T (H f) = f ∧ ∀ w : T.ker, B (H f) w = 0 := by
  let eval (w : T.ker) : V →L[ℝ] ℝ :=
    ⟨{ toFun := fun u => B u w
       map_add' := fun u v => by simp
       map_smul' := fun r u => by simp }, hB w⟩
  let S : Submodule ℝ V := ⨅ w : T.ker, (eval w).ker
  have hS (u : V) : u ∈ S ↔ ∀ w : T.ker, B u w = 0 := by
    simp only [S, Submodule.mem_iInf]
    rfl
  have hclosed : IsClosed (S : Set V) := by
    rw [show (S : Set V) = ⋂ w : T.ker, ((eval w).ker : Set V) by
      ext u
      exact (Submodule.mem_iInf _).trans Set.mem_iInter.symm]
    exact isClosed_iInter fun w => (eval w).isClosed_ker
  let : CompleteSpace S := hclosed.completeSpace_coe
  let trace : S →L[ℝ] X := T.comp S.subtypeL
  have trace_apply (u : S) : trace u = T u := rfl
  have hinj : Function.Injective trace := by
    intro u v huv
    obtain ⟨a, _, ha⟩ := hsol (trace u)
    apply Subtype.ext
    exact (ha u ⟨(trace_apply u).symm, (hS u).mp u.property⟩).trans
      (ha v ⟨(trace_apply v).symm.trans huv.symm, (hS v).mp v.property⟩).symm
  have hsurj : Function.Surjective trace := by
    intro f
    obtain ⟨u, ⟨hu, hweak⟩, _⟩ := hsol f
    exact ⟨⟨u, (hS u).mpr hweak⟩, hu⟩
  let e : S ≃L[ℝ] X :=
    (LinearEquiv.ofBijective trace.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquivOfContinuous
      trace.continuous
  refine ⟨S.subtypeL.comp e.symm.toContinuousLinearMap, fun f => ⟨?_, ?_⟩⟩
  · exact e.apply_symm_apply f
  · exact (hS _).mp (e.symm f).property

/-- The bounded boundary response can be evaluated against any lift of the test trace. -/
theorem exists_bounded_harmonic_boundary_response
    {V X : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : V →L[ℝ] X) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsol : ∀ f : X, ∃! u : V, T u = f ∧ ∀ w : T.ker, B u w = 0) :
    ∃ (H : X →L[ℝ] V) (Λ : X →L[ℝ] X →L[ℝ] ℝ),
      (∀ f : X, T (H f) = f ∧ ∀ w : T.ker, B (H f) w = 0) ∧
      ∀ (f : X) (v : V), Λ f (T v) = B (H f) v := by
  obtain ⟨H, hH⟩ := exists_bounded_harmonic_lift T B.toLinearMap
    (fun w => (B.flip w).continuous) hsol
  let precomp : (V →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ X V ℝ).flip H
  refine ⟨H, precomp.comp (B.comp H), hH, ?_⟩
  intro f v
  let w : T.ker := ⟨v - H (T v), by
    change T (v - H (T v)) = 0
    rw [map_sub, (hH (T v)).1, sub_self]⟩
  have hw := (hH f).2 w
  change B (H f) (v - H (T v)) = 0 at hw
  rw [map_sub, sub_eq_zero] at hw
  exact hw.symm

end PLaplaceGenus
