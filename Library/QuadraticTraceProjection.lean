module

public import QuadraticCosetProjection

open Set
open scoped InnerProductSpace

namespace PLaplaceGenus

/-- The closure of the image of a linear trace fiber has a canonical minimum
norm element. The orthogonal projection gives a quadratic function of the
trace and retains the affine identities against every competitor. -/
public theorem exists_quadraticTraceProjection
    {V X H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : V →L[ℝ] X) (R : X →L[ℝ] V) (hR : ∀ k, T (R k) = k) (G : V →L[ℝ] H) :
    ∃ (q : QuadraticForm ℝ X) (P : X →L[ℝ] H),
      (∀ k, q k = ‖P k‖ ^ 2) ∧
      (∀ k, P k ∈ closure (G '' {w | T w = k})) ∧
      (∀ k, IsGLB ((fun w => ‖G w‖ ^ 2) '' {w | T w = k}) (q k)) ∧
      (∀ w, ⟪P (T w), G w⟫_ℝ = q (T w)) := by
  let N : Submodule ℝ H := T.ker.map G.toLinearMap
  let : CompleteSpace N.topologicalClosure := N.isClosed_topologicalClosure.completeSpace_coe
  let L : X →L[ℝ] H := G.comp R
  let P : X →L[ℝ] H := (CosetProjection.select N.topologicalClosure).comp L
  let q : QuadraticForm ℝ X := CosetProjection.valueForm N.topologicalClosure L.toLinearMap
  have hval (k : X) : q k = ‖P k‖ ^ 2 := CosetProjection.valueForm_apply N.topologicalClosure L.toLinearMap k
  have hcoset (k : X) : G '' {w | T w = k} = (L k + ·) '' (N : Set H) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw₀ : w - R k ∈ T.ker := by
        change T (w - R k) = 0
        rw [map_sub, show T w = k from hw, hR, sub_self]
      refine ⟨G (w - R k), ⟨w - R k, hw₀, rfl⟩, ?_⟩
      change G (R k) + G (w - R k) = G w
      rw [map_sub, add_comm (G (R k)), sub_add_cancel]
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨R k + w, ?_, ?_⟩
      · change T (R k + w) = k
        rw [map_add, hR, show T w = 0 from hw, add_zero]
      · change G (R k + w) = G (R k) + G w
        rw [map_add]
  refine ⟨q, P, hval, ?_, ?_, ?_⟩
  · intro k
    have hP : P k - L k ∈ closure (N : Set H) :=
      CosetProjection.select_sub_mem N.topologicalClosure (L k)
    have hshift : L k + (P k - L k) ∈ closure ((L k + ·) '' (N : Set H)) :=
      image_closure_subset_closure_image (continuous_const.add continuous_id) ⟨_, hP, rfl⟩
    rwa [add_comm, sub_add_cancel, ← hcoset] at hshift
  · intro k
    rw [← image_image (fun v : H => ‖v‖ ^ 2) (⇑G) {w | T w = k}, hcoset,
      image_image, hval]
    exact CosetProjection.isGLB_square_of_closed_coset N (L k)
  · intro w
    let k := T w
    have hdiff : G w - L k ∈ N.topologicalClosure := by
      apply N.le_topologicalClosure
      have hw : w - R k ∈ T.ker := by
        change T (w - R k) = 0
        rw [map_sub, hR, sub_self]
      exact ⟨w - R k, hw, G.map_sub w (R k)⟩
    have hproj : P k - L k ∈ N.topologicalClosure :=
      CosetProjection.select_sub_mem N.topologicalClosure (L k)
    have hres : G w - P k ∈ N.topologicalClosure := by
      simpa only [sub_sub_sub_cancel_right] using N.topologicalClosure.sub_mem hdiff hproj
    have horth : ⟪P k, G w - P k⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' N.topologicalClosure _).mp
        (CosetProjection.select_orthogonal N.topologicalClosure (L k)) _ hres
    rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at horth
    exact horth.trans (hval k).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_quadraticTraceProjection
