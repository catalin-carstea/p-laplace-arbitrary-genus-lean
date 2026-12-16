import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open Set
open scoped InnerProduct
namespace PLaplaceGenus

/-- The adjoint lower estimate gives a bounded distributional right inverse.
The result lands in the closure of the adjoint test range, selecting the
solution orthogonal to its complement. -/
theorem hilbert_adjoint_right_inverse {D H : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j A : D →ₗ[ℝ] H) (C : ℝ) (hC : 0 ≤ C)
    (hest : ∀ v : D, ‖j v‖ ≤ C * ‖A v‖) :
    ∃ R : H →L[ℝ] H, ‖R‖ ≤ C ∧
      (∀ F v, inner ℝ (R F) (A v) = inner ℝ F (j v)) ∧
      (∀ F, R F ∈ A.range.topologicalClosure) := by
  let K : Submodule ℝ H := A.range.topologicalClosure
  have hK : IsClosed (K : Set H) := A.range.isClosed_topologicalClosure
  let : CompleteSpace K := hK.completeSpace_coe
  have hmem (v : D) : A v ∈ K := subset_closure (LinearMap.mem_range_self A v)
  let e : D →ₗ[ℝ] K := A.codRestrict K hmem
  have hdense : DenseRange e := by
    rw [denseRange_iff_closure_range]
    apply Set.eq_univ_of_forall
    intro x
    rw [closure_subtype]
    have himage : Subtype.val '' Set.range e = Set.range A := by
      ext y
      constructor
      · rintro ⟨z, ⟨v, rfl⟩, rfl⟩
        exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨e v, ⟨v, rfl⟩, rfl⟩
    rw [himage]
    exact x.property
  have hest' (v : D) : ‖j v‖ ≤ C * ‖e v‖ := hest v
  let T : K →L[ℝ] H := j.extendOfNorm e
  have hT : ‖T‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hdense hC hest'
  have hTe (v : D) : T (e v) = j v := LinearMap.extendOfNorm_eq hdense ⟨C, hest'⟩ v
  let R : H →L[ℝ] H := K.subtypeL ∘L T†
  refine ⟨R, ?_, ?_, fun F => ((T†) F).property⟩
  · apply R.opNorm_le_bound hC
    intro F
    change ‖((T†) F : K)‖ ≤ C * ‖F‖
    calc
      _ ≤ ‖T†‖ * ‖F‖ := (T†).le_opNorm F
      _ = ‖T‖ * ‖F‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ C * ‖F‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
  · intro F v
    change inner ℝ ((T†) F : K) (e v) = inner ℝ F (j v)
    rw [ContinuousLinearMap.adjoint_inner_left, hTe]

#print axioms hilbert_adjoint_right_inverse
end PLaplaceGenus
