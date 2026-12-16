module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped InnerProductSpace

namespace PLaplaceGenus.CosetProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (M : Submodule ℝ H) [M.HasOrthogonalProjection]

public noncomputable def select : H →L[ℝ] H := Mᗮ.starProjection

public theorem select_eq (a : H) : select M a = a - M.starProjection a := by
  exact M.starProjection_orthogonal_val a

public theorem select_sub_mem (a : H) : select M a - a ∈ M := by
  rw [select_eq]
  simpa only [sub_sub_cancel_left] using M.neg_mem (M.starProjection_apply_mem a)

public theorem select_orthogonal (a : H) : select M a ∈ Mᗮ := by
  exact Mᗮ.starProjection_apply_mem a

public theorem select_eq_of_sub_mem {a b : H} (h : a - b ∈ M) : select M a = select M b := by
  have h0 : select M (a - b) = 0 := by
    rw [select_eq]
    rw [M.starProjection_eq_self_iff.mpr h]
    exact sub_self _
  exact sub_eq_zero.mp (by simpa only [map_sub] using h0)

public theorem square_decomp (a b : H) (h : b - a ∈ M) :
    ‖b‖ ^ 2 = ‖select M a‖ ^ 2 + ‖b - select M a‖ ^ 2 := by
  have hm : b - select M a ∈ M := by
    have := M.sub_mem h (select_sub_mem M a)
    simpa only [sub_sub_sub_cancel_right] using this
  have ho : ⟪select M a, b - select M a⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' M _).mp (select_orthogonal M a) _ hm
  have hb : select M a + (b - select M a) = b := by abel
  calc
    ‖b‖ ^ 2 = ‖select M a + (b - select M a)‖ ^ 2 := by rw [hb]
    _ = ‖select M a‖ ^ 2 + ‖b - select M a‖ ^ 2 := by rw [norm_add_sq_real, ho]; ring

public theorem minimum (a b : H) (h : b - a ∈ M) : ‖select M a‖ ≤ ‖b‖ := by
  have hs := square_decomp M a b h
  nlinarith [sq_nonneg ‖b - select M a‖, norm_nonneg b, norm_nonneg (select M a)]

public theorem unique_square (a b : H) (h : b - a ∈ M)
    (heq : ‖b‖ ^ 2 = ‖select M a‖ ^ 2) : b = select M a := by
  have hs := square_decomp M a b h
  have hz : ‖b - select M a‖ = 0 := by nlinarith [norm_nonneg (b - select M a)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

public theorem unique_norm (a b : H) (h : b - a ∈ M)
    (heq : ‖b‖ = ‖select M a‖) : b = select M a :=
  unique_square M a b h (congrArg (fun x : ℝ => x ^ 2) heq)

variable {K : Type*} [AddCommGroup K] [Module ℝ K]
public noncomputable def valueForm (L : K →ₗ[ℝ] H) : QuadraticForm ℝ K :=
  (LinearMap.BilinMap.toQuadraticMap (innerₗ H)).comp ((select M).toLinearMap.comp L)

public theorem valueForm_apply (L : K →ₗ[ℝ] H) (k : K) :
    valueForm M L k = ‖select M (L k)‖ ^ 2 := by
  simp [valueForm]

section Closure

variable [CompleteSpace H]

/-- Passing to the closure of the variation subspace preserves the infimum
of the squared gradient norm. The projected point realizes this value in
the closed affine class. -/
public theorem isGLB_square_of_closed_coset (N : Submodule ℝ H) (a : H) :
    letI : CompleteSpace N.topologicalClosure := N.isClosed_topologicalClosure.completeSpace_coe
    IsGLB ((fun v : H => ‖a + v‖ ^ 2) '' (N : Set H))
      (‖select N.topologicalClosure a‖ ^ 2) := by
  let : CompleteSpace N.topologicalClosure := N.isClosed_topologicalClosure.completeSpace_coe
  let b := select N.topologicalClosure a
  have hba : b - a ∈ N.topologicalClosure := select_sub_mem N.topologicalClosure a
  have h : b - a ∈ closure (N : Set H) := hba
  have hcont : Continuous (fun v : H => ‖a + v‖ ^ 2) :=
    (continuous_const.add continuous_id).norm.pow 2
  have hlim : ‖a + (b - a)‖ ^ 2 ∈ closure ((fun v : H => ‖a + v‖ ^ 2) '' (N : Set H)) :=
    image_closure_subset_closure_image hcont ⟨b - a, h, rfl⟩
  have hb : a + (b - a) = b := by abel
  rw [hb] at hlim
  refine isGLB_of_mem_closure ?_ hlim
  rintro _ ⟨v, hv, rfl⟩
  have hv' : (a + v) - a ∈ N.topologicalClosure := by
    rw [add_sub_cancel_left]
    exact N.le_topologicalClosure hv
  exact (sq_le_sq₀ (norm_nonneg b) (norm_nonneg _)).mpr (minimum N.topologicalClosure a (a + v) hv')

end Closure

#print axioms isGLB_square_of_closed_coset
#print axioms select_sub_mem
#print axioms select_eq_of_sub_mem
#print axioms minimum
#print axioms unique_square
#print axioms valueForm_apply
end PLaplaceGenus.CosetProjection
