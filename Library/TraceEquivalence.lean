import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Basic.Real.Basic

open Function

namespace PLaplaceGenus

section

variable {V W X Y : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- A bulk equivalence identifying two trace kernels gives an equivalence
of the trace spaces whenever the two traces admit bounded right inverses. -/
theorem exists_traceEquiv_of_kernel
    (E : V ≃L[ℝ] W) (T : V →L[ℝ] X) (S : W →L[ℝ] Y)
    (R : X →L[ℝ] V) (Q : Y →L[ℝ] W)
    (hR : RightInverse R T) (hQ : RightInverse Q S)
    (hK : ∀ v, S (E v) = 0 ↔ T v = 0) :
    ∃ D : X ≃L[ℝ] Y, ∀ v, D (T v) = S (E v) := by
  let D := S.comp (E.toContinuousLinearMap.comp R)
  let F := T.comp (E.symm.toContinuousLinearMap.comp Q)
  have hD (v : V) : D (T v) = S (E v) := by
    have hv : T (R (T v) - v) = 0 := by rw [map_sub, hR (T v), sub_self]
    have h := (hK _).2 hv
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h
  have hF (w : W) : F (S w) = T (E.symm w) := by
    have hEq (z : W) : T (E.symm z) = 0 ↔ S z = 0 := by
      simpa only [E.apply_symm_apply] using (hK (E.symm z)).symm
    have hw : S (Q (S w) - w) = 0 := by rw [map_sub, hQ (S w), sub_self]
    have h := (hEq _).2 hw
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h
  have hFD : LeftInverse F D := by
    intro x
    change F (S (E (R x))) = x
    rw [hF, E.symm_apply_apply, hR x]
  have hDF : RightInverse F D := by
    intro y
    change D (T (E.symm (Q y))) = y
    rw [hD, E.apply_symm_apply, hQ y]
  exact ⟨{ toLinearEquiv := { D.toLinearMap with
              invFun := F
              left_inv := hFD
              right_inv := hDF }
           continuous_toFun := D.continuous
           continuous_invFun := F.continuous }, hD⟩

end

#print axioms exists_traceEquiv_of_kernel

end PLaplaceGenus
