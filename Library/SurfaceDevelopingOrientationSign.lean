import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
import Mathlib.LinearAlgebra.Determinant

noncomputable section

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open Function Set TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)

abbrev standardDevelopingOrientation :
    Manifold.Orientation (𝓡 2) E (Fin 2) :=
  Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The sign attached to the preferred chart in the angular integral is
the determinant sign of the inverse developing frame at its center. -/
theorem developingInverse_det_sign_eq_chartSign
    (l : Manifold.OrientationLift HS M (Fin 2))
    (κ : M → E) (x : M)
    (hκ : Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      standardDevelopingOrientation κ x) :
    let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
    (if 0 < L.inverse.toLinearMap.det then (1 : ℤ) else -1) =
      (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
        (l.signAt x x : ℤ) := by
  intro L
  obtain ⟨A,hA,hOA⟩ := (Manifold.Orientation.isOrientationPreservingAt_iff _ _ _ _).mp hκ
  let B : E ≃L[ℝ] E := A
  have hB : B.toContinuousLinearMap = L := hA
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hbe (i : Fin 2) :
    mfderiv HS (𝓡 2) κ x (e.map B.symm.toLinearEquiv i) = e i := by
    rw [Module.Basis.map_apply, ← hA]
    exact B.apply_symm_apply _
  have hb : (e.map B.symm.toLinearEquiv).orientation = l.chartOrientation x ⟨x, mem_chart_source H x⟩ := by
    rw [← l.orientationAt_eq, ← Manifold.Orientation.orientationAt_mk]
    apply ((Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
      (o := Manifold.Orientation.mk l) (o' := standardDevelopingOrientation)
      (e.map B.symm.toLinearEquiv) e hbe).mp hκ).mpr
    exact (Manifold.Orientation.orientationAt_model _ _ _).symm
  have hsign := l.signBasis_mul_signAt_mul_abs_det_eq e x (mem_chart_source H x) B.symm.toLinearEquiv hb
  have hdet : L.inverse.toLinearMap.det = B.symm.toLinearEquiv.toLinearMap.det := by
    rw [← hB, ContinuousLinearMap.inverse_equiv]
    rfl
  rw [hdet]
  have hne := B.symm.toLinearEquiv.isUnit_det'.ne_zero
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  push_cast
  change (if 0 < B.symm.toLinearEquiv.toLinearMap.det then (1 : ℝ) else -1) =
    (l.modelOrientation.signBasis e : ℝ) * (l.signAt x x : ℝ)
  by_cases hp : 0 < B.symm.toLinearEquiv.toLinearMap.det
  · have hs : (l.modelOrientation.signBasis e : ℝ) * (l.signAt x x : ℝ) = 1 := by
      rw [abs_of_pos hp] at hsign
      exact mul_right_cancel₀ hne (hsign.trans (one_mul _).symm)
    rw [ite_eq_left hp]
    exact hs.symm
  · have hn : B.symm.toLinearEquiv.toLinearMap.det < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
    have hs : (l.modelOrientation.signBasis e : ℝ) * (l.signAt x x : ℝ) = -1 := by
      rw [abs_of_neg hn] at hsign
      exact mul_right_cancel₀ (neg_ne_zero.mpr hne) (hsign.trans (by ring))
    rw [ite_eq_right hp]
    exact hs.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.developingInverse_det_sign_eq_chartSign
