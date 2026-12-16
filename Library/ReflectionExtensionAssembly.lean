import HalfSpaceSmoothDensity
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import Mathlib.Analysis.Normed.Operator.Extend
open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- The dense submodule of half-space Sobolev classes with globally smooth representatives. -/
def halfSpaceSmoothSubmodule (a : ℝ) : Submodule ℝ
    (Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2) where
  carrier := {u | ∃ f : MollifierNormalPlane → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧
    Wkp.value 2 u =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)] f}
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨f + g, hf.add hg, ?_⟩
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add (Wkp.value 2 u) (Wkp.value 2 v), hu, hv] with x hx hux hvx
    rw [hx, Pi.add_apply, hux, hvx, Pi.add_apply]
  zero_mem' := ⟨0, contDiff_const, by
    rw [← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    refine ⟨c • f, hf.const_smul c, ?_⟩
    rw [Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul c (Wkp.value 2 u), hu] with x hx hux
    rw [hx, Pi.smul_apply, hux, Pi.smul_apply]

theorem halfSpaceSmoothSubmodule_denseRange (a : ℝ) :
    DenseRange (halfSpaceSmoothSubmodule a).subtype := by
  refine (halfSpace_dense_global_smooth a).mono ?_
  rintro u ⟨f, hf, hu⟩
  exact ⟨⟨u, f, hf, hu⟩, rfl⟩

/-- Continuous completion of any bounded smooth-data reflection map. -/
noncomputable def completeSmoothReflection (a : ℝ)
    (R : halfSpaceSmoothSubmodule a →ₗ[ℝ] Wkp (volume : Measure MollifierNormalPlane) ⊤ 2 2) :
    Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2 →L[ℝ]
      Wkp (volume : Measure MollifierNormalPlane) ⊤ 2 2 :=
  R.extendOfNorm (halfSpaceSmoothSubmodule a).subtype

theorem completeSmoothReflection_apply (a : ℝ)
    (R : halfSpaceSmoothSubmodule a →ₗ[ℝ] Wkp (volume : Measure MollifierNormalPlane) ⊤ 2 2)
    (C : ℝ) (hC : ∀ x, ‖R x‖ ≤ C * ‖(x : Wkp (volume : Measure MollifierNormalPlane)
      (normalHalfSpace (E := ℝ) a) 2 2)‖) (x : halfSpaceSmoothSubmodule a) :
    completeSmoothReflection a R x = R x :=
  LinearMap.extendOfNorm_eq (halfSpaceSmoothSubmodule_denseRange a) ⟨C, hC⟩ x

theorem completeSmoothReflection_norm_le (a : ℝ)
    (R : halfSpaceSmoothSubmodule a →ₗ[ℝ] Wkp (volume : Measure MollifierNormalPlane) ⊤ 2 2)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, ‖R x‖ ≤ C * ‖(x : Wkp (volume : Measure MollifierNormalPlane)
      (normalHalfSpace (E := ℝ) a) 2 2)‖) :
    ‖completeSmoothReflection a R‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le (halfSpaceSmoothSubmodule_denseRange a) hC0 hC

/-- A bounded completion remains a right inverse of any continuous restriction
that is already a right inverse on the smooth submodule. -/
theorem completeSmoothReflection_rightInverse (a : ℝ)
    (R : halfSpaceSmoothSubmodule a →ₗ[ℝ] Wkp (volume : Measure MollifierNormalPlane) ⊤ 2 2)
    (B : Wkp (volume : Measure MollifierNormalPlane) ⊤ 2 2 →L[ℝ]
      Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2)
    (C : ℝ) (hC : ∀ x, ‖R x‖ ≤ C * ‖(x : Wkp (volume : Measure MollifierNormalPlane)
      (normalHalfSpace (E := ℝ) a) 2 2)‖)
    (hR : ∀ x, B (R x) = (x : Wkp (volume : Measure MollifierNormalPlane)
      (normalHalfSpace (E := ℝ) a) 2 2)) :
    ∀ u, B (completeSmoothReflection a R u) = u := by
  have heq : (fun u => B (completeSmoothReflection a R u)) = id := by
    apply (halfSpaceSmoothSubmodule_denseRange a).equalizer
      (B.continuous.comp (completeSmoothReflection a R).continuous) continuous_id
    funext x
    change B (completeSmoothReflection a R x) = (x : Wkp (volume : Measure MollifierNormalPlane)
      (normalHalfSpace (E := ℝ) a) 2 2)
    rw [completeSmoothReflection_apply a R C hC]
    exact hR x
  intro u
  exact congrFun heq u

#print axioms completeSmoothReflection_rightInverse
#print axioms halfSpaceSmoothSubmodule_denseRange
#print axioms completeSmoothReflection_apply
#print axioms completeSmoothReflection_norm_le
end PLaplaceGenus
