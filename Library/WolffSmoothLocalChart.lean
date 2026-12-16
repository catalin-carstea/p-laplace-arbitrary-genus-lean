import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Set TopologicalSpace
open scoped ContDiff

namespace PLaplaceGenus.Wolff

/-- Shrink a smooth chart around a point with invertible derivative
to an open window on which its inverse is smooth. -/
theorem exists_smooth_localChart_of_det_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} (hF : ContDiff ℝ ∞ F) {x : E} (hx : (fderiv ℝ F x).det ≠ 0)
    {W : Set E} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧ e.source ⊆ W ∧ (e : E → E) = F ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y ∈ e.source, (fderiv ℝ F y).det ≠ 0) ∧
      ∀ y ∈ e.target, (fderiv ℝ e.symm y).det ≠ 0 := by
  let D (y : E) (hy : (fderiv ℝ F y).det ≠ 0) : E ≃L[ℝ] E :=
    (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hy)).toContinuousLinearEquiv
  have hDerivative (y : E) (hy : (fderiv ℝ F y).det ≠ 0) :
      HasFDerivAt F (D y hy : E →L[ℝ] E) y := by
    have heq : (D y hy : E →L[ℝ] E) = fderiv ℝ F y := by
      apply ContinuousLinearMap.ext
      intro z
      exact LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hy) z
    rw [heq]
    exact ((hF.differentiable (by simp)) y).hasFDerivAt
  let e₀ := hF.contDiffAt.toOpenPartialHomeomorph F (hDerivative x hx) (by simp)
  have he₀x : x ∈ e₀.source :=
    hF.contDiffAt.mem_toOpenPartialHomeomorph_source (hDerivative x hx) (by simp)
  let U := W ∩ {y | (fderiv ℝ F y).det ≠ 0}
  have hDet : Continuous fun y => (fderiv ℝ F y).det :=
    ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))
  have hU : IsOpen U := hW.inter ((show IsOpen {d : ℝ | d ≠ 0} from isOpen_ne).preimage hDet)
  let e := e₀.restr U
  have heSrc : e.source = e₀.source ∩ U := e₀.restr_source' U hU
  have hex : x ∈ e.source := by rw [heSrc]; exact ⟨he₀x, hxW, hx⟩
  have heW : e.source ⊆ W := by rw [heSrc]; exact inter_subset_right.trans inter_subset_left
  have heDet : ∀ y ∈ e.source, (fderiv ℝ F y).det ≠ 0 := by
    intro y hy
    rw [heSrc] at hy
    exact hy.2.2
  have heF : (e : E → E) = F := rfl
  have hDeriv (y : E) (hy : y ∈ e.target) :
      HasFDerivAt e (D (e.symm y) (heDet _ (e.map_target hy)) : E →L[ℝ] E) (e.symm y) := by
    rw [heF]
    exact hDerivative (e.symm y) (heDet _ (e.map_target hy))
  refine ⟨e, hex, heW, heF, ?_, heDet, ?_⟩
  · intro y hy
    apply (e.contDiffAt_symm hy (hDeriv y hy) ?_).contDiffWithinAt
    rw [heF]
    exact hF.contDiffAt
  · intro y hy
    have hInv := e.hasFDerivAt_symm hy (hDeriv y hy)
    rw [hInv.fderiv]
    intro hzero
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero)
      (LinearMap.ker_eq_bot.mpr (D (e.symm y) (heDet _ (e.map_target hy))).symm.injective)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smooth_localChart_of_det_ne_zero
