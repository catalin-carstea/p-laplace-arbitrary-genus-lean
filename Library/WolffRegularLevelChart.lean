import WolffSmoothLocalChart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

noncomputable section

open Filter Set Function TopologicalSpace
open scoped ContDiff

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Flatten a regular level set by using its defining function as the
first coordinate and the complementary old coordinate as the second. -/
theorem exists_regular_level_halfPlane_chart
    (ζ : E → ℝ) (hζ : ContDiff ℝ ∞ ζ) {x : E} (hxζ : ζ x = 0)
    (i : Fin 2) (hζi : fderiv ℝ ζ x (b i) ≠ 0) {W : Set E} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧ e.source ⊆ W ∧ e x = 0 ∧
      ContDiff ℝ ∞ (e : E → E) ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y, e y 0 = ζ y) ∧
      (∀ y ∈ e.source, (fderiv ℝ e y).det ≠ 0) ∧
      ∀ y ∈ e.target, (fderiv ℝ e.symm y).det ≠ 0 := by
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have hcases (k : Fin 2) : k = i ∨ k = j := by fin_cases i <;> fin_cases k <;> decide
  let p : E ≃L[ℝ] (ℝ × ℝ) :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv
  let ℓ := EuclideanSpace.proj (𝕜 := ℝ) j
  let g (y : E) : ℝ × ℝ := (ζ y, ℓ y - ℓ x)
  let F := p.symm ∘ g
  have hg : ContDiff ℝ ∞ g := hζ.prodMk (ℓ.contDiff.sub contDiff_const)
  have hF : ContDiff ℝ ∞ F := p.symm.contDiff.comp hg
  let D := fderiv ℝ ζ x
  let L := p.symm.toContinuousLinearMap.comp (D.prod ℓ)
  have hgD : HasFDerivAt g (D.prod ℓ) x :=
    (((hζ.differentiable (by simp)) x).hasFDerivAt).prodMk (ℓ.hasFDerivAt.sub_const (ℓ x))
  have hFD : HasFDerivAt F L x := p.symm.toContinuousLinearMap.hasFDerivAt.comp x hgD
  have hKer : ∀ v : E, L v = 0 → v = 0 := by
    intro v hv
    have hp : (D v, ℓ v) = (0 : ℝ × ℝ) := p.symm.injective (by
      rw [map_zero]
      exact hv)
    have hD : D v = 0 := congrArg Prod.fst hp
    have hj : v j = 0 := congrArg Prod.snd hp
    have hvrepr : v = (v i) • b i := by
      ext k
      rcases hcases k with hki | hkj
      · subst k
        simp [EuclideanSpace.basisFun_apply]
      · subst k
        simp [EuclideanSpace.basisFun_apply, hj, hij.symm]
    have hvi : v i = 0 := by
      have hvD := congrArg D hvrepr
      rw [hD, map_smul, smul_eq_mul] at hvD
      exact (mul_eq_zero.mp hvD.symm).resolve_right hζi
    rw [hvrepr, hvi, zero_smul]
  have hDet : L.det ≠ 0 := by
    intro hz
    have hBad := (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz)
    exact hBad (LinearMap.ker_eq_bot'.mpr hKer)
  have hFdet : (fderiv ℝ F x).det ≠ 0 := by rw [hFD.fderiv]; exact hDet
  obtain ⟨e, heX, heW, heF, heInv, heDet, hInvDet⟩ := exists_smooth_localChart_of_det_ne_zero hF hFdet hW hxW
  have he0 : e x = 0 := by
    rw [show e x = F x from congrFun heF x]
    change p.symm (ζ x, ℓ x - ℓ x) = 0
    rw [hxζ, sub_self]
    exact p.symm.map_zero
  refine ⟨e, heX, heW, he0, heF.symm ▸ hF, heInv, ?_, ?_, hInvDet⟩
  · intro y
    rw [show e y = F y from congrFun heF y]
    rfl
  · rw [heF]
    exact heDet

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_regular_level_halfPlane_chart
