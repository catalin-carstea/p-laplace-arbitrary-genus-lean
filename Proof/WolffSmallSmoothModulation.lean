import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

open Function Set
open scoped ContDiff NNReal

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Nontrivial E]

-- Both toolchain pins expose the original norm-lemma names used in this proof.
set_option linter.deprecated false in
/-- A smooth near-identity modulation with small derivative is a global
homeomorphism with a smooth inverse. -/
theorem exists_smoothModulation_homeomorph
    (m : E → E) (hm : ContDiff ℝ (⊤ : ℕ∞) m)
    {h : ℝ} {L : ℝ≥0} (hL : ∀ x, ‖fderiv ℝ m x‖₊ ≤ L)
    (hsmall : ‖h‖₊ * L < 1) :
    ∃ e : E ≃ₜ E, (∀ x, e x = x + h • m x) ∧ ContDiff ℝ (⊤ : ℕ∞) e.symm := by
  let α (x : E) := x + h • m x
  let u := ContinuousLinearEquiv.refl ℝ E
  have hm' := hm.differentiable (by simp)
  have hLip : LipschitzWith (‖h‖₊ * L) (fun x => h • m x) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hm'.const_smul h)
    intro x
    rw [((hm' x).hasFDerivAt.const_smul h).fderiv, nnnorm_smul]
    exact mul_le_mul_of_nonneg_left (hL x) zero_le
  have hLip' : LipschitzOnWith (‖h‖₊ * L) (α - ⇑(u : E →L[ℝ] E)) univ := by
    have he : α - ⇑(u : E →L[ℝ] E) = fun x => h • m x := by
      funext x
      change x + h • m x - x = h • m x
      abel
    rw [he]
    exact hLip.lipschitzOnWith
  have hApprox := hLip'.approximatesLinearOn
  let e := hApprox.toHomeomorph α (by
    right
    change ‖h‖₊ * L < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    simpa only [ContinuousLinearMap.nnnorm_id,inv_one] using hsmall)
  have he (x : E) : e x = α x := rfl
  have hα : ContDiff ℝ (⊤ : ℕ∞) α := contDiff_id.add (contDiff_const.smul hm)
  let A (x : E) : E →L[ℝ] E := h • fderiv ℝ m x
  have hA (x : E) : ‖-A x‖ < 1 := by
    rw [norm_neg]
    have h₁ : ‖A x‖₊ < 1 := by
      rw [show ‖A x‖₊ = ‖h‖₊ * ‖fderiv ℝ m x‖₊ from nnnorm_smul _ _]
      exact (mul_le_mul_of_nonneg_left (hL x) zero_le).trans_lt hsmall
    exact_mod_cast h₁
  let D (x : E) : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E (Units.oneSub (-A x) (hA x))
  have hD (x : E) : HasFDerivAt e (D x : E →L[ℝ] E) x := by
    have hread : (D x : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + A x := by
      change 1 - (-A x) = 1 + A x
      exact sub_neg_eq_add ..
    rw [show (e : E → E) = α from funext he, hread]
    exact (hasFDerivAt_id x).add (((hm.differentiable (by simp) x).hasFDerivAt).const_smul h)
  exact ⟨e,he,e.contDiff_symm hD hα⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smoothModulation_homeomorph
