import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section

set_option maxHeartbeats 4500000

namespace PLaplaceGenus.Wolff

variable {F W Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An injective value reading makes a pointwise bounded Sobolev lift
linear. The construction preserves every bound enjoyed by the original
pointwise representatives. -/
theorem exists_boundedLinearLift_of_injective_read
    (J : W →L[ℝ] Y) (hJ : Function.Injective J) (A : F →L[ℝ] Y)
    {C : ℝ} (hC : 0 ≤ C)
    (hLift : ∀ f : F, ∃ w : W, J w = A f ∧ ‖w‖ ≤ C * ‖f‖) :
    ∃ R : F →L[ℝ] W, J.comp R = A ∧ ‖R‖ ≤ C ∧
      ∀ f w, J w = A f → R f = w := by
  choose r hr hn using hLift
  let R₀ : F →ₗ[ℝ] W :=
    { toFun := r
      map_add' := fun f g => hJ (by rw [hr, map_add, map_add, hr, hr])
      map_smul' := fun a f => hJ (by
        change J (r (a • f)) = J (a • r f)
        rw [hr, map_smul, map_smul, hr]) }
  let R := R₀.mkContinuous C hn
  refine ⟨R, ?_, R₀.mkContinuous_norm_le hC hn, ?_⟩
  · ext f
    exact hr f
  · intro f w hw
    exact hJ ((hr f).trans hw.symm)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_boundedLinearLift_of_injective_read
