module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.Banach

public section

noncomputable section

namespace PLaplaceGenus

variable {D V : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A bilinear map defined on a dense linear family in its first variable extends
with the same bound, once its sections are continuous in the second variable. -/
def denseMultiplierExtension (J : D →ₗ[ℝ] V) (F : D →ₗ[ℝ] (V →L[ℝ] V)) :
    V →L[ℝ] (V →L[ℝ] V) := F.extendOfNorm J

theorem denseMultiplierExtension_apply (J : D →ₗ[ℝ] V)
    (F : D →ₗ[ℝ] (V →L[ℝ] V)) (hJ : DenseRange J) (C : ℝ)
    (hF : ∀ d, ‖F d‖ ≤ C * ‖J d‖) (d : D) :
    denseMultiplierExtension J F (J d) = F d := by
  exact LinearMap.extendOfNorm_eq hJ ⟨C, hF⟩ d

theorem denseMultiplierExtension_bound (J : D →ₗ[ℝ] V)
    (F : D →ₗ[ℝ] (V →L[ℝ] V)) (hJ : DenseRange J) (C : ℝ)
    (hF : ∀ d, ‖F d‖ ≤ C * ‖J d‖) (u v : V) :
    ‖denseMultiplierExtension J F u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  calc
    ‖denseMultiplierExtension J F u v‖ ≤ ‖denseMultiplierExtension J F u‖ * ‖v‖ :=
      (denseMultiplierExtension J F u).le_opNorm v
    _ ≤ (C * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right
      (LinearMap.norm_extendOfNorm_apply_le hJ C hF u) (norm_nonneg v)

#print axioms denseMultiplierExtension_apply
#print axioms denseMultiplierExtension_bound
end PLaplaceGenus
