import WolffLinearSobolevLift
import WolffSemiclassicalWkpNormBounds

noncomputable section

set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- With a fixed linear value map, the order-one scale establishes
continuity. Uniqueness then identifies its Sobolev lift with every
representative obtained at each semiclassical parameter. -/
theorem exists_uniform_wkp_lift_of_estimates
    (Ω : Opens E) (k : ℕ)
    (T : F →L[ℝ] Lp ℝ 2 ((volume : Measure E).restrict Ω))
    (S : ℝ → F → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hScaleOne : ∀ f, S 1 f ≤ (C * ‖f‖) ^ 2)
    (hLocal : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ f, ∃ u : AffineSobolevSpace Ω k,
      Wkp.value k u = T f ∧ semiclassicalWkpNormSq h k u ≤ S h f) :
    ∃ L : F →L[ℝ] AffineSobolevSpace Ω k,
      (∀ f, Wkp.value k (L f) = T f) ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ f, semiclassicalWkpNormSq h k (L f) ≤ S h f := by
  have hInj : Function.Injective (Wkp.valueL (Omega := Ω) (p := 2)
      (mu := (volume : Measure E)) k) := fun _ _ h => Wkp.ext k h
  have hOne (f : F) : ∃ u : AffineSobolevSpace Ω k, Wkp.valueL k u = T f ∧ ‖u‖ ≤ C * ‖f‖ := by
    obtain ⟨u, hu, hUn⟩ := hLocal 1 zero_le_one le_rfl f
    have hsq : ‖u‖ ^ 2 ≤ (C * ‖f‖) ^ 2 :=
      (semiclassicalWkpNormSq_one k u).symm.le.trans (hUn.trans (hScaleOne f))
    exact ⟨u, hu, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq⟩
  obtain ⟨L, hL, _, huniq⟩ :=
    exists_boundedLinearLift_of_injective_read (Wkp.valueL k) hInj T hC hOne
  refine ⟨L, fun f => congrArg (fun A : F →L[ℝ] _ => A f) hL, ?_⟩
  intro h hh h₁ f
  obtain ⟨u, hu, hUn⟩ := hLocal h hh h₁ f
  exact (congrArg (semiclassicalWkpNormSq h k) (huniq f u hu)).le.trans hUn

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_wkp_lift_of_estimates
