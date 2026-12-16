import WolffAffineWkpUndilation

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The radius-r rescaled ball maps exactly to the radius-h r physical ball. -/
theorem affineDilation_image_ball_zero (x₀ : E) (h : ℝ) (hh : 0 < h) (r : ℝ) :
    affineDilation x₀ h '' ball (0 : E) r = ball x₀ (h * r) := by
  let T := affineDilation x₀ h
  let S := affineUndilation x₀ h
  have hR : RightInverse S T := affineUndilation_rightInverse x₀ hh.ne'
  have hNorm (y : E) : dist (T y) x₀ = h * ‖y‖ := by
    change dist (x₀ + h • y) x₀ = h * ‖y‖
    rw [dist_eq_norm, add_comm x₀, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  change T '' ball 0 r = ball x₀ (h * r)
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    change dist (T y) x₀ < h * r
    rw [hNorm]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hh
  · intro x hx
    have hx' : dist x x₀ < h * r := hx
    have hEq : T (S x) = x := hR x
    have hlt : h * ‖S x‖ < h * r := by
      rw [← hNorm, hEq]
      exact hx'
    exact ⟨S x, mem_ball_zero_iff.mpr ((mul_lt_mul_iff_of_pos_left hh).mp hlt), hEq⟩

/-- A fixed rescaled H⁴ ball estimate transfers to the physical ball
with exact derivative reads and the factor h in the physical semiclassical H⁴ norm. -/
theorem exists_undilateW4p_ball
    (x₀ : E) (h : ℝ) (hh : 0 < h) (r : ℝ) :
    let U : Opens E := ⟨ball 0 r, isOpen_ball⟩
    let V : Opens E := ⟨ball x₀ (h * r), isOpen_ball⟩
    ∀ v : AffineSobolevSpace U 4, ∃ u : AffineSobolevSpace V 4,
      AffineWkpRead (affineUndilation x₀ h) h⁻¹ 4 v u ∧
      Real.sqrt (semiclassicalWkpNormSq h 4 u) = h * ‖v‖ := by
  intro U V v
  have hImg : affineDilation x₀ h '' (U : Set E) = (V : Set E) :=
    affineDilation_image_ball_zero x₀ h hh r
  obtain ⟨u, hU, hT, _⟩ := exists_affineUndilationWkp_semiclassicalNormSq x₀ h hh hImg 4 v
  exact ⟨u, hU, hT.semiclassicalNorm x₀ h hh hImg⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_undilateW4p_ball
