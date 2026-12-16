import PositiveBilinearLocus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.LocallyConvex.Bounded

noncomputable section

open Set Metric Bornology

namespace PLaplaceGenus.SurfaceExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- The unit sublevel of a positive definite bilinear form is von Neumann
bounded in finite dimension, using a positive minimum on the unit sphere. -/
theorem isVonNBounded_bilinear_unitSublevel (Q : E →L[ℝ] E →L[ℝ] ℝ)
    (hQ : ∀ v, v ≠ 0 → 0 < Q v v) :
    IsVonNBounded ℝ {v | Q v v < 1} := by
  let S := sphere (0 : E) 1
  have hS : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : Continuous (fun v : E ↦ Q v v) := Q.continuous.clm_apply continuous_id
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hS hcont.continuousOn
  let m := Q u u
  have hm : 0 < m := hQ u (by
    have hnorm := mem_sphere_zero_iff_norm.mp hu
    intro huz
    simp [huz] at hnorm)
  apply NormedSpace.isVonNBounded_of_isBounded ℝ
  apply (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr
  refine ⟨max 1 m⁻¹, ?_⟩
  intro v hv
  rw [mem_closedBall_zero_iff]
  by_contra! hlt
  have hn : 0 < ‖v‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hlt.le)
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ S := by
    rw [show S = sphere (0 : E) 1 from rfl, mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hminw : m ≤ Q w w := hmin hw
  dsimp only [w] at hminw
  simp only [map_smul, smul_apply, smul_eq_mul] at hminw
  have h1 : 1 < ‖v‖ * m := by
    have hh := (le_max_right 1 m⁻¹).trans_lt hlt
    have hh' := mul_lt_mul_of_pos_right hh hm
    rwa [inv_mul_cancel₀ hm.ne'] at hh'
  have hsq := mul_le_mul_of_nonneg_left hminw (show 0 ≤ ‖v‖ * ‖v‖ by positivity)
  have hsq' : ‖v‖ * ‖v‖ * m ≤ Q v v := by
    convert hsq using 1
    field_simp [hn.ne']
  have hv' : Q v v < 1 := hv
  have hn1 : 1 < ‖v‖ := (le_max_left _ _).trans_lt hlt
  nlinarith [mul_lt_mul_of_pos_left h1 hn]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.isVonNBounded_bilinear_unitSublevel
