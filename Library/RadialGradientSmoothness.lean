import NaturalGradientPower
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear


open Set Function Filter
open scoped InnerProductSpace Topology ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_fderiv_radialGradientPower_ne_zero_le {a : ℝ} {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (radialGradientPower a) x‖ ≤ (1 + |a|) * ‖x‖ ^ a := by
  rw [(hasFDerivAt_radialGradientPower_ne_zero hx).fderiv]
  have hn := norm_pos_iff.mpr hx
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul]
  calc
    _ ≤ ‖‖x‖ ^ a • v‖ + ‖(a * ‖x‖ ^ (a - 2) * ⟪x, v⟫_ℝ) • x‖ := norm_add_le _ _
    _ = ‖x‖ ^ a * ‖v‖ + (|a| * ‖x‖ ^ (a - 2)) * |⟪x, v⟫_ℝ| * ‖x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    _ ≤ ‖x‖ ^ a * ‖v‖ + (|a| * ‖x‖ ^ (a - 2)) * (‖x‖ * ‖v‖) * ‖x‖ := by
      gcongr
      exact abs_real_inner_le_norm _ _
    _ = (1 + |a|) * ‖x‖ ^ a * ‖v‖ := by
      have h : ‖x‖ ^ (a - 2) * ‖x‖ * ‖x‖ = ‖x‖ ^ a := by
        rw [mul_assoc, ← pow_two, ← Real.rpow_natCast, ← Real.rpow_add hn]
        norm_num
      linear_combination |a| * ‖v‖ * h

/-- The radial gradient map is smooth away from the origin even for
the negative exponent of its inverse. -/
theorem contDiffOn_radialGradientPower_ne_zero {n : ℕ∞ω} (a : ℝ) :
    ContDiffOn ℝ n (radialGradientPower a : E → E) ({0}ᶜ : Set E) := by
  let V : Set E := {0}ᶜ
  have hSq : ContDiff ℝ n (fun x : E => ‖x‖^2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have hScalar : ContDiffOn ℝ n (fun x : E => (‖x‖^2) ^ (a / 2)) V :=
    hSq.contDiffOn.rpow_const_of_ne (fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hEq (x : E) : (‖x‖^2) ^ (a / 2) = ‖x‖ ^ a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  exact (hScalar.smul contDiff_id.contDiffOn).congr
    (fun x _ => by
      change radialGradientPower a x = (‖x‖ ^ 2) ^ (a / 2) • x
      rw [hEq, radialGradientPower])

/-- Positive-degree radial flux powers with nonnegative exponent are
C¹ at the critical point as well as away from it. -/
theorem contDiff_one_radialGradientPower {a : ℝ} (ha : 0 ≤ a) :
    ContDiff ℝ 1 (radialGradientPower a : E → E) := by
  rcases ha.eq_or_lt with hEq | ha
  · rw [← hEq, show (radialGradientPower 0 : E → E) = id from by ext z; simp [radialGradientPower]]
    exact contDiff_id
  have hDiff : Differentiable ℝ (radialGradientPower a : E → E) := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact (hasFDerivAt_radialGradientPower_zero ha).differentiableAt
    · exact (hasFDerivAt_radialGradientPower_ne_zero hx).differentiableAt
  refine contDiff_one_iff_fderiv.2 ⟨hDiff, continuous_iff_continuousAt.2 fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have hg : Tendsto (fun z : E => (1 + a) * ‖z‖ ^ a) (𝓝 0) (𝓝 0) := by
      have h := ((continuousAt_id (x := (0 : E))).norm.rpow_const (Or.inr ha.le)).tendsto
      simpa only [id_eq, norm_zero, Real.zero_rpow ha.ne', mul_zero] using
        (tendsto_const_nhds (x := (1 + a))).mul h
    rw [ContinuousAt, (hasFDerivAt_radialGradientPower_zero ha).fderiv,
      tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => norm_nonneg _) (norm_fderiv_radialGradientPower_le ha.le)
  · exact ((contDiffOn_radialGradientPower_ne_zero (n := 1) a).continuousOn_fderiv_of_isOpen
      isClosed_singleton.isOpen_compl le_rfl).continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds hx)

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_fderiv_radialGradientPower_ne_zero_le
#print axioms PLaplaceGenus.contDiff_one_radialGradientPower
