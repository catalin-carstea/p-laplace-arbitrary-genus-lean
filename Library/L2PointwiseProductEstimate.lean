import Mathlib.MeasureTheory.Function.L2Space

open Filter MeasureTheory InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

theorem integral_norm_mul_le_L2
    {X E F : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure X} {u : X → E} {v : X → F} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤ (eLpNorm u 2 μ).toReal * (eLpNorm v 2 μ).toReal := by
  let p := hu.norm.toLp (fun x => ‖u x‖)
  let q := hv.norm.toLp (fun x => ‖v x‖)
  have hp : (p : X → ℝ) =ᵐ[μ] fun x => ‖u x‖ := hu.norm.coeFn_toLp
  have hq : (q : X → ℝ) =ᵐ[μ] fun x => ‖v x‖ := hv.norm.coeFn_toLp
  have hEq : (∫ x, ‖u x‖ * ‖v x‖ ∂μ) = ⟪p, q⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp, hq] with x hpx hqx
    change ‖u x‖ * ‖v x‖ = inner ℝ (p x) (q x)
    rw [hpx, hqx]
    exact mul_comm _ _
  have h := (le_abs_self (inner ℝ p q)).trans (abs_real_inner_le_norm p q)
  rw [hEq]
  refine h.trans_eq ?_
  change ‖hu.norm.toLp (fun x => ‖u x‖)‖ * ‖hv.norm.toLp (fun x => ‖v x‖)‖ = _
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm u hu.aestronglyMeasurable,
    eLpNorm_norm v hv.aestronglyMeasurable]

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_norm_mul_le_L2
