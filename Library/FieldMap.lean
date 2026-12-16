import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory
open scoped NNReal

namespace PLaplaceGenus
open scoped ENNReal
noncomputable section

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable (A : X → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ) (C : NNReal)
  (hbound : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)

omit [Fact (1 ≤ p)] in
include hbound in
private theorem fieldBound (u : Lp E p μ) : ∀ᵐ x ∂μ, ‖A x (u x)‖ ≤ (C : ℝ) * ‖u x‖ := by
  filter_upwards [hbound] with x hx
  exact (A x).le_opNorm (u x) |>.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

omit [Fact (1 ≤ p)] in
include hA hbound in
private theorem fieldMem (u : Lp E p μ) : MemLp (fun x => A x (u x)) p μ := by
  apply (Lp.memLp u).of_le_mul _ (fieldBound A C hbound u)
  exact (show Continuous (fun z : (E →L[ℝ] F) × E => z.1 z.2) by fun_prop).comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable u))

private def fieldVal (u : Lp E p μ) : Lp F p μ := (fieldMem A hA C hbound u).toLp _
omit [Fact (1 ≤ p)] in
private theorem fieldVal_ae (u : Lp E p μ) : fieldVal A hA C hbound u =ᵐ[μ] fun x => A x (u x) := MemLp.coeFn_toLp _

private def fieldLinear : Lp E p μ →ₗ[ℝ] Lp F p μ where
  toFun := fieldVal A hA C hbound
  map_add' u v := by
    apply Lp.ext
    filter_upwards [fieldVal_ae A hA C hbound (u + v), fieldVal_ae A hA C hbound u, fieldVal_ae A hA C hbound v, Lp.coeFn_add u v, Lp.coeFn_add (fieldVal A hA C hbound u) (fieldVal A hA C hbound v)] with x h1 h2 h3 h4 h5
    simp only [h1, h4, h5, Pi.add_apply, h2, h3, map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [fieldVal_ae A hA C hbound (c • u), fieldVal_ae A hA C hbound u, Lp.coeFn_smul c u, Lp.coeFn_smul c (fieldVal A hA C hbound u)] with x h1 h2 h3 h4
    simp only [h1, h3, h4, Pi.smul_apply, h2, map_smul, RingHom.id_apply]

/-- Pointwise action of an essentially bounded measurable field of operators. -/
def lpFieldMap : Lp E p μ →L[ℝ] Lp F p μ :=
  (fieldLinear A hA C hbound).mkContinuous C (by
    intro u
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [fieldVal_ae A hA C hbound u, fieldBound A C hbound u] with x hx hy
    simpa [fieldLinear, hx] using hy)

/-- The induced operator acts pointwise on representatives almost everywhere. -/
theorem lpFieldMap_ae (u : Lp E p μ) : lpFieldMap A hA C hbound u =ᵐ[μ] fun x => A x (u x) := fieldVal_ae A hA C hbound u

/-- The field bound controls the operator norm on `Lp`. -/
theorem lpFieldMap_norm : ‖(lpFieldMap A hA C hbound : Lp E p μ →L[ℝ] Lp F p μ)‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lpFieldMap_ae A hA C hbound u, fieldBound A C hbound u] with x hx hy
  simpa [hx] using hy

/-- A pointwise lower bound on the field gives the reverse norm estimate. -/
theorem norm_le_lpFieldMap_norm (u : Lp E p μ) (c : ℝ≥0)
    (hlower : ∀ᵐ x ∂μ, ∀ v : E, ‖v‖ ≤ (c : ℝ) * ‖A x v‖) :
    ‖u‖ ≤ (c : ℝ) * ‖lpFieldMap A hA C hbound u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hlower, lpFieldMap_ae A hA C hbound u] with x hx heq
  simpa only [heq] using hx (u x)

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
/-- The p-th power of an Lp norm is the integral of the pointwise p-th powers. -/
theorem norm_Lp_rpow_eq_integral (u : Lp E p μ)
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) :
    ‖u‖ ^ p.toReal = ∫ x, ‖u x‖ ^ p.toReal ∂μ := by
  have hnonneg : 0 ≤ ∫ x, ‖u x‖ ^ p.toReal ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hpReal : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm hp₀ hp_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _), ← Real.rpow_mul hnonneg,
    inv_mul_cancel₀ hpReal.ne', Real.rpow_one]

/-- The p-th power of the transformed norm is the integral of the
pointwise transformed p-th powers. -/
theorem norm_lpFieldMap_rpow (u : Lp E p μ) (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) :
    ‖lpFieldMap A hA C hbound u‖ ^ p.toReal = ∫ x, ‖A x (u x)‖ ^ p.toReal ∂μ := by
  rw [norm_Lp_rpow_eq_integral _ hp₀ hp_top]
  apply integral_congr_ae
  filter_upwards [lpFieldMap_ae A hA C hbound u] with x hx
  rw [hx]

end

end PLaplaceGenus
