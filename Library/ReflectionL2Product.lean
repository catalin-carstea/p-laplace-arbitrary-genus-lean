import ReflectionL2Scaling
import Mathlib.MeasureTheory.Integral.Prod

open Set MeasureTheory
open scoped Topology
namespace PLaplaceGenus

/-- Fubini lifts the exact two-scale normal-line estimate to a full flat
half-space, once the positive and reflected squared integrands are integrable. -/
theorem reflection_two_scale_product_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {ν : Measure E} [SFinite ν]
    (f : ℝ × E → ℝ) (hf : Continuous f) (a b : ℝ)
    (hpos : Integrable (fun z => f z ^ 2) ((volume.restrict (Ioi 0)).prod ν))
    (hneg : Integrable (fun z : ℝ × E => (a * f (-z.1,z.2) + b * f (-(2 * z.1),z.2)) ^ 2)
      ((volume.restrict (Iic 0)).prod ν)) :
    (∫ z : ℝ × E, (a * f (-z.1,z.2) + b * f (-(2 * z.1),z.2)) ^ 2 ∂((volume.restrict (Iic 0)).prod ν)) ≤
      (2 * a ^ 2 + b ^ 2) * ∫ z : ℝ × E, f z ^ 2 ∂((volume.restrict (Ioi 0)).prod ν) := by
  rw [integral_prod_symm _ hneg, integral_prod_symm _ hpos, ← integral_const_mul]
  apply integral_mono_ae hneg.integral_prod_right (hpos.integral_prod_right.const_mul _)
  filter_upwards [hpos.prod_left_ae] with x hx
  have hcont : Continuous (fun t : ℝ => f (t,x)) := hf.comp (continuous_id.prodMk continuous_const)
  exact reflection_two_scale_square_bound (fun t => f (t,x)) hcont a b hx

/-- Positive-side L² integrability implies product-space integrability of the
two reflected scales on the negative side. -/
theorem reflection_two_scale_product_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [SFinite ν]
    (f : ℝ × E → ℝ) (hf : Continuous f) (a b : ℝ)
    (hpos : Integrable (fun z => f z ^ 2) ((volume.restrict (Ioi 0)).prod ν)) :
    Integrable (fun z : ℝ × E => (a * f (-z.1,z.2) + b * f (-(2 * z.1),z.2)) ^ 2)
      ((volume.restrict (Iic 0)).prod ν) := by
  let R : ℝ × E → ℝ := fun z => (a * f (-z.1,z.2) + b * f (-(2 * z.1),z.2)) ^ 2
  let P : ℝ × E → ℝ := fun z => f z ^ 2
  let μneg := volume.restrict (Iic (0 : ℝ))
  let μpos := volume.restrict (Ioi (0 : ℝ))
  let C := 2 * a ^ 2 + b ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hRcont : Continuous R := by dsimp [R]; fun_prop
  have hRmeas : AEStronglyMeasurable R (μneg.prod ν) := hRcont.aestronglyMeasurable
  apply (integrable_prod_iff' hRmeas).2
  constructor
  · filter_upwards [hpos.prod_left_ae] with x hx
    have hcont : Continuous (fun t : ℝ => f (t,x)) := hf.comp (continuous_id.prodMk continuous_const)
    exact reflection_two_scale_integrable (fun t => f (t,x)) hcont a b hx
  · have hmeas : AEStronglyMeasurable (fun x => ∫ t, ‖R (t,x)‖ ∂μneg) ν :=
      hRcont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    have hint : Integrable (fun x => C * ∫ t, P (t,x) ∂μpos) ν := hpos.integral_prod_right.const_mul C
    apply hint.mono_nonneg hmeas
    · filter_upwards with x
      exact integral_nonneg (fun t => norm_nonneg _)
    · filter_upwards [hpos.prod_left_ae] with x hx
      have hcont : Continuous (fun t : ℝ => f (t,x)) := hf.comp (continuous_id.prodMk continuous_const)
      have hb := reflection_two_scale_square_bound (fun t => f (t,x)) hcont a b hx
      have he (t : ℝ) : ‖R (t,x)‖ = R (t,x) := by
        dsimp [R]
        exact abs_of_nonneg (sq_nonneg _)
      simp_rw [he]
      exact hb

/-- Full half-space two-scale estimate from the positive L² hypothesis alone. -/
theorem reflection_two_scale_product_bound_of_L2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [SFinite ν]
    (f : ℝ × E → ℝ) (hf : Continuous f) (a b : ℝ)
    (hpos : Integrable (fun z => f z ^ 2) ((volume.restrict (Ioi 0)).prod ν)) :
    (∫ z : ℝ × E, (a * f (-z.1,z.2) + b * f (-(2 * z.1),z.2)) ^ 2 ∂((volume.restrict (Iic 0)).prod ν)) ≤
      (2 * a ^ 2 + b ^ 2) * ∫ z : ℝ × E, f z ^ 2 ∂((volume.restrict (Ioi 0)).prod ν) :=
  reflection_two_scale_product_bound f hf a b hpos (reflection_two_scale_product_integrable f hf a b hpos)

/-- Total positive-plus-negative half-space squared energy estimate for a
two-scale extension. The constants include the unchanged positive side. -/
theorem reflection_two_scale_total_product_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [SFinite ν]
    (f : ℝ × E → ℝ) (hf : Continuous f) (a b : ℝ)
    (hpos : Integrable (fun z => f z ^ 2) ((volume.restrict (Ioi 0)).prod ν)) :
    (∫ z : ℝ × E, f z ^ 2 ∂((volume.restrict (Ioi 0)).prod ν)) +
      (∫ z : ℝ × E, (a * f (-z.1,z.2) + b * f (-(2 * z.1),z.2)) ^ 2 ∂((volume.restrict (Iic 0)).prod ν)) ≤
      (1 + 2 * a ^ 2 + b ^ 2) * ∫ z : ℝ × E, f z ^ 2 ∂((volume.restrict (Ioi 0)).prod ν) := by
  have h := reflection_two_scale_product_bound_of_L2 f hf a b hpos
  nlinarith

#print axioms reflection_two_scale_total_product_bound

#print axioms reflection_two_scale_product_integrable
#print axioms reflection_two_scale_product_bound_of_L2

#print axioms reflection_two_scale_product_bound
end PLaplaceGenus
