import ReflectionDerivativeScaling
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open Set MeasureTheory
open scoped Topology
namespace PLaplaceGenus

/-- Exact half-line change of variables for both reflected scales. -/
theorem reflection_square_integral_scales (f : ℝ → ℝ) :
    (∫ t in Iic (0 : ℝ), f (-t) ^ 2) = ∫ t in Ioi (0 : ℝ), f t ^ 2 ∧
    (∫ t in Iic (0 : ℝ), f (-(2 * t)) ^ 2) = (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), f t ^ 2 := by
  constructor
  · simpa using integral_comp_neg_Iic 0 (fun t => f t ^ 2)
  · have hn := integral_comp_neg_Iic 0 (fun t => f (2 * t) ^ 2)
    have hs := integral_comp_mul_left_Ioi (fun t => f t ^ 2) 0 (by norm_num : (0 : ℝ) < 2)
    simp only [neg_zero] at hn
    simp only [mul_zero, smul_eq_mul] at hs
    calc
      _ = ∫ t in Iic (0 : ℝ), f (2 * (-t)) ^ 2 := by
        apply integral_congr_ae
        filter_upwards with t
        congr 1
        ring
      _ = ∫ t in Ioi (0 : ℝ), f (2 * t) ^ 2 := hn
      _ = _ := by simpa using hs

/-- The squared negative-half-line reflection is bounded by 22 times the
positive-half-line squared norm, once the two sides are integrable. -/
theorem reflection_negative_square_bound (f : ℝ → ℝ)
    (h₁ : IntegrableOn (fun t => f (-t) ^ 2) (Iic 0) volume)
    (h₂ : IntegrableOn (fun t => f (-(2 * t)) ^ 2) (Iic 0) volume)
    (hR : IntegrableOn (fun t => (3 * f (-t) - 2 * f (-(2 * t))) ^ 2) (Iic 0) volume) :
    (∫ t in Iic (0 : ℝ), (3 * f (-t) - 2 * f (-(2 * t))) ^ 2) ≤
      22 * ∫ t in Ioi (0 : ℝ), f t ^ 2 := by
  have hsum : IntegrableOn (fun t => 18 * f (-t) ^ 2 + 8 * f (-(2 * t)) ^ 2) (Iic 0) volume :=
    (h₁.const_mul 18).add (h₂.const_mul 8)
  have hm : (∫ t in Iic (0 : ℝ), (3 * f (-t) - 2 * f (-(2 * t))) ^ 2) ≤
      ∫ t in Iic (0 : ℝ), 18 * f (-t) ^ 2 + 8 * f (-(2 * t)) ^ 2 := by
    apply integral_mono_ae hR hsum
    filter_upwards with t
    nlinarith [sq_nonneg (3 * f (-t) + 2 * f (-(2 * t)))]
  rw [integral_add (h₁.const_mul 18) (h₂.const_mul 8), integral_const_mul, integral_const_mul,
    (reflection_square_integral_scales f).1, (reflection_square_integral_scales f).2] at hm
  nlinarith

/-- Negation carries positive-half-line integrability to the reflected half-line. -/
theorem integrableOn_reflect_Iic (F : ℝ → ℝ) (hF : IntegrableOn F (Ioi 0) volume) :
    IntegrableOn (fun t => F (-t)) (Iic 0) volume := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding (f := F) (s := Ioi (0 : ℝ))
  have hi : IntegrableOn (fun t => F (-t)) (Iio 0) volume := by
    apply h.mpr at hF
    simpa only [Function.comp_def, neg_preimage, neg_Ioi, neg_zero] using hF
  exact (integrableOn_Iic_iff_integrableOn_Iio (f := fun t => F (-t)) (b := (0 : ℝ))).mpr hi

/-- The negative-side square bound follows from just the positive-side L²
hypothesis for a continuous function. -/
theorem reflection_negative_square_bound_of_L2 (f : ℝ → ℝ) (hf : Continuous f)
    (hpos : IntegrableOn (fun t => f t ^ 2) (Ioi 0) volume) :
    (∫ t in Iic (0 : ℝ), (3 * f (-t) - 2 * f (-(2 * t))) ^ 2) ≤
      22 * ∫ t in Ioi (0 : ℝ), f t ^ 2 := by
  have h₁ : IntegrableOn (fun t => f (-t) ^ 2) (Iic 0) volume :=
    integrableOn_reflect_Iic (fun t => f t ^ 2) hpos
  have hpos₂ : IntegrableOn (fun t => f (2 * t) ^ 2) (Ioi 0) volume := by
    apply (integrableOn_Ioi_comp_mul_left_iff (fun t => f t ^ 2) 0 (by norm_num : (0 : ℝ) < 2)).2
    simpa using hpos
  have h₂ : IntegrableOn (fun t => f (-(2 * t)) ^ 2) (Iic 0) volume := by
    have h := integrableOn_reflect_Iic (fun t => f (2 * t) ^ 2) hpos₂
    simpa only [mul_neg] using h
  have ha : MemLp (fun t => f (-t)) 2 (volume.restrict (Iic 0)) :=
    (memLp_two_iff_integrable_sq ((hf.comp continuous_neg).aestronglyMeasurable)).2 h₁
  have hb : MemLp (fun t => f (-(2 * t))) 2 (volume.restrict (Iic 0)) := by
    have hcont : Continuous (fun t : ℝ => f (-(2 * t))) := by fun_prop
    exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 h₂
  have hc : MemLp (fun t => 3 * f (-t) - 2 * f (-(2 * t))) 2 (volume.restrict (Iic 0)) :=
    (ha.const_mul 3).sub (hb.const_mul 2)
  have hR : IntegrableOn (fun t => (3 * f (-t) - 2 * f (-(2 * t))) ^ 2) (Iic 0) volume :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).1 hc
  exact reflection_negative_square_bound f h₁ h₂ hR

/-- The two reflected terms are L² on the negative half-line whenever
the original continuous function is L² on the positive half-line. -/
theorem reflection_two_scale_integrable (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) (hpos : IntegrableOn (fun t => f t ^ 2) (Ioi 0) volume) :
    IntegrableOn (fun t => (a * f (-t) + b * f (-(2 * t))) ^ 2) (Iic 0) volume := by
  have h₁ : IntegrableOn (fun t => f (-t) ^ 2) (Iic 0) volume :=
    integrableOn_reflect_Iic (fun t => f t ^ 2) hpos
  have hpos₂ : IntegrableOn (fun t => f (2 * t) ^ 2) (Ioi 0) volume := by
    apply (integrableOn_Ioi_comp_mul_left_iff (fun t => f t ^ 2) 0 (by norm_num : (0 : ℝ) < 2)).2
    simpa using hpos
  have h₂ : IntegrableOn (fun t => f (-(2 * t)) ^ 2) (Iic 0) volume := by
    have h := integrableOn_reflect_Iic (fun t => f (2 * t) ^ 2) hpos₂
    simpa only [mul_neg] using h
  have ha : MemLp (fun t => f (-t)) 2 (volume.restrict (Iic 0)) :=
    (memLp_two_iff_integrable_sq ((hf.comp continuous_neg).aestronglyMeasurable)).2 h₁
  have hb : MemLp (fun t => f (-(2 * t))) 2 (volume.restrict (Iic 0)) := by
    have hcont : Continuous (fun t : ℝ => f (-(2 * t))) := by fun_prop
    exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 h₂
  have hc : MemLp (fun t => a * f (-t) + b * f (-(2 * t))) 2 (volume.restrict (Iic 0)) :=
    (ha.const_mul a).add (hb.const_mul b)
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).1 hc

#print axioms reflection_two_scale_integrable

/-- General two-scale L² reflection estimate. It applies to the value,
first derivative, and second derivative by choosing their chain-rule coefficients. -/
theorem reflection_two_scale_square_bound (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) (hpos : IntegrableOn (fun t => f t ^ 2) (Ioi 0) volume) :
    (∫ t in Iic (0 : ℝ), (a * f (-t) + b * f (-(2 * t))) ^ 2) ≤
      (2 * a ^ 2 + b ^ 2) * ∫ t in Ioi (0 : ℝ), f t ^ 2 := by
  have h₁ : IntegrableOn (fun t => f (-t) ^ 2) (Iic 0) volume :=
    integrableOn_reflect_Iic (fun t => f t ^ 2) hpos
  have hpos₂ : IntegrableOn (fun t => f (2 * t) ^ 2) (Ioi 0) volume := by
    apply (integrableOn_Ioi_comp_mul_left_iff (fun t => f t ^ 2) 0 (by norm_num : (0 : ℝ) < 2)).2
    simpa using hpos
  have h₂ : IntegrableOn (fun t => f (-(2 * t)) ^ 2) (Iic 0) volume := by
    have h := integrableOn_reflect_Iic (fun t => f (2 * t) ^ 2) hpos₂
    simpa only [mul_neg] using h
  have ha : MemLp (fun t => f (-t)) 2 (volume.restrict (Iic 0)) :=
    (memLp_two_iff_integrable_sq ((hf.comp continuous_neg).aestronglyMeasurable)).2 h₁
  have hb : MemLp (fun t => f (-(2 * t))) 2 (volume.restrict (Iic 0)) := by
    have hcont : Continuous (fun t : ℝ => f (-(2 * t))) := by fun_prop
    exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 h₂
  have hc : MemLp (fun t => a * f (-t) + b * f (-(2 * t))) 2 (volume.restrict (Iic 0)) :=
    (ha.const_mul a).add (hb.const_mul b)
  have hR : IntegrableOn (fun t => (a * f (-t) + b * f (-(2 * t))) ^ 2) (Iic 0) volume :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).1 hc
  have hsum : IntegrableOn (fun t => (2 * a ^ 2) * f (-t) ^ 2 + (2 * b ^ 2) * f (-(2 * t)) ^ 2) (Iic 0) volume :=
    (h₁.const_mul _).add (h₂.const_mul _)
  have hm : (∫ t in Iic (0 : ℝ), (a * f (-t) + b * f (-(2 * t))) ^ 2) ≤
      ∫ t in Iic (0 : ℝ), (2 * a ^ 2) * f (-t) ^ 2 + (2 * b ^ 2) * f (-(2 * t)) ^ 2 := by
    apply integral_mono_ae hR hsum
    filter_upwards with t
    nlinarith [sq_nonneg (a * f (-t) - b * f (-(2 * t)))]
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _), integral_const_mul, integral_const_mul,
    (reflection_square_integral_scales f).1, (reflection_square_integral_scales f).2] at hm
  nlinarith

#print axioms reflection_two_scale_square_bound
#print axioms integrableOn_reflect_Iic
#print axioms reflection_negative_square_bound_of_L2
#print axioms reflection_square_integral_scales
#print axioms reflection_negative_square_bound
end PLaplaceGenus
