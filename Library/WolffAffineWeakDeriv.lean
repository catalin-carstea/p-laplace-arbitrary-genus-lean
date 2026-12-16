import WolffAffineDilation
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

noncomputable section

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed affine dilation transports each weak derivative by the exact
scalar factor, for vector-valued fields as well as scalar functions. -/
theorem hasWeakFDerivOn_comp_affineDilation
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : h ≠ 0)
    (hMap : MapsTo (affineDilation x₀ h) U V)
    {f : E → F} {D : E → E →L[ℝ] F} (hf : HasWeakFDerivOn volume V f D) :
    HasWeakFDerivOn volume U (f ∘ affineDilation x₀ h)
      (fun x => h • D (affineDilation x₀ h x)) := by
  let T := affineDilation x₀ h
  have ht : ContDiffOn ℝ 1 T U := (contDiff_affineDilation x₀ h).contDiffOn.of_le (by simp)
  have hdet (x : E) (_ : x ∈ U) : (fderiv ℝ T x).det ≠ 0 := by
    change (fderiv ℝ (affineDilation x₀ h) x).det ≠ 0
    rw [(hasFDerivAt_affineDilation x₀ h x).fderiv, affineDilation_det]
    exact pow_ne_zero _ hh
  have hr := hf.comp_contDiffOn_diffeo ht hdet hMap
  refine hr.congr_ae_deriv (Eventually.of_forall fun x => ?_)
  change (D (T x)).comp (fderiv ℝ (affineDilation x₀ h) x) = h • D (T x)
  rw [(hasFDerivAt_affineDilation x₀ h x).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change D (T x) (h • v) = h • D (T x) v
  exact map_smul _ _ _

omit [NormedSpace ℝ F] in
/-- Pulling back a vector-valued L² class gives a genuine L² representative
on the dilated domain. -/
theorem memLp_affineDilation_vector
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : h ≠ 0)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    {f : E → F} (hf : MemLp f 2 ((volume : Measure E).restrict V)) :
    MemLp (f ∘ affineDilation x₀ h) 2 ((volume : Measure E).restrict U) := by
  let m := ENNReal.ofReal (h ^ 2)
  have hm : m ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hh)).ne'
  have hm' : m ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have heq := affineDilation_volume_image x₀ h hh U U.isOpen.measurableSet
  rw [hImage] at heq
  have hf' : MemLp f 2 (Measure.map (affineDilation x₀ h)
      (m • (volume : Measure E).restrict U)) := heq.symm ▸ hf
  have hp := hf'.comp_of_map (contDiff_affineDilation x₀ h).continuous.measurable.aemeasurable
  have hs := hp.smul_measure (ENNReal.inv_ne_top.mpr hm)
  rwa [smul_smul, ENNReal.inv_mul_cancel hm hm', one_smul] at hs

omit [NormedSpace ℝ F] in
/-- In two dimensions, the Lebesgue L² norm of the pullback scales by h⁻¹,
including when the field takes values in an iterated derivative space. -/
theorem eLpNorm_two_affineDilation_vector
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : 0 < h)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    {f : E → F} (hf : MemLp f 2 ((volume : Measure E).restrict V)) :
    (eLpNorm f 2 ((volume : Measure E).restrict V)).toReal =
      h * (eLpNorm (f ∘ affineDilation x₀ h) 2 ((volume : Measure E).restrict U)).toReal := by
  let T := affineDilation x₀ h
  let ν := (volume : Measure E).restrict U
  let m := ENNReal.ofReal (h ^ 2)
  have hμ : Measure.map T (m • ν) = (volume : Measure E).restrict V := by
    rw [affineDilation_volume_image x₀ h hh.ne' U U.isOpen.measurableSet, hImage]
  have huMap : MemLp f 2 (Measure.map T (m • ν)) := hμ.symm ▸ hf
  have hT : AEMeasurable T (m • ν) :=
    (contDiff_affineDilation x₀ h).continuous.measurable.aemeasurable
  have hExp : (1 / (2 : ℝ≥0∞)).toReal = (1 / (2 : ℝ)) := by norm_num
  have hm : m ^ (1 / (2 : ℝ)) = ENNReal.ofReal h := by
    change ENNReal.ofReal (h ^ 2) ^ (1 / (2 : ℝ)) = _
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg h) (by norm_num),
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_pos hh]
  change (eLpNorm f 2 ((volume : Measure E).restrict V)).toReal =
    h * (eLpNorm (f ∘ T) 2 ν).toReal
  rw [← hμ, eLpNorm_map_measure huMap.aestronglyMeasurable hT,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
      (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num) m,
    hExp, hm, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.hasWeakFDerivOn_comp_affineDilation
#print axioms PLaplaceGenus.Wolff.eLpNorm_two_affineDilation_vector
