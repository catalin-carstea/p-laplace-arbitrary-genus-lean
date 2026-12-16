import ExtensionDifferentiation
import ExtensionValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

open Function MeasureTheory Set Filter
open scoped ENNReal

namespace PLaplaceGenus

private theorem ae_pos_height :
    ∀ᵐ z ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ), 0 < z.1 := by
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
    ((measurableSet_Ioi (a := (0 : ℝ))).prod (MeasurableSet.univ (α := ℝ)))] with z hz
  exact hz.1

private theorem memLp_real_of_double_integral {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ∞)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g)
    (hfin : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal |g (t, y)| ^ p.toReal) < ∞) :
    MemLp g p ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)
  have hm : Measurable (fun z => ‖g z‖ₑ ^ p.toReal) :=
    ENNReal.continuous_rpow_const.measurable.comp hg.eNorm
  have hs : AEStronglyMeasurable g μ := hg.aestronglyMeasurable
  have h : (∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂μ) < ∞ := by
    rw [lintegral_prod _ hm.aemeasurable]
    simpa only [Real.eNorm_eq_ofReal_abs] using hfin
  change MemLp g p μ
  simpa [MemLp, hs, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ hpTop] using h

/-- The joint gradient belongs to bulk Lp whenever the boundary fractional
difference integral is finite. -/
theorem memLp_fderiv_boundaryMollify {p : ℝ≥0∞} (hp : 1 < p.toReal) (hpTop : p ≠ ∞)
    {f : ℝ → ℝ} (hmf : Measurable f) (hf : LocallyIntegrable f volume) (hfin : boundaryDifferenceIntegral p.toReal f < ∞) :
    MemLp (fderiv ℝ (uncurry (boundaryMollify f))) p
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp; linarith
  let F := uncurry (boundaryMollify f)
  let A : ℝ × ℝ → ℝ := fun z => fderiv ℝ F z (1, 0)
  let B : ℝ × ℝ → ℝ := fun z => fderiv ℝ F z (0, 1)
  have hmA := measurable_fderiv_apply_const ℝ F (1, 0)
  have hmB := measurable_fderiv_apply_const ℝ F (0, 1)
  obtain ⟨M, hM⟩ := boundaryMollify_derivatives_le hp
  obtain ⟨hB, hA⟩ := hM hmf hf
  have hpM : ENNReal.ofReal M ^ p.toReal * boundaryDifferenceIntegral p.toReal f < ∞ :=
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le
      ENNReal.ofReal_ne_top) hfin
  have hAmem := memLp_real_of_double_integral hp₀ hpTop hmA (by
    refine lt_of_eq_of_lt ?_ (hA.trans_lt hpM)
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    apply lintegral_congr
    intro y
    exact congrArg (fun v : ℝ => ENNReal.ofReal |v| ^ p.toReal)
      (fderiv_boundaryMollify_axes hf (z := (t, y)) ht).1)
  have hBmem := memLp_real_of_double_integral hp₀ hpTop hmB (by
    refine lt_of_eq_of_lt ?_ (hB.trans_lt hpM)
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    apply lintegral_congr
    intro y
    exact congrArg (fun v : ℝ => ENNReal.ofReal |v| ^ p.toReal)
      (fderiv_boundaryMollify_axes hf (z := (t, y)) ht).2)
  refine (hAmem.norm.add hBmem.norm).mono' (measurable_fderiv ℝ F).aestronglyMeasurable ?_
  filter_upwards [ae_pos_height] with z hz
  rw [Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  change ‖fderiv ℝ F z‖ ≤ |A z| + |B z|
  dsimp only [A, B, F]
  rw [(fderiv_boundaryMollify_axes hf hz).1, (fderiv_boundaryMollify_axes hf hz).2]
  exact norm_fderiv_boundaryMollify_le hf hz

private theorem lintegral_abs_rpow_lt_top_of_memLp {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hpTop : p ≠ ∞) {μ : Measure ℝ} {g : ℝ → ℝ} (hg : MemLp g p μ) :
    (∫⁻ t, ENNReal.ofReal |g t| ^ p.toReal ∂μ) < ∞ := by
  simpa only [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ hpTop,
    hg.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs] using hg.eLpNorm_lt_top

private theorem memLp_weighted_boundaryMollify {p : ℝ≥0∞} (hp : 1 < p.toReal) (hpTop : p ≠ ∞)
    {f η : ℝ → ℝ} (hmf : Measurable f) (hf : MemLp f p volume)
    (hmη : Measurable η) (hη : MemLp η p (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun z : ℝ × ℝ => η z.1 * boundaryMollify f z.1 z.2) p
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp; linarith
  have hm : Measurable (fun z : ℝ × ℝ => η z.1 * boundaryMollify f z.1 z.2) :=
    (hmη.comp measurable_fst).mul (measurable_boundaryMollify hmf)
  obtain ⟨M, hM⟩ := lintegral_weighted_boundaryMollify_value_le hp
  refine memLp_real_of_double_integral hp₀ hpTop hm ((hM hmf hmη).trans_lt ?_)
  exact ENNReal.mul_lt_top (lintegral_abs_rpow_lt_top_of_memLp hp₀ hpTop hη)
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp).le ENNReal.ofReal_ne_top)
      (lintegral_abs_rpow_lt_top_of_memLp hp₀ hpTop hf))

set_option maxHeartbeats 1200000 in
/-- After multiplication by a smooth compactly supported height cutoff,
the averaged extension and its joint derivative both belong to bulk Lp. -/
theorem boundaryMollify_cutoff_sobolevData {p : ℝ≥0∞} (hp : 1 < p.toReal) (hpTop : p ≠ ∞)
    {f η : ℝ → ℝ} (hmf : Measurable f) (hf : MemLp f p volume)
    (hfin : boundaryDifferenceIntegral p.toReal f < ∞)
    (hη : ContDiff ℝ 1 η) (hcomp : HasCompactSupport η) :
    let U : ℝ × ℝ → ℝ := fun z => η z.1 * boundaryMollify f z.1 z.2
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)
    (∀ z : ℝ × ℝ, 0 < z.1 → DifferentiableAt ℝ U z) ∧
      MemLp U p μ ∧ MemLp (fderiv ℝ U) p μ := by
  let F := uncurry (boundaryMollify f)
  let U : ℝ × ℝ → ℝ := fun z => η z.1 * F z
  let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hp₁ : 1 ≤ p := by
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top hpTop]
    simpa using hp.le
  have hfl : LocallyIntegrable f volume := hf.locallyIntegrable hp₁
  have hU (z : ℝ × ℝ) (hz : 0 < z.1) : HasFDerivAt U
      (η z.1 • fderiv ℝ F z + ((deriv η z.1) * F z) • P) z := by
    have h0 : HasFDerivAt (fun w : ℝ × ℝ => η w.1) (deriv η z.1 • P) z := by
      have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) P z := hasFDerivAt_fst
      have h := ((hη.differentiable one_ne_zero z.1).hasDerivAt.hasFDerivAt).comp z hfst
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv η z.1)).comp P =
          deriv η z.1 • P := by
        apply ContinuousLinearMap.ext
        intro v
        change P v * deriv η z.1 = deriv η z.1 * P v
        exact mul_comm _ _
      exact heq ▸ h
    have hF : HasFDerivAt F (fderiv ℝ F z) z :=
      (differentiableAt_boundaryMollify hfl hz).hasFDerivAt
    change HasFDerivAt ((fun q : ℝ × ℝ => η q.1) * F) _ z
    simpa only [smul_smul, mul_comm (F z)] using h0.mul hF
  have hηmem : MemLp η p (volume.restrict (Ioi (0 : ℝ))) :=
    hη.continuous.memLp_of_hasCompactSupport hcomp
  have hηdmem : MemLp (deriv η) p (volume.restrict (Ioi (0 : ℝ))) :=
    hη.continuous_deriv_one.memLp_of_hasCompactSupport hcomp.deriv
  refine ⟨fun z hz => (hU z hz).differentiableAt,
    memLp_weighted_boundaryMollify hp hpTop hmf hf hη.continuous.measurable hηmem, ?_⟩
  have hgrad := memLp_fderiv_boundaryMollify hp hpTop hmf hfl hfin
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuous hη.continuous
  have hgrad₁ : MemLp (fun z : ℝ × ℝ => η z.1 • fderiv ℝ F z) p μ := by
    refine hgrad.of_le_mul (c := C) ?_ (Eventually.of_forall fun z => ?_)
    · exact (((hη.continuous.measurable.comp measurable_fst).aestronglyMeasurable).smul
        (measurable_fderiv ℝ F).aestronglyMeasurable)
    · simpa only [norm_smul] using mul_le_mul_of_nonneg_right (hC z.1) (norm_nonneg (fderiv ℝ F z))
  have hgrad₂ : MemLp (fun z : ℝ × ℝ => ((deriv η z.1) * F z) • P) p μ := by
    have hval := memLp_weighted_boundaryMollify hp hpTop hmf hf
      hη.continuous_deriv_one.measurable hηdmem
    refine hval.of_le_mul (c := ‖P‖) (hval.aestronglyMeasurable.smul aestronglyMeasurable_const)
      (Eventually.of_forall fun z => ?_)
    change ‖((deriv η z.1) * F z) • P‖ ≤ ‖P‖ * ‖deriv η z.1 * F z‖
    rw [norm_smul, mul_comm]
  let G₁ : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun z => η z.1 • fderiv ℝ F z
  let G₂ : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun z => ((deriv η z.1) * F z) • P
  have hG₁ : MemLp G₁ p μ := hgrad₁
  have hG₂ : MemLp G₂ p μ := hgrad₂
  have hsum : MemLp ((fun z => ‖G₁ z‖) + (fun z => ‖G₂ z‖)) p μ :=
    MemLp.add hG₁.norm hG₂.norm
  change MemLp (fderiv ℝ U) p μ
  refine hsum.mono' (measurable_fderiv ℝ U).aestronglyMeasurable ?_
  filter_upwards [ae_pos_height] with z hz
  change ‖fderiv ℝ U z‖ ≤ ‖G₁ z‖ + ‖G₂ z‖
  have heq : fderiv ℝ U z = G₁ z + G₂ z := (hU z hz).fderiv
  rw [heq]
  exact norm_add_le _ _

end PLaplaceGenus
