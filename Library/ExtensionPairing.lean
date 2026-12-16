import ExtensionKernel
import Mathlib.Analysis.Convolution

open Function MeasureTheory Set Filter
open scoped Topology
namespace PLaplaceGenus

theorem boundaryMollify_zero (f : ℝ → ℝ) (y : ℝ) : boundaryMollify f 0 y = f y := by
  simp only [boundaryMollify, zero_mul, add_zero]
  rw [integral_mul_const, boundaryExtensionKernel_integral, one_mul]


private theorem continuous_translated_pairing {f ψ : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Continuous (fun a : ℝ => ∫ y : ℝ, f y * ψ (y - a)) := by
  have hc' : HasCompactSupport (fun x : ℝ => ψ (-x)) := by simpa using (hc.comp_smul (c := (-1 : ℝ)) (by norm_num))
  have h := hc'.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (hψ.comp continuous_neg)
  convert h using 1
  ext a
  simp only [MeasureTheory.convolution_def, neg_sub]
  rfl


private theorem averaged_translated_pairing_tendsto {f ψ : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun t : ℝ => ∫ s in Ioo (0 : ℝ) 1, boundaryExtensionKernel s *
      (∫ y : ℝ, f y * ψ (y - t * s))) (𝓝 0)
      (𝓝 (∫ y : ℝ, f y * ψ y)) := by
  let H : ℝ → ℝ := fun a => ∫ y : ℝ, f y * ψ (y - a)
  have hH : Continuous H := continuous_translated_pairing hf hψ hc
  have hfun : Continuous (fun z : ℝ × ℝ => boundaryExtensionKernel z.2 * H (z.1 * z.2)) := by
    exact ((boundaryExtensionKernel_contDiff (n := 1)).continuous.comp continuous_snd).mul
      (hH.comp (continuous_fst.mul continuous_snd))
  have havg : Continuous (fun t : ℝ => ∫ s in Ioo (0 : ℝ) 1,
      boundaryExtensionKernel s * H (t * s)) := by
    simp_rw [restrict_Ioo_eq_restrict_Icc]
    exact continuous_parametric_integral_of_continuous hfun isCompact_Icc
  have h0 : (∫ s in Ioo (0 : ℝ) 1, boundaryExtensionKernel s * H (0 * s)) =
      (∫ y : ℝ, f y * ψ y) := by
    simp only [zero_mul]
    rw [integral_mul_const, boundaryExtensionKernel_integral, one_mul]
    simp [H]
  simpa only [h0] using havg.tendsto 0

/-- Move the smoothing in a boundary pairing from the data to the test function. -/
theorem boundaryMollify_integral_mul_eq {f ψ : ℝ → ℝ} (hmf : Measurable f)
    (hf : LocallyIntegrable f volume) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (t : ℝ) :
    (∫ y : ℝ, boundaryMollify f t y * ψ y) =
      ∫ s in Ioo (0 : ℝ) 1, boundaryExtensionKernel s * (∫ y : ℝ, f y * ψ (y - t * s)) := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let ρ := boundaryExtensionKernel
  let J : ℝ × ℝ → ℝ := fun z => ρ z.1 * f (z.2 + t * z.1) * ψ z.2
  let F : ℝ → ℝ → ℝ := fun s y => ρ s * f y * ψ (y - t * s)
  have hρ := (boundaryExtensionKernel_contDiff (n := 1)).continuous
  have hmJ : Measurable J :=
    ((hρ.measurable.comp measurable_fst).mul (hmf.comp
      (measurable_snd.add (measurable_const.mul measurable_fst)))).mul
      (hψ.measurable.comp measurable_snd)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hρ.continuousOn
  have hD₀ : 0 ≤ D := (norm_nonneg (ρ 0)).trans (hD 0 (by norm_num))
  let K : Set ℝ := Metric.closedBall 0 (R + |t|)
  let W : ℝ → ℝ := K.indicator (fun y => D * C * ‖f y‖)
  have hW : Integrable W volume := by
    apply (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    exact (hf.integrableOn_isCompact (isCompact_closedBall (0 : ℝ) (R + |t|))).norm.const_mul _
  have hpoint {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (y : ℝ) : ‖F s y‖ ≤ W y := by
    by_cases hy : y ∈ K
    · rw [show W y = D * C * ‖f y‖ from indicator_of_mem hy _]
      dsimp only [F]
      rw [norm_mul, norm_mul, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hD _ (Ioo_subset_Icc_self hs))
        (hC _) (norm_nonneg _) hD₀) (norm_nonneg _)
    · have hnot : y - t * s ∉ tsupport ψ := by
        intro hh
        apply hy
        have hh' := hR hh
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh'
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        calc
          |y| = |(y - t * s) + t * s| := by rw [sub_add_cancel]
          _ ≤ |y - t * s| + |t * s| := abs_add_le _ _
          _ ≤ R + |t| := by
            rw [abs_mul, abs_of_pos hs.1]
            exact add_le_add hh' (mul_le_of_le_one_right (abs_nonneg _) hs.2.le)
      simp [F, image_eq_zero_of_notMem_tsupport hnot, show W y = 0 from indicator_of_notMem hy _]
  have hF {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : Integrable (F s) volume :=
    hW.mono' (((hmf.const_mul (ρ s)).mul
      (hψ.measurable.comp (measurable_id.sub measurable_const))).aestronglyMeasurable)
      (Eventually.of_forall (hpoint hs))
  have hshift (s y : ℝ) : F s (y + t * s) = J (s, y) := by
    simp [F, J]
  have hJi : Integrable J (ν.prod volume) := by
    refine (integrable_prod_iff hmJ.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
      have hh := ((measurePreserving_add_right (volume : Measure ℝ) (t * s)).integrable_comp_emb
        (MeasurableEquiv.addRight (t * s)).measurableEmbedding).2 (hF hs)
      have heq : F s ∘ (fun y => y + t * s) = fun y => J (s, y) := funext (hshift s)
      exact heq ▸ hh
    · refine (integrable_const (∫ y, W y)).mono'
        (hmJ.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc
        _ = ∫ y, ‖F s (y + t * s)‖ := by simp_rw [hshift]
        _ = ∫ y, ‖F s y‖ := integral_add_right_eq_self (fun y => ‖F s y‖) (t * s)
        _ ≤ _ := integral_mono (hF hs).norm hW (hpoint hs)
  calc
    _ = ∫ y, ∫ s, J (s, y) ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change (∫ s, (ρ s * f (y + t * s)) ∂ν) * ψ y = _
        exact (integral_mul_const _ _).symm
    _ = ∫ s, (∫ y, J (s, y)) ∂ν := (integral_integral_swap hJi).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun s => calc
        _ = ∫ y, F s (y + t * s) := by simp_rw [hshift]
        _ = ∫ y, F s y := integral_add_right_eq_self (F s) (t * s)
        _ = _ := by
          simp_rw [F, mul_assoc]
          exact integral_const_mul _ _

/-- Testing a mollified slice against a compactly supported continuous function
recovers the prescribed boundary pairing as the height tends to zero. -/
theorem tendsto_boundaryMollify_integral_mul {f ψ : ℝ → ℝ} (hmf : Measurable f)
    (hf : LocallyIntegrable f volume) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun t => ∫ y : ℝ, boundaryMollify f t y * ψ y) (𝓝 0)
      (𝓝 (∫ y : ℝ, f y * ψ y)) := by
  simp_rw [boundaryMollify_integral_mul_eq hmf hf hψ hc]
  exact averaged_translated_pairing_tendsto hf hψ hc

end PLaplaceGenus
