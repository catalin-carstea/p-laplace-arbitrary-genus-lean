import TauCeti.Analysis.Complex.Pompeiu.Basic
import CauchyTransformModulusKernel

open MeasureTheory Set Metric Function

namespace PLaplaceGenus

/-- The constant in the modulus of continuity. -/
noncomputable def cauchyModulusConst (R M : ℝ) : ℝ :=
  10 * Real.pi * (1 + Real.log (M + R + 1))

theorem integrableOn_sub_inv_closedBall {z c : ℂ} {R M : ℝ} (hR : 0 ≤ R) (hz : ‖z - c‖ ≤ M) :
    IntegrableOn (fun w : ℂ => (z - w)⁻¹) (closedBall c R) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  obtain ⟨-, J⟩ := piece_small_eq (M + R + 1) (by linarith)
  have K := radial_integrable_complex _ z J
  refine K.integrableOn.mono' ?_ ?_
  · exact (Measurable.aestronglyMeasurable (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun w hw => ?_)
    have hw' : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
    have hlt : ‖w - z‖ < M + R + 1 := by
      calc ‖w - z‖ = ‖(w - c) - (z - c)‖ := by congr 1; ring
        _ ≤ ‖w - c‖ + ‖z - c‖ := norm_sub_le _ _
        _ < M + R + 1 := by linarith
    rw [indicator_of_mem (show ‖w - z‖ ∈ Iio (M + R + 1) from hlt), norm_inv, norm_sub_rev]

/-- **Modulus of continuity of the Cauchy transform of bounded compactly supported data.**
For `f : ℂ → ℂ` a.e. strongly measurable with `‖f‖ ≤ K` and `support f ⊆ closedBall c R`, and
`z z'` with `‖z - c‖ ≤ M`, `h = ‖z - z'‖ ∈ (0, 1/2]`. -/
theorem norm_cauchyTransform_sub_le {f : ℂ → ℂ} {c z z' : ℂ} {R M K h : ℝ}
    (hf : AEStronglyMeasurable f volume) (hK : ∀ w, ‖f w‖ ≤ K)
    (hsupp : support f ⊆ closedBall c R) (hR : 0 < R) (hz : ‖z - c‖ ≤ M)
    (hh : ‖z - z'‖ = h) (h0 : 0 < h) (h1 : h ≤ 1 / 2) :
    ‖TauCeti.cauchyTransform f z - TauCeti.cauchyTransform f z'‖ ≤
      Real.pi⁻¹ * K * cauchyModulusConst R M * h * (1 + |Real.log h|) := by
  have hz' : ‖z' - c‖ ≤ M + h := by
    calc ‖z' - c‖ = ‖(z - c) - (z - z')‖ := by congr 1; ring
      _ ≤ ‖z - c‖ + ‖z - z'‖ := norm_sub_le _ _
      _ ≤ M + h := by rw [hh]; linarith
  have i1 := integrableOn_sub_inv_closedBall (z := z) hR.le hz
  have i2 := integrableOn_sub_inv_closedBall (z := z') hR.le hz'
  have hint : ∀ {y : ℂ}, IntegrableOn (fun w : ℂ => (y - w)⁻¹) (closedBall c R) →
      IntegrableOn (fun w : ℂ => (y - w)⁻¹ • f w) (closedBall c R) := by
    intro y iy
    refine (iy.norm.const_mul K).mono' ?_ ?_
    · exact (Measurable.aestronglyMeasurable
        (by fun_prop : Measurable fun w : ℂ => (y - w)⁻¹)).smul hf.restrict
    · refine ae_of_all _ fun w => ?_
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK w) (norm_nonneg _)
  have hset : ∀ y : ℂ, ∫ w, (y - w)⁻¹ • f w = ∫ w in closedBall c R, (y - w)⁻¹ • f w := by
    intro y
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro w hw
    rw [notMem_support.mp (fun h ↦ hw (hsupp h)), smul_zero]
  have hdiff : TauCeti.cauchyTransform f z - TauCeti.cauchyTransform f z' =
      (Real.pi : ℂ)⁻¹ • ∫ w in closedBall c R, ((z - w)⁻¹ - (z' - w)⁻¹) • f w := by
    simp only [TauCeti.cauchyTransform_apply, hset, ← smul_sub]
    congr 1
    rw [← integral_sub (hint i1) (hint i2)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [smul_eq_mul]
    ring
  rw [hdiff, TauCeti.norm_pi_inv_smul]
  have hkd : IntegrableOn (fun w : ℂ => ‖(z - w)⁻¹ - (z' - w)⁻¹‖) (closedBall c R) :=
    (i1.sub i2).norm
  have hb : ‖∫ w in closedBall c R, ((z - w)⁻¹ - (z' - w)⁻¹) • f w‖ ≤
      ∫ w in closedBall c R, K * ‖(z - w)⁻¹ - (z' - w)⁻¹‖ := by
    refine norm_integral_le_of_norm_le (hkd.const_mul K) (ae_of_all _ fun w => ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK w) (norm_nonneg _)
  have hKnn : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  rw [integral_const_mul] at hb
  have hker := kernel_integral_le (c := c) (z := z) (z' := z') hR hz hh h0 h1
  have hπ : 0 < Real.pi⁻¹ := by positivity
  calc Real.pi⁻¹ * ‖∫ w in closedBall c R, ((z - w)⁻¹ - (z' - w)⁻¹) • f w‖
      ≤ Real.pi⁻¹ * (K * ∫ w in closedBall c R, ‖(z - w)⁻¹ - (z' - w)⁻¹‖) :=
        mul_le_mul_of_nonneg_left hb hπ.le
    _ ≤ Real.pi⁻¹ * (K * (cauchyModulusConst R M * h * (1 + |Real.log h|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hker hKnn) hπ.le
    _ = _ := by ring

end PLaplaceGenus
