import CauchyKernelIntegralNormTruncation

open MeasureTheory Set Metric ENNReal

namespace PLaplaceGenus

theorem truncKernel_eq_zero_of_lt {ε : ℝ} (hε : 0 < ε) {z w : ℂ} (h : ‖z - w‖ < ε / 2) :
    truncKernel ε z w = 0 := by
  have : cutoff (‖z - w‖ / ε) = 1 := by
    refine cutoff_of_le ?_
    rw [div_le_iff₀ hε]; linarith
  unfold truncKernel; rw [this]; simp

theorem continuous_truncKernel {ε : ℝ} (hε : 0 < ε) :
    Continuous (Function.uncurry (truncKernel ε)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z, w⟩
  by_cases hzw : z = w
  · subst hzw
    have hopen : IsOpen {p : ℂ × ℂ | ‖p.1 - p.2‖ < ε / 2} :=
      isOpen_lt (by fun_prop) continuous_const
    have hmem : ((z, z) : ℂ × ℂ) ∈ {p : ℂ × ℂ | ‖p.1 - p.2‖ < ε / 2} := by
      show ‖z - z‖ < ε / 2
      rw [sub_self, norm_zero]; positivity
    have h : Function.uncurry (truncKernel ε) =ᶠ[nhds ((z, z) : ℂ × ℂ)] fun _ => (0 : ℂ) := by
      filter_upwards [hopen.mem_nhds hmem] with p hp
      exact truncKernel_eq_zero_of_lt hε hp
    exact continuousAt_const.congr h.symm
  · have hc : Continuous fun p : ℂ × ℂ => cutoff (‖p.1 - p.2‖ / ε) :=
      cutoff_continuous.comp (by fun_prop)
    unfold truncKernel Function.uncurry
    have hc' : Continuous fun p : ℂ × ℂ => (1 : ℂ) - (cutoff (‖p.1 - p.2‖ / ε) : ℂ) :=
      continuous_const.sub (Complex.continuous_ofReal.comp hc)
    refine ContinuousAt.mul hc'.continuousAt (ContinuousAt.inv₀ (by fun_prop) ?_)
    exact sub_ne_zero.2 hzw

theorem truncOp_bound {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℂ} (hf : Integrable f volume) (z : ℂ) :
    ‖truncOp ε f z‖ ≤ 2 / ε * ∫ w, ‖f w‖ := by
  unfold truncOp
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun w => norm_nonneg _))
    (hf.norm.const_mul _) (Filter.Eventually.of_forall (fun w => ?_))
  show ‖truncKernel ε z w * f w‖ ≤ 2 / ε * ‖f w‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_truncKernel_le hε z w) (norm_nonneg _)

theorem truncOp_integrable {ε : ℝ} (hε : 0 < ε) {f : ℂ → ℂ} (hf : Integrable f volume) (z : ℂ) :
    Integrable (fun w => truncKernel ε z w * f w) volume := by
  refine hf.bdd_mul (c := 2 / ε) ?_ (Filter.Eventually.of_forall (fun w => ?_))
  · exact ((measurable_truncKernel ε).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact norm_truncKernel_le hε z w

/-- The family of `L¹` densities supported in the ball with `‖f‖₁ ≤ 1`. -/
def unitSupportedFamily (c : ℂ) (R : ℝ) : Type :=
  {f : ℂ → ℂ // Integrable f volume ∧ (∀ w, w ∉ closedBall c R → f w = 0) ∧ ∫ w, ‖f w‖ ≤ 1}

/-- **Uniform boundedness** of `L_ε f` for `‖f‖₁ ≤ 1`. -/
theorem truncOp_family_bounded {ε : ℝ} (hε : 0 < ε) (c : ℂ) (R : ℝ)
    (f : unitSupportedFamily c R) (z : ℂ) : ‖truncOp ε f.1 z‖ ≤ 2 / ε := by
  refine (truncOp_bound hε f.2.1 z).trans ?_
  calc 2 / ε * ∫ w, ‖f.1 w‖ ≤ 2 / ε * 1 :=
        mul_le_mul_of_nonneg_left f.2.2.2 (by positivity)
    _ = 2 / ε := mul_one _

/-- **Uniform equicontinuity** (in modulus form) of `L_ε f` on `B` for `f` supported in `B`,
`‖f‖₁ ≤ 1`. -/
theorem truncOp_family_modulus {ε : ℝ} (hε : 0 < ε) (c : ℂ) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (f : unitSupportedFamily c R) (z z' : ℂ), z ∈ closedBall c R →
      z' ∈ closedBall c R → dist z z' < η → dist (truncOp ε f.1 z) (truncOp ε f.1 z') ≤ δ := by
  have hK : IsCompact (closedBall c R ×ˢ closedBall c R) :=
    (isCompact_closedBall c R).prod (isCompact_closedBall c R)
  have huc := hK.uniformContinuousOn_of_continuous (continuous_truncKernel hε).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨η, hη, hη'⟩ := huc δ hδ
  refine ⟨η, hη, fun f z z' hz hz' hd => ?_⟩
  have hf := f.2.1
  rw [dist_eq_norm]
  unfold truncOp
  rw [← integral_sub (truncOp_integrable hε hf z) (truncOp_integrable hε hf z')]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ w, ‖truncKernel ε z w * f.1 w - truncKernel ε z' w * f.1 w‖ ≤ δ * ‖f.1 w‖ := by
    intro w
    by_cases hw : w ∈ closedBall c R
    · rw [← sub_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := hη' (z, w) (mk_mem_prod hz hw) (z', w) (mk_mem_prod hz' hw)
        (by rw [Prod.dist_eq]; simpa using hd)
      rw [dist_eq_norm] at this
      exact this.le
    · rw [f.2.2.1 w hw]; simp
  calc ∫ w, ‖truncKernel ε z w * f.1 w - truncKernel ε z' w * f.1 w‖
      ≤ ∫ w, δ * ‖f.1 w‖ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun w => norm_nonneg _))
          (hf.norm.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = δ * ∫ w, ‖f.1 w‖ := integral_const_mul _ _
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left f.2.2.2 hδ.le
    _ = δ := mul_one _

/-- The family `{L_ε f | ‖f‖₁ ≤ 1, supp f ⊆ B}`, restricted to `B`, is uniformly equicontinuous. -/
theorem truncOp_family_uniformEquicontinuous {ε : ℝ} (hε : 0 < ε) (c : ℂ) (R : ℝ) :
    UniformEquicontinuous
      (fun (f : unitSupportedFamily c R) (z : closedBall c R) => truncOp ε f.1 (z : ℂ)) := by
  rw [Metric.uniformEquicontinuous_iff]
  intro δ hδ
  obtain ⟨η, hη, h⟩ := truncOp_family_modulus hε c R (half_pos hδ)
  refine ⟨η, hη, fun z z' hd f => ?_⟩
  have := h f z z' z.2 z'.2 hd
  exact lt_of_le_of_lt this (half_lt_self hδ)

theorem truncOp_family_equicontinuous {ε : ℝ} (hε : 0 < ε) (c : ℂ) (R : ℝ) :
    Equicontinuous
      (fun (f : unitSupportedFamily c R) (z : closedBall c R) => truncOp ε f.1 (z : ℂ)) :=
  (truncOp_family_uniformEquicontinuous hε c R).equicontinuous

end PLaplaceGenus

#print axioms PLaplaceGenus.truncOp_family_bounded
#print axioms PLaplaceGenus.truncOp_family_uniformEquicontinuous
#print axioms PLaplaceGenus.truncOp_family_equicontinuous
