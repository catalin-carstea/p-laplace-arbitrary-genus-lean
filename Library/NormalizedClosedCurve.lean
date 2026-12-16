import PlanarLocalIndexLocal
noncomputable section
set_option maxHeartbeats 4000000
open Complex TauCeti Set
open scoped Real ContDiff
namespace PLaplaceGenus
/-- A nonzero smooth closed complex curve canonically gives a smooth normalized
unit loop and a positive smooth radial factor. -/
theorem exists_smooth_normalized_closedCurve
    (c : ℝ → ℂ) (hc : ContDiff ℝ 2 c) (hc0 : ∀ t, c t ≠ 0) (hend : c 1 = c 0) :
    ∃ (r : ℝ → ℝ) (F : ℝ → Circle) (z : Circle) (γ : Path z z),
      Differentiable ℝ r ∧ (∀ t, 0 < r t) ∧
      ContDiff ℝ 1 (fun t => (F t : ℂ)) ∧
      (∀ t, c t = (r t : ℂ) * (F t : ℂ)) ∧
      (∀ t, (F t : ℂ) = c t / ‖c t‖) ∧
      (∀ t : ↥unitInterval, γ t = F t) := by
  let r (t : ℝ) := ‖c t‖
  have hrpos (t : ℝ) : 0 < r t := norm_pos_iff.mpr (hc0 t)
  have hrC : ContDiff ℝ 1 r := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    exact ((hc.contDiffAt.norm ℝ (hc0 t)).of_le (by norm_num))
  have hratio : ContDiff ℝ 1 (fun t => c t / (r t : ℂ)) := by
    have hnum : ContDiff ℝ 1 c := hc.of_le (by norm_num)
    have hden : ContDiff ℝ 1 (fun t => (r t : ℂ)) := Complex.ofRealCLM.contDiff.comp hrC
    have hi := hden.inv (fun t => Complex.ofReal_ne_zero.mpr (ne_of_gt (hrpos t)))
    simp_rw [div_eq_mul_inv]
    exact hnum.mul hi
  let F (t : ℝ) : Circle := ⟨c t / (r t : ℂ), by
    change c t / (r t : ℂ) ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrpos t)]
    exact div_self (ne_of_gt (hrpos t))⟩
  have hFc : Continuous F := hratio.continuous.subtype_mk _
  have hperiod : c 1 = c 0 := hend
  have hFend : F 1 = F 0 := by
    apply Subtype.ext
    change c 1 / (r 1 : ℂ) = c 0 / (r 0 : ℂ)
    rw [show r 1 = r 0 from congrArg norm hperiod, hperiod]
  let γ : Path (F 0) (F 0) := ⟨⟨fun t => F t, hFc.comp continuous_subtype_val⟩, rfl, hFend⟩
  refine ⟨r, F, F 0, γ, hrC.differentiable (by norm_num), hrpos, hratio, ?_, fun _ => rfl, fun _ => rfl⟩
  intro t
  change c t = (r t : ℂ) * (c t / (r t : ℂ))
  field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt (hrpos t))]

#print axioms exists_smooth_normalized_closedCurve
end PLaplaceGenus
