import SurfaceHalfPlaneFreeze

open Filter Set MeasureTheory TopologicalSpace
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- Every nonzero Schwartz trace has strictly positive angular energy. -/
theorem angularSchwartzEnergy_pos {η : SchwartzMap ℝ ℂ} (hη : η ≠ 0) :
    0 < ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ) := by
  let g := angularSchwartzFourier η
  let F := fun ξ => |ξ| * ‖g ξ‖ ^ (2 : ℕ)
  have hC : Continuous F := continuous_abs.mul (g.continuous.norm.pow 2)
  have hFi : Integrable F := schwartz_angularEnergy_integrable g
  have hF : 0 ≤ F := fun ξ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  change 0 < ∫ ξ, F ξ
  rw [integral_pos_iff_support_of_nonneg hF hFi]
  apply hC.isOpen_support.measure_pos volume
  by_contra h
  have hzero (ξ : ℝ) (hξ : ξ ≠ 0) : g ξ = 0 := by
    have hF0 := Function.notMem_support.mp (fun hz => h ⟨ξ, hz⟩)
    have habs : |ξ| ≠ 0 := abs_ne_zero.mpr hξ
    have hz := (mul_eq_zero.mp hF0).resolve_left habs
    rw [pow_two, mul_self_eq_zero] at hz
    exact norm_eq_zero.mp hz
  have hgae : g =ᵐ[(volume : Measure ℝ)] (fun _ => 0) := by
    have hne : ∀ᵐ ξ : ℝ ∂(volume : Measure ℝ), ξ ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using
        (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))
    exact hne.mono hzero
  apply hη
  ext y
  have he := congrFun (angularFourierIntegral_angularSchwartzFourier η) y
  rw [← he, angularFourierIntegral]
  change ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * ∫ ξ : ℝ,
    Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * g ξ) = 0
  have hG : ∀ᵐ ξ : ℝ ∂(volume : Measure ℝ), Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) * g ξ = 0 :=
    hgae.mono (fun _ hx => by rw [hx, mul_zero])
  rw [integral_eq_zero_of_ae hG, mul_zero]

/-- A fixed real compact test profile can be used at all boundary points. -/
theorem exists_real_positive_angularSchwartzProfile :
    ∃ η : SchwartzMap ℝ ℂ, (∀ y, conj (η y) = η y) ∧
      (∀ y, (2 : ℝ) ≤ |y| → η y = 0) ∧
      0 < ∫ ξ, |ξ| * ‖angularSchwartzFourier η ξ‖ ^ (2 : ℕ) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f := fun y : ℝ => (β y : ℂ)
  have hfc : HasCompactSupport f := β.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp β.contDiff
  let η := hfc.toSchwartzMap hf
  have hη : η ≠ 0 := by
    intro h
    have hz := congrArg (fun ξ : SchwartzMap ℝ ℂ => ξ 0) h
    change ((β 0 : ℝ) : ℂ) = 0 at hz
    rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1))] at hz
    exact one_ne_zero hz
  refine ⟨η, fun y => Complex.conj_ofReal _, ?_, angularSchwartzEnergy_pos hη⟩
  intro y hy
  change ((β y : ℝ) : ℂ) = 0
  rw [β.zero_of_le_dist (by simpa [β, Real.dist_eq] using hy), Complex.ofReal_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_real_positive_angularSchwartzProfile
