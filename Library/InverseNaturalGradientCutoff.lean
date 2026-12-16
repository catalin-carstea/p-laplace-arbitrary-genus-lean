import RadialGradientSmoothness
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

open Filter Set Function Metric
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def innerAnnulusErasure (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩

private def outerAnnulusErasure (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩

/-- A smooth mask equal to one on an expanding annulus of noncritical
values, vanishing both near the origin and outside a bounded ball. -/
def naturalGradientAnnulusMask (n : ℕ) (x : E) : ℝ :=
  (1 - innerAnnulusErasure (E := E) n x) * outerAnnulusErasure (E := E) n x

def naturalGradientAnnulus (n : ℕ) : Set E :=
  {x | 2 / ((n : ℝ) + 1) < ‖x‖ ∧ ‖x‖ < (n : ℝ) + 1}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isOpen_naturalGradientAnnulus (n : ℕ) : IsOpen (naturalGradientAnnulus (E := E) n) := by
  change IsOpen ({x : E | 2 / ((n : ℝ) + 1) < ‖x‖} ∩ {x : E | ‖x‖ < (n : ℝ) + 1})
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem naturalGradientAnnulus_mask_eq_one (n : ℕ) {x : E}
    (hx : x ∈ naturalGradientAnnulus n) : naturalGradientAnnulusMask n x = 1 := by
  have hIn : innerAnnulusErasure (E := E) n x = 0 := Function.notMem_support.mp (fun h => by
    rw [(innerAnnulusErasure (E := E) n : ContDiffBump (0 : E)).support_eq, mem_ball, dist_zero_right] at h
    exact (not_lt_of_ge hx.1.le) h)
  have hOut : outerAnnulusErasure (E := E) n x = 1 :=
    (outerAnnulusErasure (E := E) n).one_of_mem_closedBall (mem_closedBall.2 (by
      rw [dist_zero_right]
      exact hx.2.le))
  simp [naturalGradientAnnulusMask, hIn, hOut]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem eventually_mem_naturalGradientAnnulus {x : E} (hx : x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, x ∈ naturalGradientAnnulus n := by
  have hx₀ := norm_pos_iff.mpr hx
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop ‖x‖, ht.eventually_gt_atTop (2 / ‖x‖)] with n h₁ h₂
  exact ⟨(div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
    (by linarith [(div_lt_iff₀ hx₀).1 h₂]), h₁⟩

theorem contDiff_naturalGradientAnnulusMask {m : ℕ∞} (n : ℕ) :
    ContDiff ℝ (m : ℕ∞ω) (naturalGradientAnnulusMask (E := E) n) :=
  (contDiff_const.sub (innerAnnulusErasure (E := E) n).contDiff).mul (outerAnnulusErasure (E := E) n).contDiff

theorem hasCompactSupport_naturalGradientAnnulusMask (n : ℕ) :
    HasCompactSupport (naturalGradientAnnulusMask (E := E) n) := by
  unfold naturalGradientAnnulusMask
  exact (outerAnnulusErasure (E := E) n).hasCompactSupport.mul_left

theorem fderiv_naturalGradientAnnulusMask_eq_zero (n : ℕ) {x : E}
    (hx : x ∈ naturalGradientAnnulus n) :
    fderiv ℝ (naturalGradientAnnulusMask n) x = 0 := by
  have he : naturalGradientAnnulusMask n =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ naturalGradientAnnulus n from
      (isOpen_naturalGradientAnnulus n).mem_nhds hx).mono
      (fun _ hx' => naturalGradientAnnulus_mask_eq_one n hx')
  rw [he.fderiv_eq, fderiv_fun_const]
  rfl

/-- A truncation of the inverse radial gradient that agrees with
the inverse on the chosen annulus. -/
def maskedInverseRadialGradient (b : ℝ) (n : ℕ) (x : E) : E :=
  naturalGradientAnnulusMask n x • radialGradientPower b x

theorem hasCompactSupport_maskedInverseRadialGradient (b : ℝ) (n : ℕ) :
    HasCompactSupport (maskedInverseRadialGradient (E := E) b n) := by
  unfold maskedInverseRadialGradient
  exact (hasCompactSupport_naturalGradientAnnulusMask (E := E) n).smul_right

theorem contDiff_maskedInverseRadialGradient {m : ℕ∞} (b : ℝ) (n : ℕ) :
    ContDiff ℝ (m : ℕ∞ω) (maskedInverseRadialGradient (E := E) b n) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · let r := 1 / ((n : ℝ) + 1)
    have hr : 0 < r := by dsimp only [r]; positivity
    have he : (fun _ : E => (0 : E)) =ᶠ[𝓝 0] maskedInverseRadialGradient b n := by
      filter_upwards [ball_mem_nhds (0 : E) hr] with y hy
      have h : innerAnnulusErasure (E := E) n y = 1 :=
        (innerAnnulusErasure (E := E) n).one_of_mem_closedBall (ball_subset_closedBall hy)
      simp [maskedInverseRadialGradient, naturalGradientAnnulusMask, h]
    exact contDiffAt_const.congr_of_eventuallyEq he.symm
  · have hV : IsOpen ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl
    exact ((contDiff_naturalGradientAnnulusMask (E := E) (m := m) n).contDiffAt).smul
      ((contDiffOn_radialGradientPower_ne_zero (n := (m : ℕ∞ω)) b).contDiffAt (hV.mem_nhds hx))

theorem fderiv_maskedInverseRadialGradient_eq (b : ℝ) (n : ℕ) {x : E}
    (hx : x ∈ naturalGradientAnnulus n) :
    fderiv ℝ (maskedInverseRadialGradient b n) x = fderiv ℝ (radialGradientPower b) x := by
  have he : maskedInverseRadialGradient b n =ᶠ[𝓝 x] radialGradientPower b :=
    (show ∀ᶠ y in 𝓝 x, y ∈ naturalGradientAnnulus n from
      (isOpen_naturalGradientAnnulus n).mem_nhds hx).mono
      (fun y hy => by rw [maskedInverseRadialGradient, naturalGradientAnnulus_mask_eq_one n hy, one_smul])
  exact he.fderiv_eq

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiff_maskedInverseRadialGradient
#print axioms PLaplaceGenus.fderiv_maskedInverseRadialGradient_eq
