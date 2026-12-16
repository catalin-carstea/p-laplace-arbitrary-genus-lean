import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Comp

open Filter Set Metric
open scoped ContDiff Topology

noncomputable section

namespace PLaplaceGenus

private def criticalBump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def criticalProfile (s : ℝ) : ℝ := s * (1 - criticalBump s)

private theorem contDiff_criticalProfile : ContDiff ℝ ∞ criticalProfile :=
  contDiff_id.mul (contDiff_const.sub criticalBump.contDiff)

private theorem criticalProfile_eq_zero {s : ℝ} (hs : |s| ≤ 1) : criticalProfile s = 0 := by
  have hb := criticalBump.one_of_mem_closedBall (show s ∈ closedBall (0 : ℝ) criticalBump.rIn from by
    simpa [criticalBump, Real.dist_eq] using hs)
  simp [criticalProfile, hb]

private theorem criticalProfile_eq_self {s : ℝ} (hs : 2 < |s|) : criticalProfile s = s := by
  have hb : criticalBump s = 0 := by
    apply Function.notMem_support.mp
    rw [criticalBump.support_eq]
    simpa [criticalBump, Real.dist_eq, not_lt] using hs.le
  simp [criticalProfile, hb]

private theorem abs_criticalProfile_le (s : ℝ) : |criticalProfile s| ≤ |s| := by
  rw [criticalProfile, abs_mul, abs_of_nonneg (sub_nonneg.mpr criticalBump.le_one)]
  exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ criticalBump.nonneg)

private theorem eventually_criticalProfile_eq_self {s : ℝ} (hs : 2 < |s|) :
    criticalProfile =ᶠ[𝓝 s] id := by
  filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds hs)] with t ht
  exact criticalProfile_eq_self ht

private theorem deriv_criticalProfile_eq_one {s : ℝ} (hs : 2 < |s|) : deriv criticalProfile s = 1 := by
  rw [(eventually_criticalProfile_eq_self hs).deriv_eq, deriv_id']

private theorem exists_abs_deriv_criticalProfile_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, |deriv criticalProfile s| ≤ C := by
  have hD : Continuous fun s => deriv criticalProfile s :=
    contDiff_criticalProfile.continuous_deriv (by simp)
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 (by norm_num : (-2 : ℝ) ≤ 2)) hD.abs.continuousOn
  refine ⟨max 1 |deriv criticalProfile m|, le_max_left _ _, fun s => ?_⟩
  by_cases hs : s ∈ Icc (-2 : ℝ) 2
  · exact (hmax hs).trans (le_max_right _ _)
  · have hs' : 2 < |s| := lt_of_not_ge (fun h => hs (abs_le.mp h))
    rw [deriv_criticalProfile_eq_one hs', abs_one]
    exact le_max_left _ _

/-- Smoothly erase a strip of radius ε about the zero level. -/
def criticalValueCutoff (ε s : ℝ) : ℝ := ε * criticalProfile (s / ε)

theorem contDiff_criticalValueCutoff (ε : ℝ) : ContDiff ℝ ∞ (criticalValueCutoff ε) :=
  contDiff_const.mul (contDiff_criticalProfile.comp (contDiff_id.div_const ε))

theorem criticalValueCutoff_eq_zero {ε s : ℝ} (hε : 0 < ε) (hs : |s| ≤ ε) :
    criticalValueCutoff ε s = 0 := by
  have hv : |s / ε| ≤ 1 := by rwa [abs_div, abs_of_pos hε, div_le_iff₀ hε, one_mul]
  simp [criticalValueCutoff, criticalProfile_eq_zero hv]

theorem criticalValueCutoff_eq_self {ε s : ℝ} (hε : 0 < ε) (hs : 2 * ε < |s|) :
    criticalValueCutoff ε s = s := by
  have hv : 2 < |s / ε| := by rwa [abs_div, abs_of_pos hε, lt_div_iff₀ hε]
  rw [criticalValueCutoff, criticalProfile_eq_self hv]
  field_simp

theorem abs_criticalValueCutoff_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |criticalValueCutoff ε s| ≤ |s| := by
  rw [criticalValueCutoff, abs_mul, abs_of_pos hε]
  calc
    ε * |criticalProfile (s / ε)| ≤ ε * |s / ε| :=
      mul_le_mul_of_nonneg_left (abs_criticalProfile_le _) hε.le
    _ = |s| := by
      rw [abs_div, abs_of_pos hε]
      field_simp

theorem deriv_criticalValueCutoff {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (criticalValueCutoff ε) s = deriv criticalProfile (s / ε) := by
  have h₀ := ((hasDerivAt_id s).div_const ε)
  have h₁ := ((contDiff_criticalProfile.differentiable (by simp) _).hasDerivAt.scomp s h₀).const_mul ε
  have h₂ : HasDerivAt (criticalValueCutoff ε) (ε * ((1 / ε) * deriv criticalProfile (s / ε))) s := by
    unfold criticalValueCutoff
    simpa only [Function.comp_apply, id_eq, smul_eq_mul] using h₁
  rw [h₂.deriv]
  field_simp

theorem deriv_criticalValueCutoff_eq_one {ε s : ℝ} (hε : 0 < ε) (hs : 2 * ε < |s|) :
    deriv (criticalValueCutoff ε) s = 1 := by
  rw [deriv_criticalValueCutoff hε]
  apply deriv_criticalProfile_eq_one
  rwa [abs_div, abs_of_pos hε, lt_div_iff₀ hε]

/-- The chain-rule constant is independent of the width of the erased strip. -/
theorem exists_uniform_abs_deriv_criticalValueCutoff_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε > 0, ∀ s : ℝ, |deriv (criticalValueCutoff ε) s| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_criticalProfile_le
  exact ⟨C, hC, fun ε hε s => (deriv_criticalValueCutoff hε s).symm ▸ h (s / ε)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_uniform_abs_deriv_criticalValueCutoff_le
