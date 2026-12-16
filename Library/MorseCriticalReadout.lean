import MorseMetricCriticalWinding
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

open Set Filter Metric TauCeti unitInterval
open scoped ContDiff Gradient Topology

namespace PLaplaceGenus

private theorem exists_continuous_eq_near_zero {F : ℂ → ℂ}
    (hF : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt F z) :
    ∃ G : ℂ → ℂ, Continuous G ∧ G =ᶠ[𝓝 0] F := by
  obtain ⟨R,hR,hF⟩ := Metric.eventually_nhds_iff_ball.mp hF
  let χ : ContDiffBump (0 : ℂ) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let G (z : ℂ) := χ z • F z
  refine ⟨G, continuous_iff_continuousAt.mpr (fun z => ?_), ?_⟩
  · by_cases hz : z ∈ ball (0 : ℂ) R
    · exact χ.continuous.continuousAt.smul (hF z hz)
    · have hn : z ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun hs => hz (closedBall_subset_ball (by dsimp [χ]; linarith) hs)
      have hE : G =ᶠ[𝓝 z] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with w hw
        change χ w • F w = 0
        have hχ : χ w = 0 := hw
        rw [hχ, zero_smul]
      exact continuousAt_const.congr_of_eventuallyEq hE
  · filter_upwards [ball_mem_nhds (0 : ℂ) χ.rIn_pos] with z hz
    change χ z • F z = F z
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

/-- The oriented Morse parity is read from the actual linearization
of a fixed-frame covector, even if its preferred chart reading is
only defined continuously near the critical point. -/
theorem exists_local_circleWinding_eq_morseSign_of_derivative
    {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u 0) (hc : IsNondegenerateCriticalPoint u 0)
    {F : ℂ → ℂ} (hF : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt F z) (hF0 : F 0 = 0)
    (A : ℂ →L[ℝ] ℂ) (hA : A.toLinearMap.det ≠ 0)
    (hD : HasFDerivAt F (A.comp (hessianOperator u 0)) 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r < R →
      ∃ (G : C(I, ℂ)), (∀ t, G t = F (r • (circleTurn 1 t : ℂ))) ∧
        ∃ (hG : G 0 = G 1) (hG0 : ∀ t, G t ≠ 0),
          circleWinding (normalizedComplexLoop G hG hG0) =
            (if 0 < A.toLinearMap.det then 1 else -1) * (-1 : ℤ)^morseIndex u 0 := by
  obtain ⟨G,hG,heG⟩ := exists_continuous_eq_near_zero hF
  have hG0 : G 0 = 0 := heG.eq_of_nhds.trans hF0
  let H := hessianOperator u (0 : ℂ)
  let D := A.comp H
  have hG' : HasFDerivAt G D 0 := hD.congr_of_eventuallyEq heG
  obtain ⟨B,hB⟩ := hc.isInvertible_hessianOperator
  have hH : H.toLinearMap.det ≠ 0 := by
    rw [show H.toLinearMap = B.toLinearEquiv.toLinearMap from congrArg _ hB.symm]
    exact B.toLinearEquiv.isUnit_det'.ne_zero
  have hsD : (complexRealJacobian D).det = A.toLinearMap.det * H.toLinearMap.det := by
    rw [complexRealJacobian_det_eq_linearMap]
    exact LinearMap.det_comp ..
  have hD0 : (complexRealJacobian D).det ≠ 0 := hsD.symm ▸ mul_ne_zero hA hH
  have hsign : (if 0 < (complexRealJacobian D).det then (1 : ℤ) else -1) =
      (if 0 < A.toLinearMap.det then 1 else -1) * (-1 : ℤ)^morseIndex u 0 := by
    rw [hsD]
    have hh : H.toLinearMap.det = (-1 : ℝ)^morseIndex u 0 * |H.toLinearMap.det| :=
      hessianOperator_det_eq_morseIndex_sign_mul_abs hu
    rcases Nat.even_or_odd (morseIndex u 0) with hk | hk
    · rw [hk.neg_one_pow,one_mul] at hh
      have hp : 0 < H.toLinearMap.det := hh.symm ▸ abs_pos.mpr hH
      simp [mul_pos_iff_of_pos_right hp, hk.neg_one_pow]
    · rw [hk.neg_one_pow,neg_one_mul] at hh
      have hp : H.toLinearMap.det < 0 := by rw [hh]; exact neg_lt_zero.mpr (abs_pos.mpr hH)
      rcases lt_or_gt_of_ne hA with hneg | hpos
      · simp [not_lt_of_gt hneg, mul_pos_of_neg_of_neg hneg hp, hk.neg_one_pow]
      · simp [hpos, not_lt_of_gt (mul_neg_of_pos_of_neg hpos hp), hk.neg_one_pow]
  obtain ⟨R,hR,hwind⟩ := exists_linearizedCritical_winding hG hG0 hG' hD0
  obtain ⟨S,hS,hS'⟩ := Metric.eventually_nhds_iff_ball.mp heG
  refine ⟨min R S, lt_min hR hS, fun r hr hmin => ?_⟩
  obtain ⟨hp,hn,hw⟩ := hwind r hr (hmin.trans_le (min_le_left _ _))
  refine ⟨_, fun t => hS' _ ?_, hp, hn, hw.trans hsign⟩
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
  exact hmin.trans_le (min_le_right _ _)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_local_circleWinding_eq_morseSign_of_derivative
