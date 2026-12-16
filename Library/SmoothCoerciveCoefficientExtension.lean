import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Order.Compact

open Metric Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 4200000 in
/-- A smooth injective factor on a chart neighborhood agrees on an
inner ball with a globally smooth uniformly bounded and coercive factor.
A smooth contraction of the domain into a compact ball preserves
injectivity of all coefficient values. -/
theorem exists_smooth_coercive_factor_extension
    (e : E) (he : ‖e‖ = 1) {x₀ : E} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {O : Set E} (hRO : closedBall x₀ R ⊆ O)
    {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A O)
    (hInj : ∀ x ∈ O, Function.Injective (A x)) :
    ∃ (B : E → E →L[ℝ] E) (m M L : ℝ),
      ContDiff ℝ ∞ B ∧ EqOn B A (ball x₀ r) ∧
      0 < m ∧ 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x, ‖B x‖ ≤ M) ∧ (∀ x v, m * ‖v‖ ≤ ‖B x v‖) ∧
      (∀ x, ‖fderiv ℝ B x‖ ≤ L) := by
  let χ : ContDiffBump x₀ := ⟨r, R, hr, hrR⟩
  let f := fun x : E => x₀ + χ x • (x - x₀)
  let K := closedBall x₀ R
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
  have hfK : ∀ x, f x ∈ K := by
    intro x
    change dist (x₀ + χ x • (x - x₀)) x₀ ≤ R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    by_cases hx : x ∈ closedBall x₀ R
    · calc
        _ ≤ 1 * ‖x - x₀‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg _)
        _ ≤ R := by simpa only [one_mul, mem_closedBall, dist_eq_norm] using hx
    · have hχ : χ x = 0 := by
        by_contra h
        have hx' : x ∈ Function.support (χ : E → ℝ) := h
        rw [χ.support_eq] at hx'
        exact hx (ball_subset_closedBall hx')
      rw [hχ, zero_mul]
      exact hr.le.trans hrR.le
  let B := A ∘ f
  have hB : ContDiff ℝ ∞ B := hA.comp_contDiff hf (fun x => hRO (hfK x))
  have hEq : EqOn B A (ball x₀ r) := by
    intro x hx
    change A (x₀ + χ x • (x - x₀)) = A x
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul, add_sub_cancel]
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hA.continuousOn.mono hRO)
  let S := sphere (0 : E) 1
  have heS : e ∈ S := by simpa [S, mem_sphere, dist_zero_right] using he
  have hx₀K : x₀ ∈ K := mem_closedBall_self (hr.le.trans hrR.le)
  let J : E × E → ℝ := fun z => ‖A z.1 z.2‖
  have hJ : ContinuousOn J (K ×ˢ S) :=
    ((hA.continuousOn.comp (continuous_fst.continuousOn : ContinuousOn Prod.fst (K ×ˢ S)) (fun x hx => hRO hx.1)).clm_apply
      continuous_snd.continuousOn).norm
  obtain ⟨pair, hp, hMin⟩ := (hKc.prod (isCompact_sphere _ _)).exists_isMinOn
    ⟨(x₀, e), hx₀K, heS⟩ hJ
  let m := J pair
  have hm : 0 < m := by
    apply norm_pos_iff.mpr
    intro hz
    have hv := hInj pair.1 (hRO hp.1) (hz.trans (map_zero _).symm)
    have hs : ‖pair.2‖ = 1 := by simpa [S, mem_sphere, dist_zero_right] using hp.2
    rw [hv, norm_zero] at hs
    norm_num at hs
  have hLower (x v : E) : m * ‖v‖ ≤ ‖B x v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w := ‖v‖⁻¹ • v
    have hw : w ∈ S := by
      change dist w 0 = 1
      rw [dist_zero_right, show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_nonneg hvn.le, inv_mul_cancel₀ hvn.ne']
    have h := hMin (show (f x, w) ∈ K ×ˢ S from ⟨hfK x, hw⟩)
    change m ≤ ‖A (f x) (‖v‖⁻¹ • v)‖ at h
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hvn.le] at h
    rw [inv_mul_eq_div] at h
    exact (le_div_iff₀ hvn).1 h
  let C := fun x => B x - A x₀
  have hCC : HasCompactSupport C := hKc.of_isClosed_subset (isClosed_tsupport C)
    (closure_minimal (fun x hx => by
      by_contra h
      have hh : χ x = 0 := by
        by_contra hχ
        have hχ' : x ∈ Function.support (χ : E → ℝ) := hχ
        rw [χ.support_eq] at hχ'
        exact h (ball_subset_closedBall hχ')
      exact hx (by simp [C, B, f, hh])) isClosed_closedBall)
  have hCD : ContDiff ℝ ∞ C := hB.sub contDiff_const
  have hD (x : E) : fderiv ℝ C x = fderiv ℝ B x :=
    ((hB.differentiable (by simp) x).hasFDerivAt.sub_const _).fderiv
  obtain ⟨L, hL⟩ := (hCC.fderiv ℝ).exists_bound_of_continuous (hCD.continuous_fderiv (by simp))
  exact ⟨B, m, M, L, hB, hEq, hm, (norm_nonneg _).trans (hM _ hx₀K),
    (norm_nonneg _).trans (hL x₀), (fun x => hM _ (hfK x)), hLower,
    fun x => (hD x) ▸ hL x⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_coercive_factor_extension
