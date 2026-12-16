module

public import SmoothBeltramiLocalDiffeomorph
import ProperPlanarLocalHomeomorph
import MeasurableBeltramiNormalizedMap
import WirtingerInverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

public section

open Filter Function Set Metric MeasureTheory TopologicalSpace Complex TauCeti
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- The proper local solution for a (C^1) coefficient is a global
homeomorphism. Its (C^1) inverse is normalized and has Beltrami
coefficient of the same pointwise modulus under inverse composition. -/
theorem exists_smooth_normalized_Beltrami_homeomorph
    {μ : ℂ → ℂ} (hμ : ContDiff ℝ 1 μ) {K : ℝ≥0}
    (hK : K < 1) (hμK : ∀ z, ‖μ z‖ ≤ (K : ℝ))
    {c : ℂ} {r : ℝ≥0} (hμsupp : support μ ⊆ closedBall c r) :
    ∃ (e : ℂ ≃ₜ ℂ) (A P ν : ℂ → ℂ),
      ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      Continuous A ∧ Continuous P ∧ Continuous ν ∧
      (∀ z, A z ≠ 0) ∧ (∀ z, P z ≠ 0) ∧
      Tendsto (fun z => e z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      Tendsto (fun z => e.symm z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      (∀ z, HasFDerivAt e (wirtingerPartsCLM (A z) (μ z * A z)) z) ∧
      (∀ z, HasFDerivAt e.symm (wirtingerPartsCLM (P z) (ν z * P z)) z) ∧
      (∀ z, ‖ν z‖ = ‖μ (e.symm z)‖) ∧
      support ν ⊆ e '' closedBall c r := by
  obtain ⟨χ, A, hχ, hAc, hA0, hχInf, hD, hLoc, hProp⟩ :=
    exists_smooth_normalized_Beltrami_localHomeomorph hμ hK hμK hμsupp
  obtain ⟨e, he⟩ := exists_homeomorph_of_proper_localHomeomorph hLoc hProp
  subst χ
  let A' := A ∘ e.symm
  let μ' := μ ∘ e.symm
  let B' := fun z => μ' z * A' z
  let J := fun z => Complex.normSq (A' z) - Complex.normSq (B' z)
  let P := fun z => conj (A' z) / J z
  let ν := fun z => -B' z / conj (A' z)
  have hA'0 (z : ℂ) : A' z ≠ 0 := hA0 _
  have hJ (z : ℂ) : 0 < J z := by
    have hAk := norm_pos_iff.mpr (hA'0 z)
    have hμk : ‖μ' z‖ < 1 := (hμK _).trans_lt (by exact_mod_cast hK)
    have hn : ‖B' z‖ < ‖A' z‖ := by
      change ‖μ' z * A' z‖ < ‖A' z‖
      rw [norm_mul]
      exact mul_lt_of_lt_one_left hAk hμk
    exact sub_pos.mpr (by
      simp only [Complex.normSq_eq_norm_sq]
      nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < ‖A' z‖ + ‖B' z‖ by positivity)])
  have hJ0 (z : ℂ) : (J z : ℂ) ≠ 0 := by exact_mod_cast (hJ z).ne'
  have hA'c : Continuous A' := hAc.comp e.symm.continuous
  have hμ'c : Continuous μ' := hμ.continuous.comp e.symm.continuous
  have hB'c : Continuous B' := hμ'c.mul hA'c
  have hJc : Continuous J := (Complex.continuous_normSq.comp hA'c).sub
    (Complex.continuous_normSq.comp hB'c)
  have hPc : Continuous P :=
    (Complex.continuous_conj.comp hA'c).div (Complex.continuous_ofReal.comp hJc) hJ0
  have hA'conj0 (z : ℂ) : conj (A' z) ≠ 0 := by simpa only [map_ne_zero] using hA'0 z
  have hνc : Continuous ν := hB'c.neg.div (Complex.continuous_conj.comp hA'c) hA'conj0
  have hP0 (z : ℂ) : P z ≠ 0 := div_ne_zero (hA'conj0 z) (hJ0 z)
  have hνP (z : ℂ) : ν z * P z = -B' z / J z := by
    change (-B' z / conj (A' z)) * (conj (A' z) / J z) = _
    field_simp [hA'conj0 z, hJ0 z]
  have hDinv (z : ℂ) : HasFDerivAt e.symm (wirtingerPartsCLM (P z) (ν z * P z)) z := by
    let L := wirtingerPartsCLM (A' z) (B' z)
    let L' := wirtingerPartsCLM (P z) (ν z * P z)
    have hcomp : L'.comp L = ContinuousLinearMap.id ℝ ℂ ∧
        L.comp L' = ContinuousLinearMap.id ℝ ℂ := by
      dsimp only [L, L']
      rw [hνP]
      simpa only [P, J, Complex.ofReal_sub] using wirtingerPartsCLM_inverse (hJ z).ne'
    let l : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofLinearMap L.toLinearMap L'.toLinearMap
      (congrArg ContinuousLinearMap.toLinearMap hcomp.2)
      (congrArg ContinuousLinearMap.toLinearMap hcomp.1)).toContinuousLinearEquiv
    exact HasFDerivAt.of_local_left_inverse (f' := l) e.symm.continuous.continuousAt
      (hD (e.symm z)) (Eventually.of_forall e.apply_symm_apply)
  have hCi : ContDiff ℝ 1 e.symm := by
    refine contDiff_one_iff_fderiv.2 ⟨fun z => (hDinv z).differentiableAt, ?_⟩
    simpa only [Pi.mul_apply, show fderiv ℝ e.symm =
      (fun z => wirtingerPartsCLM (P z) (ν z * P z)) from funext (fun z => (hDinv z).fderiv)] using
      hPc.wirtingerPartsCLM (hνc.mul hPc)
  have hProper := (isProperMap_iff_tendsto_cocompact.1 e.symm.isProperMap).2
  rw [← Metric.cobounded_eq_cocompact] at hProper
  have hInvInf : Tendsto (fun z => e.symm z - z) (Bornology.cobounded ℂ) (𝓝 0) := by
    have ht := (hχInf.comp hProper).neg
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply, neg_sub, neg_zero] using ht
  refine ⟨e, A, P, ν, hχ, hCi, hAc, hPc, hνc, hA0, hP0, hχInf, hInvInf, hD, hDinv, ?_, ?_⟩
  · intro z
    change ‖-B' z / conj (A' z)‖ = ‖μ' z‖
    rw [norm_div, norm_neg, Complex.norm_conj, show B' z = μ' z * A' z from rfl, norm_mul]
    exact mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hA'0 z))
  · intro z hz
    refine ⟨e.symm z, hμsupp ?_, e.apply_symm_apply z⟩
    intro hz0
    exact hz (by simp [ν, B', μ', hz0])

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_normalized_Beltrami_homeomorph
