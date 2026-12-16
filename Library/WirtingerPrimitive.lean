module

public import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Weak
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Pompeiu.Infinity
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Weyl
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MeasurableBeltramiNormalizedMap

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "Whole" => (⊤ : Opens ℂ)

private theorem tendsto_cauchyTransform_deriv_cobounded {b : ℂ → ℂ} (hb : Integrable b CMeasure)
    {c : ℂ} {r : ℝ≥0} (hs : support b ⊆ closedBall c r) :
    Tendsto (deriv (cauchyTransform b)) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hrad : Tendsto (fun z : ℂ => ‖z - c‖ - r) (Bornology.cobounded ℂ) atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [eventually_cobounded_le_norm (x + r + ‖c‖)] with z hz
    have h := norm_sub_le (c - z) c
    rw [sub_sub_cancel_left, norm_neg, norm_sub_rev] at h
    linarith
  have hInv : Tendsto (fun z : ℂ => ((‖z - c‖ - r) ^ 2)⁻¹) (Bornology.cobounded ℂ) (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hrad)
  have hUpper : Tendsto (fun z : ℂ => Real.pi⁻¹ * (((‖z - c‖ - r) ^ 2)⁻¹ * ∫ z, ‖b z‖))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hInv.mul_const (∫ z, ‖b z‖)).const_mul Real.pi⁻¹
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun z => norm_nonneg _) ?_
  exact (hrad.eventually_gt_atTop 0).mono fun z hz => norm_deriv_cauchyTransform_le hb hs (sub_pos.mp hz)

private theorem wirtingerPartsCLM_read_Z (a b : ℂ) :
    (2 : ℂ)⁻¹ • (wirtingerPartsCLM a b 1 - Complex.I • wirtingerPartsCLM a b Complex.I) = a := by
  simp only [wirtingerPartsCLM_apply, smul_eq_mul, map_one, one_mul, Complex.conj_I, neg_mul]
  linear_combination ((b - a) / 2) * Complex.I_sq

private theorem wirtingerPartsCLM_read_barZ (a b : ℂ) :
    (2 : ℂ)⁻¹ • (wirtingerPartsCLM a b 1 + Complex.I • wirtingerPartsCLM a b Complex.I) = b := by
  simp only [wirtingerPartsCLM_apply, smul_eq_mul, map_one, one_mul, Complex.conj_I, neg_mul]
  linear_combination ((a - b) / 2) * Complex.I_sq

private theorem weak_Cauchy_wirtinger_commute {U a b R : ℂ → ℂ}
    (hD : HasWeakFDerivOn CMeasure Whole U (fun z => wirtingerPartsCLM (a z) (b z)))
    (Q : ℂ → ℂ)
    (hB' : HasWeakFDerivOn CMeasure Whole b (fun z => wirtingerPartsCLM (R z) (Q z))) :
    HasWeakConjWirtingerDerivOn CMeasure Whole a R := by
  have hU : HasWeakConjWirtingerDerivOn CMeasure Whole U b :=
    hD.hasWeakConjWirtingerDerivOn.congr_ae_deriv
      (Eventually.of_forall fun z => wirtingerPartsCLM_read_barZ (a z) (b z))
  have h1 := hU.weakLineDeriv (hD.hasWeakLineDerivOn 1) (hB'.hasWeakLineDerivOn 1)
  have hI := hU.weakLineDeriv (hD.hasWeakLineDerivOn Complex.I) (hB'.hasWeakLineDerivOn Complex.I)
  refine ((h1.sub (hI.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹).congr_ae
    (Eventually.of_forall fun z => wirtingerPartsCLM_read_Z (a z) (b z)) |>.congr_ae_deriv
    (Eventually.of_forall fun z => wirtingerPartsCLM_read_Z (R z) (Q z))

/-- Continuous Wirtinger parts with the weak compatibility relation
`∂̄A = ∂B` integrate to a genuine (C^1) planar map. The compactly
supported antiholomorphic part is integrated by Cauchy transform. -/
theorem exists_contDiff_normalized_of_weakWirtinger_compatibility
    {a b R Q : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (haInf : Tendsto a (Bornology.cobounded ℂ) (𝓝 1))
    {c : ℂ} {r : ℝ≥0} (hs : support b ⊆ closedBall c r)
    (hA : HasWeakConjWirtingerDerivOn CMeasure Whole a R)
    (hB : HasWeakFDerivOn CMeasure Whole b (fun z => wirtingerPartsCLM (R z) (Q z))) :
    ∃ χ : ℂ → ℂ, ContDiff ℝ 1 χ ∧
      Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      ∀ z, HasFDerivAt χ (wirtingerPartsCLM (a z) (b z)) z := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hbcs : HasCompactSupport b :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure
      (closure_minimal hs isClosed_closedBall)
  have hbint : Integrable b CMeasure := hb.integrable_of_hasCompactSupport hbcs
  have hbLp : MemLp b 2 CMeasure := hb.memLp_of_hasCompactSupport hbcs
  let U := cauchyTransform b
  let a₀ : ℂ → ℂ := fun z => beurlingLp (F := ℂ) 2 (by norm_num) ENNReal.ofNat_ne_top (hbLp.toLp b) z
  have hU : HasWeakFDerivOn CMeasure Whole U (fun z => wirtingerPartsCLM (a₀ z) (b z)) :=
    hasWeakFDerivOn_cauchyTransform_of_memLp (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hbLp hs Whole
  have ha₀ := weak_Cauchy_wirtinger_commute hU (Q := Q) hB
  have hZero : HasWeakConjWirtingerDerivOn CMeasure Whole (a - a₀) 0 := by
    apply (hA.sub ha₀).congr_ae_deriv
    exact Eventually.of_forall fun z => sub_self (R z)
  obtain ⟨h, hh, hhEq⟩ := hZero.exists_differentiableOn_ae_eq
  have hhA : (a - a₀) =ᵐ[CMeasure] h := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hhEq
  let W : Opens ℂ := ⟨(closedBall c r)ᶜ, isClosed_closedBall.isOpen_compl⟩
  have hUhol : DifferentiableOn ℂ U W :=
    (differentiableOn_cauchyTransform_compl_tsupport hbint).mono
      (compl_subset_compl.mpr (closure_minimal hs isClosed_closedBall))
  have hUc : ContDiffOn ℝ 1 U W := ((hUhol.analyticOnNhd W.isOpen).restrictScalars (𝕜 := ℝ)).contDiffOn W.isOpen.uniqueDiffOn
  have haeD := (hU.mono (show W ≤ Whole from le_top)).ae_eq
    (hUc.hasWeakFDerivOn_fderiv (μ := CMeasure) (Ω := W))
  have hEqW : a₀ =ᵐ[(CMeasure).restrict (W : Set ℂ)] deriv U := by
    filter_upwards [haeD, ae_restrict_mem (μ := CMeasure) W.isOpen.measurableSet] with z hz hzW
    have hUdiff := hUhol.differentiableAt (W.isOpen.mem_nhds hzW)
    exact (wirtingerPartsCLM_inj.1 (hz.trans (fderiv_eq_wirtingerPartsCLM U z))).1.trans
      (by rw [hUdiff.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv])
  have hEqPoint : EqOn h (fun z => a z - deriv U z) W := by
    refine Measure.eqOn_open_of_ae_eq (μ := CMeasure) ?_ W.isOpen (hh.mono le_top).continuousOn
      (ha.continuousOn.sub ((hUhol.contDiffOn W.isOpen).continuousOn_deriv_of_isOpen W.isOpen le_rfl))
    filter_upwards [ae_restrict_of_ae hhA, hEqW] with z hz hza
    exact hz.symm.trans (congrArg (a z - ·) hza)
  have hfar : (W : Set ℂ) ∈ Bornology.cobounded ℂ := (isCompact_closedBall c r).isBounded
  have hht : Tendsto h (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa only [sub_zero] using (haInf.sub (tendsto_cauchyTransform_deriv_cobounded hbint hs)).congr'
      (Filter.Eventually.mono hfar (fun z hz => (hEqPoint hz).symm))
  have hhconst : h = fun _ => 1 := (differentiableOn_univ.1 hh).eq_const_of_tendsto_cocompact
    (by simpa only [Metric.cobounded_eq_cocompact] using hht)
  have hD : HasWeakFDerivOn CMeasure Whole U (fun z => wirtingerPartsCLM (a z - 1) (b z)) := by
    apply hU.congr_ae_deriv
    filter_upwards [ae_restrict_of_ae hhA] with z hz
    rw [hhconst] at hz
    rw [show a₀ z = a z - 1 by
      change a z - a₀ z = (1 : ℂ) at hz
      linear_combination -hz]
  obtain ⟨S, hS, hUS, hSD⟩ := hD.exists_contDiffOn_one_ae_eq
    ((ha.sub continuous_const).wirtingerPartsCLM hb).continuousOn
  have hS' : ContDiff ℝ 1 S := contDiffOn_univ.1 hS
  have hSt := tendsto_Cauchy_representative_cobounded hbint hs hS'.continuous
    (by simpa only [U, Opens.coe_top, Measure.restrict_univ] using hUS)
  refine ⟨fun z => z + S z, contDiff_id.add hS', ?_, fun z => ?_⟩
  · simpa only [add_sub_cancel_left] using hSt
  · have h := (hasFDerivAt_id z).add (hSD z (by simp))
    have hMap : ContinuousLinearMap.id ℝ ℂ + wirtingerPartsCLM (a z - 1) (b z) =
        wirtingerPartsCLM (a z) (b z) := by
      ext w : 1
      simp only [add_apply, ContinuousLinearMap.id_apply, wirtingerPartsCLM_apply, smul_eq_mul]
      ring
    rw [← hMap]
    exact h

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiff_normalized_of_weakWirtinger_compatibility
