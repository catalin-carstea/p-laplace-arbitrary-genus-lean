module

public import WirtingerPrimitive
import WeakBeltramiPotential
import MeasurableBeltramiNormalizedMap
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Lp
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.IsLocalHomeomorph

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "Whole" => (⊤ : Opens ℂ)

private theorem memLp_restrict_compact_of_continuous {F : Type*} [NormedAddCommGroup F]
    {f : ℂ → F} (hf : Continuous f) {K : Set ℂ} (hK : IsCompact K) (p : ℝ≥0∞) :
    MemLp f p ((CMeasure).restrict K) := by
  have : IsFiniteMeasure ((CMeasure).restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound (hf.continuousOn.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono hC)).mono_exponent le_top

private theorem weak_exp_wirtinger {S X Y : ℂ → ℂ} (hS : Continuous S)
    (hD : HasWeakFDerivOn CMeasure Whole S (fun z => wirtingerPartsCLM (X z) (Y z))) :
    HasWeakFDerivOn CMeasure Whole (Complex.exp ∘ S)
      (fun z => wirtingerPartsCLM (Complex.exp (S z) * X z) (Complex.exp (S z) * Y z)) := by
  have h := hD.contDiff_comp hS.continuousOn (Complex.contDiff_exp (𝕜 := ℝ) (n := 1))
  apply h.congr_ae_deriv
  refine Eventually.of_forall fun z => ?_
  have he := ((Complex.hasDerivAt_exp (S z)).hasFDerivAt.restrictScalars ℝ).fderiv
  change (fderiv ℝ Complex.exp (S z)).comp (wirtingerPartsCLM (X z) (Y z)) = _
  rw [he]
  ext w : 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, wirtingerPartsCLM_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 5600000 in
/-- A (C^1), compactly supported, strictly elliptic Beltrami
coefficient admits a normalized (C^1) solution whose differential is
invertible at every point. First solve the inhomogeneous equation for
the logarithm of the holomorphic derivative with source `∂μ`, then
integrate the resulting compatible pair of Wirtinger fields. -/
theorem exists_smooth_normalized_Beltrami_localHomeomorph
    {μ : ℂ → ℂ} (hμ : ContDiff ℝ 1 μ) {K : ℝ≥0}
    (hK : K < 1) (hμK : ∀ z, ‖μ z‖ ≤ (K : ℝ))
    {c : ℂ} {r : ℝ≥0} (hμsupp : support μ ⊆ closedBall c r) :
    ∃ χ A : ℂ → ℂ, ContDiff ℝ 1 χ ∧ Continuous A ∧ (∀ z, A z ≠ 0) ∧
      Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      (∀ z, HasFDerivAt χ (wirtingerPartsCLM (A z) (μ z * A z)) z) ∧
      IsLocalHomeomorph χ ∧ IsProperMap χ := by
  let α := fun z => wirtingerDeriv μ z 1
  let β := fun z => conjWirtingerDeriv μ z 1
  have hDμcont : Continuous (fderiv ℝ μ) := hμ.continuous_fderiv one_ne_zero
  have hαc : Continuous α := by
    unfold α
    simp only [wirtingerDeriv_apply]
    fun_prop
  have hβc : Continuous β := by
    unfold β
    simp only [conjWirtingerDeriv_apply]
    fun_prop
  have hαsupp : support α ⊆ closedBall c r := by
    intro z hz
    by_contra hz'
    have hloc : μ =ᶠ[𝓝 z] (0 : ℂ → ℂ) :=
      Filter.Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds hz')
        (fun y hy => Function.notMem_support.mp (fun h => hy (hμsupp h)))
    have hzero : fderiv ℝ μ z = 0 := by
      simpa only [Pi.zero_def, fderiv_fun_const] using hloc.fderiv_eq (𝕜 := ℝ)
    exact hz (by simp [α, wirtingerDeriv_apply, hzero])
  have hαcompact : HasCompactSupport α :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure
      (closure_minimal hαsupp isClosed_closedBall)
  have hαp : MemLp α ∞ CMeasure := hαc.memLp_of_hasCompactSupport hαcompact
  have hμp : MemLp μ ∞ CMeasure :=
    memLp_top_of_bound hμ.continuous.aestronglyMeasurable K (Eventually.of_forall hμK)
  let m := hμp.toLp μ
  have hm : ‖m‖ ≤ K := by
    rw [Lp.norm_def, eLpNorm_congr_ae hμp.coeFn_toLp, eLpNorm_exponent_top hμ.continuous.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal K.coe_nonneg
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hμK))
  have hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0 := by
    filter_upwards [hμp.coeFn_toLp] with z hz h
    exact hz.trans (Function.notMem_support.mp (fun hh => h (hμsupp hh)))
  obtain ⟨p, hp, _, S, X, Y, hS, _, hSD, hX, hY, hsY, hCS, heS⟩ :=
    exists_continuous_weakBeltrami_potential_with_source m K hK hm hαp hms hαsupp
  have hp1 : 1 ≤ p := one_le_two.trans hp.le
  have hYint : Integrable Y CMeasure := by
    have : IsFiniteMeasure ((CMeasure).restrict (closedBall c r)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall c r).measure_lt_top.ne
    exact (integrableOn_iff_integrable_of_support_subset hsY).1 ((hY.restrict _).integrable hp1)
  have hS0 := tendsto_Cauchy_representative_cobounded hYint hsY hS hCS
  let A := Complex.exp ∘ S
  let B := fun z => μ z * A z
  have hAc : Continuous A := Complex.continuous_exp.comp hS
  have hBc : Continuous B := hμ.continuous.mul hAc
  have hA1 : Tendsto A (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa only [Complex.exp_zero] using (Complex.continuous_exp.continuousAt (x := 0)).tendsto.comp hS0
  have hBs : support B ⊆ closedBall c r := by
    intro z hz
    exact hμsupp (fun hh => hz (by simp [B, hh]))
  let AX := fun z => A z * X z
  let AY := fun z => A z * Y z
  have hAD : HasWeakFDerivOn CMeasure Whole A (fun z => wirtingerPartsCLM (AX z) (AY z)) :=
    weak_exp_wirtinger hS hSD
  have hADl (L : Set ℂ) (hL : IsCompact L) (_ : L ⊆ (Whole : Set ℂ)) :
      MemLp (fun z => wirtingerPartsCLM (AX z) (AY z)) 2 ((CMeasure).restrict L) := by
    have : IsFiniteMeasure ((CMeasure).restrict L) := isFiniteMeasure_restrict.2 hL.measure_lt_top.ne
    have hAX : MemLp AX 2 ((CMeasure).restrict L) :=
      (memLp_restrict_compact_of_continuous hAc hL ∞).smul ((hX.restrict L).mono_exponent hp.le)
    have hAY : MemLp AY 2 ((CMeasure).restrict L) :=
      (memLp_restrict_compact_of_continuous hAc hL ∞).smul ((hY.restrict L).mono_exponent hp.le)
    exact hAX.wirtingerPartsCLM hAY
  have hμD : HasWeakFDerivOn CMeasure Whole μ (fun z => wirtingerPartsCLM (α z) (β z)) :=
    (hμ.contDiffOn.hasWeakFDerivOn_fderiv (μ := CMeasure) (Ω := Whole)).congr_ae_deriv
      (Eventually.of_forall fun z => fderiv_eq_wirtingerPartsCLM μ z)
  have hBprod := hμD.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℂ)
    (p := 2) (p' := 2) (q := 2) (q' := 2)
    (by simp) (by simp) (by simp) (by simp) ENNReal.inv_two_add_inv_two.le
    ENNReal.inv_two_add_inv_two.le ENNReal.inv_two_add_inv_two.le hAD
    (fun L hL _ => memLp_restrict_compact_of_continuous hμ.continuous hL 2)
    (fun L hL _ => memLp_restrict_compact_of_continuous (hαc.wirtingerPartsCLM hβc) hL 2)
    (fun L hL _ => memLp_restrict_compact_of_continuous hAc hL 2)
    hADl
  let Q := fun z => β z * A z + μ z * AY z
  have hBD : HasWeakFDerivOn CMeasure Whole B (fun z => wirtingerPartsCLM (AY z) (Q z)) := by
    apply hBprod.congr_ae_deriv
    filter_upwards [ae_restrict_of_ae heS, ae_restrict_of_ae hμp.coeFn_toLp] with z hz hmz
    have hYz : Y z = μ z * X z + α z := by rw [hz, hmz]
    ext w : 1
    simp only [add_apply, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
      wirtingerPartsCLM_apply, smul_eq_mul, AX, AY, Q]
    rw [hYz]
    ring
  have hAB : HasWeakConjWirtingerDerivOn CMeasure Whole A AY :=
    hAD.hasWeakConjWirtingerDerivOn.congr_ae_deriv (Eventually.of_forall fun z => by
      simp only [wirtingerPartsCLM_apply, smul_eq_mul, map_one, one_mul, Complex.conj_I, neg_mul]
      linear_combination ((AX z - AY z) / 2) * Complex.I_sq)
  obtain ⟨χ, hχ, hχinf, hχD⟩ := exists_contDiff_normalized_of_weakWirtinger_compatibility
    hAc hBc hA1 hBs hAB hBD
  have hA0 (z : ℂ) : A z ≠ 0 := Complex.exp_ne_zero _
  have hLoc : IsLocalHomeomorph χ := by
    intro z
    let L := wirtingerPartsCLM (A z) (μ z * A z)
    have hLj : Injective L := by
      apply (injective_iff_map_eq_zero L).2
      intro w hw
      change wirtingerPartsCLM (A z) (μ z * A z) w = 0 at hw
      rw [wirtingerPartsCLM_apply, smul_eq_mul, smul_eq_mul] at hw
      have he : w + conj w * μ z = 0 := by
        have h : (w + conj w * μ z) * A z = 0 := by linear_combination hw
        exact (mul_eq_zero.mp h).resolve_right (hA0 z)
      have hm : ‖w‖ = ‖w‖ * ‖μ z‖ := by
        simpa only [norm_neg, norm_mul, Complex.norm_conj] using
          congrArg norm (eq_neg_of_add_eq_zero_left he)
      have hμz : ‖μ z‖ < 1 := (hμK z).trans_lt (by exact_mod_cast hK)
      by_contra h
      have hp := norm_pos_iff.mpr h
      nlinarith
    let e : ℂ ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofInjectiveEndo L.toLinearMap hLj)
    have hE : HasFDerivAt χ (e : ℂ →L[ℝ] ℂ) z := hχD z
    exact ⟨hχ.contDiffAt.toOpenPartialHomeomorph χ hE one_ne_zero,
      hχ.contDiffAt.mem_toOpenPartialHomeomorph_source hE one_ne_zero,
      (hχ.contDiffAt.toOpenPartialHomeomorph_coe hE one_ne_zero).symm⟩
  exact ⟨χ, A, hχ, hAc, hA0, hχinf, hχD, hLoc, isProperMap_of_tendsto_sub_id hχ.continuous hχinf⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_normalized_Beltrami_localHomeomorph
