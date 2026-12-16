module

public import WeakBeltramiPotential
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Pompeiu.Weak
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Weyl
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Measure.OpenPos

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "Whole" => (⊤ : Opens ℂ)

private theorem hasWeakConjWirtingerDerivOn_of_parts
    {U : Opens ℂ} {f a b : ℂ → ℂ}
    (hD : HasWeakFDerivOn CMeasure U f (fun z => wirtingerPartsCLM (a z) (b z))) :
    HasWeakConjWirtingerDerivOn CMeasure U f b := by
  apply hD.hasWeakConjWirtingerDerivOn.congr_ae_deriv
  refine Eventually.of_forall fun z => ?_
  simp only [wirtingerPartsCLM_apply, smul_eq_mul, map_one, one_mul, Complex.conj_I, neg_mul]
  linear_combination ((a z - b z) / 2) * Complex.I_sq

/-- The Cauchy representation for a compactly supported weak map
holds even before the map is known to be continuous. -/
theorem compact_weakWirtinger_ae_eq_cauchy
    {f a b : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : support f ⊆ closedBall c r) (hs : support b ⊆ closedBall c r)
    (hb : Integrable b CMeasure)
    (hD : HasWeakFDerivOn CMeasure Whole f (fun z => wirtingerPartsCLM (a z) (b z))) :
    f =ᵐ[CMeasure] cauchyTransform b := by
  let U := cauchyTransform b
  obtain ⟨v, hv, heq⟩ :=
    (hasWeakConjWirtingerDerivOn_of_parts hD).exists_differentiableOn_ae_eq_cauchyTransform_add hb
  have heq' : f =ᵐ[CMeasure] U + v := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using heq
  have hvc : Continuous v := (differentiableOn_univ.1 hv).continuous
  let W := (closedBall c r)ᶜ
  have hWO : IsOpen W := isClosed_closedBall.isOpen_compl
  have hUC : ContinuousOn U W :=
    (differentiableOn_cauchyTransform_compl_tsupport hb).continuousOn.mono
      (compl_subset_compl.mpr (closure_minimal hs isClosed_closedBall))
  have hae : U + v =ᵐ[(CMeasure).restrict W] (0 : ℂ → ℂ) := by
    filter_upwards [ae_restrict_of_ae heq', ae_restrict_mem (μ := CMeasure) hWO.measurableSet]
      with z hz hWz
    exact hz.symm.trans (Function.notMem_support.mp fun hh => hWz (hf hh))
  have hPoint : EqOn (U + v) 0 W :=
    Measure.eqOn_open_of_ae_eq hae hWO (hUC.add hvc.continuousOn) continuousOn_const
  have hbcompact : HasCompactSupport b :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_closedBall)
  have hU := hbcompact.tendsto_cauchyTransform_cobounded hb
  have hfar : W ∈ Bornology.cobounded ℂ := (isCompact_closedBall c r).isBounded
  have hvt : Tendsto v (Bornology.cobounded ℂ) (𝓝 0) := by
    have he : (fun z => -cauchyTransform b z) =ᶠ[Bornology.cobounded ℂ] v :=
      Filter.Eventually.mono hfar fun z hz => by
        have h := hPoint hz
        change U z + v z = 0 at h
        exact (eq_neg_of_add_eq_zero_right h).symm
    simpa only [neg_zero] using hU.neg.congr' he
  have hv₀ : v = fun _ => 0 := (differentiableOn_univ.1 hv).eq_const_of_tendsto_cocompact
    (by simpa only [Metric.cobounded_eq_cocompact] using hvt)
  rw [show v = (0 : ℂ → ℂ) from hv₀, add_zero] at heq'
  exact heq'

private theorem ae_eq_beurling_of_weak_cauchy
    {f a b : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ (∞ : ℝ≥0∞))
    [Fact (1 ≤ p)] {c : ℂ} {r : ℝ}
    (hb : MemLp b p CMeasure) (hs : support b ⊆ closedBall c r)
    (hD : HasWeakFDerivOn CMeasure Whole f (fun z => wirtingerPartsCLM (a z) (b z)))
    (hEq : f =ᵐ[CMeasure] cauchyTransform b) :
    a =ᵐ[CMeasure] fun z => beurlingLp (F := ℂ) p hp hpt (hb.toLp b) z := by
  have hC := hasWeakFDerivOn_cauchyTransform_of_memLp hp hpt hb hs Whole
  have hPart := (hD.congr_ae (ae_restrict_of_ae hEq)).ae_eq hC
  rw [Opens.coe_top, Measure.restrict_univ] at hPart
  filter_upwards [hPart] with z hz
  exact (wirtingerPartsCLM_inj.1 hz).1

private theorem linftyBeurling_source_of_ae_parts
    {a b q : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ (∞ : ℝ≥0∞))
    [Fact (1 ≤ p)] (m : Lp ℂ ∞ CMeasure) (hb : MemLp b p CMeasure)
    (hq : MemLp q p CMeasure)
    (ha : a =ᵐ[CMeasure] fun z => beurlingLp (F := ℂ) p hp hpt (hb.toLp b) z)
    (he : ∀ᵐ z ∂CMeasure, b z = m z * a z + q z) :
    let g := hb.toLp b
    g - m • beurlingLp (F := ℂ) p hp hpt g = hq.toLp q := by
  intro g
  let Be := beurlingLp (F := ℂ) p hp hpt
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub g (m • Be g), hb.coeFn_toLp, hq.coeFn_toLp,
    Lp.coeFn_lpSMul (r := p) m (Be g), ha, he] with z hz hg hqz hmul hA hB
  rw [hz, Pi.sub_apply, show g z = b z from hg, hqz, hmul, Pi.smul_apply', hB, ← hA]
  change m z * a z + q z - m z * a z = q z
  ring

set_option maxHeartbeats 6000000 in
/-- A compactly supported (W^{1,2}) weak map with measurable
elliptic coefficient acquires a continuous representative and a
supercritical weak differential as soon as its inhomogeneity has
that exponent. No continuous representative of the input is assumed. -/
theorem exists_continuous_ae_eq_of_compact_weakBeltrami
    {p : ℝ≥0∞} (hp : 2 < p) (hpt : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ p)]
    (m : Lp ℂ ∞ CMeasure) (hm : ‖m‖ < 1)
    (hcon : ‖m‖ * ‖beurlingLp (F := ℂ) p
      ((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp) hpt‖ < 1)
    {f a b q : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : support f ⊆ closedBall c r) (hsb : support b ⊆ closedBall c r)
    (hsq : support q ⊆ closedBall c r)
    (hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0)
    (hb : MemLp b 2 CMeasure) (hq : MemLp q p CMeasure)
    (hD : HasWeakFDerivOn CMeasure Whole f (fun z => wirtingerPartsCLM (a z) (b z)))
    (he : ∀ᵐ z ∂CMeasure, b z = m z * a z + q z) :
    ∃ S a' b' : ℂ → ℂ, Continuous S ∧ f =ᵐ[CMeasure] S ∧ MemWkpLoc p univ 1 S ∧
      HasWeakFDerivOn CMeasure Whole S (fun z => wirtingerPartsCLM (a' z) (b' z)) ∧
      MemLp a' p CMeasure ∧ MemLp b' p CMeasure ∧ a =ᵐ[CMeasure] a' ∧ b =ᵐ[CMeasure] b' := by
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  have hhFin : IsFiniteMeasure ((CMeasure).restrict (closedBall c r)) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall c r).measure_lt_top.ne
  let _ := hhFin
  have hbInt : Integrable b CMeasure :=
    (integrableOn_iff_integrable_of_support_subset hsb).1 ((hb.restrict _).integrable one_le_two)
  have hF := compact_weakWirtinger_ae_eq_cauchy hf hsb hbInt hD
  have ha := ae_eq_beurling_of_weak_cauchy (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hb hsb hD hF
  obtain ⟨S, a', b', hS, hSp, hSD, ha', hb', hsb', hCb', he'⟩ :=
    exists_continuous_weakBeltrami_potential_at_exponent_of_memLp hp hpt m hcon hq hms hsq
  have hq₂ : MemLp q 2 CMeasure := hq.mono_exponent_of_measure_support_ne_top
    (fun z hz => Function.notMem_support.1 (fun h => hz (hsq h)))
    (isCompact_closedBall c r).measure_lt_top.ne hp.le
  have hb'₂ : MemLp b' 2 CMeasure := hb'.mono_exponent_of_measure_support_ne_top
    (fun z hz => Function.notMem_support.1 (fun h => hz (hsb' h)))
    (isCompact_closedBall c r).measure_lt_top.ne hp.le
  have ha₂' := ae_eq_beurling_of_weak_cauchy (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
    hb'₂ hsb' hSD hCb'.symm
  have hEq := linftyBeurling_source_of_ae_parts (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top m hb hq₂ ha he
  have hEq' := linftyBeurling_source_of_ae_parts (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top m hb'₂ hq₂ ha₂' he'
  have hn : ‖m‖ * ‖beurlingLp (F := ℂ) 2 (by norm_num) ENNReal.ofNat_ne_top‖ < 1 := by
    rw [beurlingLp_two]
    exact (mul_le_of_le_one_right (norm_nonneg _) norm_beurlingL2_le).trans_lt hm
  have hbEq : hb.toLp b = hb'₂.toLp b' :=
    eq_of_linftyBeurlingLp_solve (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top m hn hEq hEq'
  have hbAe : b =ᵐ[CMeasure] b' := (MemLp.toLp_eq_toLp_iff _ _).1 hbEq
  have haAe : a =ᵐ[CMeasure] a' := by
    rw [hbEq] at ha
    exact ha.trans ha₂'.symm
  have hCauchy : cauchyTransform b = cauchyTransform b' := by
    funext z
    rw [cauchyTransform_apply, cauchyTransform_apply]
    congr 1
    apply integral_congr_ae
    exact hbAe.mono fun w h => congrArg ((z - w)⁻¹ • ·) h
  exact ⟨S, a', b', hS, hF.trans (hCauchy ▸ hCb'), hSp, hSD, ha', hb', haAe, hbAe⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.compact_weakWirtinger_ae_eq_cauchy
#print axioms PLaplaceGenus.exists_continuous_ae_eq_of_compact_weakBeltrami
