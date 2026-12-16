module

public import WeakBeltramiPotential
import MeasurableBeltramiNormalizedMap
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.Analysis.Complex.Liouville

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "Whole" => (⊤ : Opens ℂ)

private theorem hasWeakFDerivOn_id_Wirtinger :
    HasWeakFDerivOn CMeasure Whole id (fun _ => wirtingerPartsCLM (1 : ℂ) 0) := by
  have h : ContDiffOn ℝ 1 (id : ℂ → ℂ) univ := contDiff_id.contDiffOn
  refine (h.hasWeakFDerivOn_fderiv (μ := CMeasure) (Ω := Whole)).congr_ae_deriv
    (Eventually.of_forall fun z => ?_)
  rw [fderiv_id]
  ext w : 1
  simp only [ContinuousLinearMap.id_apply, wirtingerPartsCLM_apply, smul_eq_mul, mul_one,
    mul_zero, add_zero]

/-- A normalized continuous weak solution with compactly supported
antiholomorphic part is recovered from that part by Cauchy transform.
Its holomorphic part minus one is the Beurling transform, for every
available supercritical exponent of the antiholomorphic part. -/
theorem normalized_weakWirtinger_eq_cauchy_and_beurling
    {χ A B : ℂ → ℂ} (hχ : Continuous χ)
    (hInf : Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0))
    (hχD : HasWeakFDerivOn CMeasure Whole χ (fun z => wirtingerPartsCLM (A z) (B z)))
    {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ p)]
    (hB : MemLp B p CMeasure) {c : ℂ} {r : ℝ} (hs : support B ⊆ closedBall c r) :
    let hp1 := (show (1 : ℝ≥0∞) < 2 by norm_num).trans hp
    (fun z => χ z - z) =ᵐ[CMeasure] cauchyTransform B ∧
      (fun z => A z - 1) =ᵐ[CMeasure] fun z => beurlingLp (F := ℂ) p hp1 hpTop (hB.toLp B) z := by
  let U := cauchyTransform B
  let S := TauCeti.MeasureTheory.preciseRepresentative CMeasure U
  have hp1 : 1 < p := (show (1 : ℝ≥0∞) < 2 by norm_num).trans hp
  let a := fun z => beurlingLp (F := ℂ) p hp1 hpTop (hB.toLp B) z
  have hUloc : MemWkpLoc p univ 1 U :=
    memWkpLoc_one_cauchyTransform_of_memLp hp1 hpTop hB hs _
  have hUae : U =ᵐ[(CMeasure).restrict (Whole : Set ℂ)] S :=
    MemLpLoc.ae_eq_preciseRepresentative (Ω := Whole) hp1.le hUloc.memLpLoc
  have hUS : U =ᵐ[CMeasure] S := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hUae
  have hSc : Continuous S :=
    continuousOn_univ.1 (MemWkpLoc.continuousOn_preciseRepresentative (Ω := Whole) hp hUloc)
  have hBint : Integrable B CMeasure := by
    have : IsFiniteMeasure ((CMeasure).restrict (closedBall c r)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall c r).measure_lt_top.ne
    exact (integrableOn_iff_integrable_of_support_subset hs).1 ((hB.restrict _).integrable hp1.le)
  have hSt := tendsto_Cauchy_representative_cobounded hBint hs hSc hUS
  have hSD : HasWeakFDerivOn CMeasure Whole S (fun z => wirtingerPartsCLM (a z) (B z)) :=
    (hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hpTop hB hs Whole).congr_ae hUae
  have hV : HasWeakFDerivOn CMeasure Whole (fun z => χ z - z)
      (fun z => wirtingerPartsCLM (A z - 1) (B z)) := by
    refine (hχD.sub hasWeakFDerivOn_id_Wirtinger).congr_ae_deriv (Eventually.of_forall fun z => ?_)
    change wirtingerPartsCLM (A z) (B z) - wirtingerPartsCLM 1 0 = _
    rw [← wirtingerPartsCLM_sub, sub_zero]
  have hw : HasWeakFDerivOn CMeasure Whole ((fun z => χ z - z) - S)
      (fun z => wirtingerPartsCLM (A z - 1 - a z) 0) := by
    refine (hV.sub hSD).congr_ae_deriv (Eventually.of_forall fun z => ?_)
    change wirtingerPartsCLM (A z - 1) (B z) - wirtingerPartsCLM (a z) (B z) = _
    rw [← wirtingerPartsCLM_sub, sub_self]
  have hw0 : HasWeakConjWirtingerDerivOn CMeasure Whole ((fun z => χ z - z) - S) 0 :=
    hw.hasWeakConjWirtingerDerivOn.congr_ae_deriv (Eventually.of_forall fun z => by
      simp only [wirtingerPartsCLM_apply, smul_eq_mul, map_one, one_mul, mul_zero, add_zero]
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, mul_zero]
      rfl)
  have hhol : Differentiable ℂ ((fun z => χ z - z) - S) :=
    differentiableOn_univ.1 (hw0.differentiableOn ((hχ.sub continuous_id).sub hSc).continuousOn)
  have he : (fun z => χ z - z) - S = fun _ => 0 := by
    apply hhol.eq_const_of_tendsto_cocompact
    rw [← Metric.cobounded_eq_cocompact]
    change Tendsto (fun z => χ z - z - S z) (Bornology.cobounded ℂ) (𝓝 0)
    simpa only [sub_zero] using hInf.sub hSt
  have hVS : (fun z => χ z - z) = S := by
    ext z
    exact sub_eq_zero.1 (congrFun he z)
  rw [hVS] at hV
  have hDae := hV.ae_eq hSD
  refine ⟨hVS ▸ hUS.symm, ?_⟩
  rw [Opens.coe_top, Measure.restrict_univ] at hDae
  filter_upwards [hDae] with z hz
  exact (wirtingerPartsCLM_inj.1 hz).1

/-- Read the normalized weak equation as the actual inhomogeneous
Beurling equation in a common Lebesgue exponent. -/
theorem normalized_weakBeltrami_source_equation
    {χ A B : ℂ → ℂ} (hχ : Continuous χ)
    (hInf : Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0))
    (hχD : HasWeakFDerivOn CMeasure Whole χ (fun z => wirtingerPartsCLM (A z) (B z)))
    {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ p)]
    (hB : MemLp B p CMeasure) {c : ℂ} {r : ℝ} (hs : support B ⊆ closedBall c r)
    (m : Lp ℂ ∞ CMeasure) {μ : ℂ → ℂ} (hμ : MemLp μ p CMeasure)
    (hm : (fun z => m z) =ᵐ[CMeasure] μ)
    (he : ∀ᵐ z ∂CMeasure, B z = m z * A z) :
    let hp1 := (show (1 : ℝ≥0∞) < 2 by norm_num).trans hp
    let g := hB.toLp B
    g - m • beurlingLp (F := ℂ) p hp1 hpTop g = hμ.toLp μ := by
  intro hp1 g
  let Be := beurlingLp (F := ℂ) p hp1 hpTop
  let q := m • Be g
  obtain ⟨_, ha⟩ := normalized_weakWirtinger_eq_cauchy_and_beurling hχ hInf hχD hp hpTop hB hs
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub g q, hB.coeFn_toLp, Lp.coeFn_lpSMul (r := p) m (Be g),
    hμ.coeFn_toLp, hm, he, ha] with z hsub hg hprod hμz hmz hBz hAz
  change (g - q) z = (hμ.toLp μ) z
  rw [hsub, Pi.sub_apply, show g z = B z from hg, hμz, show q z = m z * Be g z from hprod,
    hBz, ← show A z - 1 = Be g z from hAz, ← hmz]
  ring

/-- The normalized antiholomorphic source is bounded in terms of
the coefficient and one uniform strictly positive contraction gap. -/
theorem norm_Beltrami_source_le
    {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ p)]
    {K : ℝ≥0} (hK : K * ‖beurlingLp (F := ℂ) p hp hpTop‖ < 1)
    {m : Lp ℂ ∞ CMeasure} (hm : ‖m‖ ≤ K) {g s : Lp ℂ p CMeasure}
    (h : g - m • beurlingLp (F := ℂ) p hp hpTop g = s) :
    ‖g‖ ≤ ‖s‖ / (1 - K * ‖beurlingLp (F := ℂ) p hp hpTop‖) := by
  let Be := beurlingLp (F := ℂ) p hp hpTop
  have he : g = (m • Be g) + s := (sub_eq_iff_eq_add.1 h).trans (add_comm _ _)
  have hg : ‖g‖ ≤ ‖m • Be g‖ + ‖s‖ := (congrArg norm he).le.trans (norm_add_le _ _)
  have hs : ‖m • Be g‖ ≤ (K : ℝ) * ‖Be‖ * ‖g‖ := by
    calc
      _ ≤ ‖m‖ * ‖Be g‖ := Lp.norm_smul_le _ _
      _ ≤ K * (‖Be‖ * ‖g‖) :=
        mul_le_mul hm (Be.le_opNorm _) (norm_nonneg _) K.coe_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  apply (le_div_iff₀ (sub_pos.mpr hK)).2
  linarith [hg.trans (add_le_add_left hs _)]

end PLaplaceGenus

#print axioms PLaplaceGenus.normalized_weakWirtinger_eq_cauchy_and_beurling

#print axioms PLaplaceGenus.normalized_weakBeltrami_source_equation
#print axioms PLaplaceGenus.norm_Beltrami_source_le
