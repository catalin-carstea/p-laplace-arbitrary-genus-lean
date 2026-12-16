module

public import NormalizedBeltramiCauchy
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Lp
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib.MeasureTheory.Measure.OpenPos

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "Whole" => (⊤ : Opens ℂ)

theorem exists_holderConjugate_lt_two {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ q : ℝ≥0∞, ENNReal.HolderConjugate p q ∧ q < 2 := by
  let q := (1 - p⁻¹)⁻¹
  have hpInv : p⁻¹ < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_lt_inv.2 hp
  have hpInv1 : p⁻¹ ≤ 1 := hpInv.le.trans (by norm_num)
  have hsum : p⁻¹ + q⁻¹ = 1 := by
    dsimp only [q]
    rw [inv_inv, add_comm, tsub_add_cancel_of_le hpInv1]
  refine ⟨q, ENNReal.holderConjugate_iff.2 hsum, ?_⟩
  by_contra! hq
  have h : p⁻¹ + q⁻¹ < (2 : ℝ≥0∞)⁻¹ + 2⁻¹ :=
    (add_le_add_right (ENNReal.inv_le_inv.2 hq) _).trans_lt
      (ENNReal.add_lt_add_right (ENNReal.inv_ne_top.2 (by simp : (2 : ℝ≥0∞) ≠ 0)) hpInv)
  rw [hsum, ENNReal.inv_two_add_inv_two] at h
  exact (lt_irrefl _ h)

/-- Quantitative pointwise Cauchy bound for the continuous representative,
uniform on any fixed output disk and over all data on one support disk. -/
theorem exists_Cauchy_rep_norm_bound
    {p : ℝ≥0∞} (hp : 2 < p) [Fact (1 ≤ p)] (c : ℂ) (r R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B S : ℂ → ℂ} (hB : MemLp B p CMeasure),
      support B ⊆ closedBall c r → Continuous S → cauchyTransform B =ᵐ[CMeasure] S →
      ∀ z ∈ closedBall c R, ‖S z‖ ≤ C * ‖hB.toLp B‖ := by
  obtain ⟨q, hq, hqt⟩ := exists_holderConjugate_lt_two hp
  let _ : p.HolderConjugate q := hq
  let C := Real.pi⁻¹ * (eLpNorm (truncatedCauchyKernel (r + (R + 1))) q CMeasure).toReal
  refine ⟨C, by positivity, fun {B S} hB hs hS hEq z hz => ?_⟩
  have hzm : z ∈ ball c (R + 1) :=
    mem_ball.2 ((mem_closedBall.1 hz).trans_lt (lt_add_one _))
  have hbound : ∀ᵐ w ∂CMeasure, w ∈ ball c (R + 1) → ‖S w‖ ≤ C * ‖hB.toLp B‖ := by
    filter_upwards [hEq] with w hw hwBall
    rw [← hw, Lp.norm_def, eLpNorm_congr_ae hB.coeFn_toLp]
    exact norm_cauchyTransform_le (q := q) hqt hB hs (ball_subset_closedBall hwBall)
  by_contra! h
  let W := ball c (R + 1) ∩ {w | C * ‖hB.toLp B‖ < ‖S w‖}
  have hWO : IsOpen W := isOpen_ball.inter (isOpen_lt continuous_const hS.norm)
  have hW : ∀ᵐ w ∂CMeasure, w ∉ W := by
    filter_upwards [hbound] with w hw hwW
    exact (not_lt_of_ge (hw hwW.1)) hwW.2
  have hWZ : CMeasure W = 0 := by simpa only [not_not, ofPred_mem_eq] using ae_iff.1 hW
  exact (hWO.measure_pos (μ := CMeasure) ⟨z, hzm, h⟩).ne' hWZ

private theorem eLpNorm_wirtingerPartsCLM_toReal_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : ℂ → ℂ} (ha : MemLp a p CMeasure) (hb : MemLp b p CMeasure) :
    (eLpNorm (fun z => wirtingerPartsCLM (a z) (b z)) p CMeasure).toReal ≤
      (eLpNorm a p CMeasure).toReal + (eLpNorm b p CMeasure).toReal := by
  have h1 : eLpNorm (fun z => wirtingerPartsCLM (a z) (b z)) p CMeasure ≤
      eLpNorm ((fun z => ‖a z‖) + fun z => ‖b z‖) p CMeasure := by
    apply eLpNorm_mono_ae (ha.wirtingerPartsCLM hb).aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    change ‖wirtingerPartsCLM (a z) (b z)‖ ≤ |‖a z‖ + ‖b z‖|
    rw [abs_of_nonneg (by positivity)]
    exact norm_wirtingerPartsCLM_le (a z) (b z)
  have h2 := h1.trans (eLpNorm_add_le Fact.out)
  rw [eLpNorm_norm _ ha.aestronglyMeasurable, eLpNorm_norm _ hb.aestronglyMeasurable] at h2
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha.eLpNorm_ne_top, hb.eLpNorm_ne_top⟩)
    h2).trans_eq (ENNReal.toReal_add ha.eLpNorm_ne_top hb.eLpNorm_ne_top)

/-- A global quantitative Hölder estimate for each continuous Cauchy
representative. The constant depends on the exponent, with no dependence
on the source support or on the representative chosen. -/
theorem exists_Cauchy_rep_dist_bound {p : ℝ≥0∞} (hp : 2 < p)
    (hpTop : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {B S : ℂ → ℂ} (hB : MemLp B p CMeasure) {c : ℂ} {r : ℝ},
      support B ⊆ closedBall c r → Continuous S → cauchyTransform B =ᵐ[CMeasure] S →
      ∀ z w, dist (S z) (S w) ≤ C * ‖hB.toLp B‖ *
        dist z w ^ (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  obtain ⟨M, hM, hMorrey⟩ := MemWkpLoc.exists_dist_preciseRepresentative_le (F := ℂ) hp
  have hp1 : 1 < p := (show (1 : ℝ≥0∞) < 2 by norm_num).trans hp
  let Be := beurlingLp (F := ℂ) p hp1 hpTop
  refine ⟨M * (‖Be‖ + 1), by positivity, fun {B S} hB {c r} hs hS hEq z w => ?_⟩
  let U := cauchyTransform B
  let A := fun z => Be (hB.toLp B) z
  let D := fun z => wirtingerPartsCLM (A z) (B z)
  have hU : MemWkpLoc p univ 1 U := memWkpLoc_one_cauchyTransform_of_memLp hp1 hpTop hB hs _
  have hD : HasWeakFDerivOn CMeasure Whole U D :=
    hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hpTop hB hs Whole
  have hAe : U =ᵐ[(CMeasure).restrict (Whole : Set ℂ)] S := ae_restrict_of_ae hEq
  have hRep : EqOn (TauCeti.MeasureTheory.preciseRepresentative CMeasure U) S (Whole : Set ℂ) :=
    TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn (Whole).isOpen hD.locallyIntegrableOn
      hAe hS.continuousOn
  have h := hMorrey (Ω := Whole) hU hD (x := z) (y := w) (by simp)
  rw [hRep (by simp), hRep (by simp)] at h
  have hAD : MemLp D p CMeasure := (Lp.memLp (Be (hB.toLp B))).wirtingerPartsCLM hB
  have hBound :
      (eLpNorm D p ((CMeasure).restrict (ball z (2 * dist z w)))).toReal ≤
        (‖Be‖ + 1) * ‖hB.toLp B‖ := by
    calc
      _ ≤ (eLpNorm D p CMeasure).toReal := ENNReal.toReal_mono hAD.eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
      _ ≤ (eLpNorm A p CMeasure).toReal + (eLpNorm B p CMeasure).toReal :=
        eLpNorm_wirtingerPartsCLM_toReal_le (Lp.memLp (Be (hB.toLp B))) hB
      _ = ‖Be (hB.toLp B)‖ + ‖hB.toLp B‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hB.coeFn_toLp]
      _ ≤ (‖Be‖ + 1) * ‖hB.toLp B‖ := by
        rw [add_mul, one_mul]
        exact add_le_add_left (Be.le_opNorm _) _
  refine h.trans ?_
  rw [mul_assoc M (‖Be‖ + 1)]
  gcongr

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_Cauchy_rep_norm_bound
#print axioms PLaplaceGenus.exists_Cauchy_rep_dist_bound
