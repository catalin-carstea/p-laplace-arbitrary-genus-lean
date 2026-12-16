module

import BeurlingNearTwo
public import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
public import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Local.Morrey
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.MeasureTheory.Function.PreciseRepresentative

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped NNReal ENNReal Topology

noncomputable section

namespace PLaplaceGenus

local notation "CLp" => fun p : ℝ≥0∞ => Lp ℂ p (volume : Measure ℂ)
local notation "CMeasure" => (volume : Measure ℂ)

private def linftyMulCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : CLp ∞) : CLp p →L[ℂ] CLp p :=
  LinearMap.mkContinuous
    { toFun := fun f => m • f
      map_add' := Lp.add_smul m
      map_smul' := fun c f => (Lp.smul_comm c m f).symm }
    ‖m‖ (Lp.norm_smul_le m)

private theorem norm_linftyMulCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : CLp ∞) :
    ‖linftyMulCLM (p := p) m‖ ≤ ‖m‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg m) _

private theorem exists_linftyBeurlingLp_solve {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞)
    [Fact (1 ≤ p)] (m : CLp ∞)
    (h : ‖m‖ * ‖beurlingLp (F := ℂ) p hp hpTop‖ < 1) (a : CLp p) :
    ∃ g : CLp p, g - m • (beurlingLp p hp hpTop g) = a := by
  let T := (linftyMulCLM (p := p) m).comp (beurlingLp (F := ℂ) p hp hpTop)
  have hT : ‖T‖ < 1 :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_linftyMulCLM_le m) (norm_nonneg _))).trans_lt h
  let A := Units.oneSub T hT
  let g := (↑A⁻¹ : CLp p →L[ℂ] CLp p) a
  have hA : (A : CLp p →L[ℂ] CLp p) = 1 - T := rfl
  have hg : (A : CLp p →L[ℂ] CLp p) g = a :=
    congrArg (fun L : CLp p →L[ℂ] CLp p => L a) (Units.mul_inv A)
  rw [hA] at hg
  exact ⟨g, hg⟩

/-- The Beurling source equation has at most one solution at any
Lebesgue exponent with the strict contraction bound. -/
theorem eq_of_linftyBeurlingLp_solve
    {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) [Fact (1 ≤ p)]
    (m : CLp ∞) (h : ‖m‖ * ‖beurlingLp (F := ℂ) p hp hpTop‖ < 1)
    {a g g' : CLp p}
    (hg : g - m • beurlingLp (F := ℂ) p hp hpTop g = a)
    (hg' : g' - m • beurlingLp (F := ℂ) p hp hpTop g' = a) :
    g = g' := by
  let T := (linftyMulCLM (p := p) m).comp (beurlingLp (F := ℂ) p hp hpTop)
  have hT : ‖T‖ < 1 :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_linftyMulCLM_le m) (norm_nonneg _))).trans_lt h
  let A := Units.oneSub T hT
  have hA : (A : CLp p →L[ℂ] CLp p) g = (A : CLp p →L[ℂ] CLp p) g' := hg.trans hg'.symm
  have hInv : ∀ z : CLp p, (↑A⁻¹ : CLp p →L[ℂ] CLp p) ((A : CLp p →L[ℂ] CLp p) z) = z :=
    fun z => congrArg (fun L : CLp p →L[ℂ] CLp p => L z) (Units.inv_mul A)
  rw [← hInv g, ← hInv g', hA]

/-- Bounded coefficients supported in a closed disk admit a
continuous weak solution of ∂̄S - μ ∂S = α, with local Sobolev
exponent strictly above two. The actual weak Wirtinger parts are
returned as functions. -/
theorem exists_continuous_weakBeltrami_potential_at_exponent_of_memLp
    {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) [Fact (1 ≤ p)]
    (m : CLp ∞) (hbound : ‖m‖ * ‖beurlingLp (F := ℂ) p
      ((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp) hpTop‖ < 1)
    {α : ℂ → ℂ} (hαp : MemLp α p CMeasure) {c : ℂ} {r : ℝ}
    (hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0)
    (hαs : support α ⊆ closedBall c r) :
    ∃ S a b : ℂ → ℂ, Continuous S ∧ MemWkpLoc p univ 1 S ∧
      HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) S (fun z => wirtingerPartsCLM (a z) (b z)) ∧
      MemLp a p CMeasure ∧ MemLp b p CMeasure ∧
      support b ⊆ closedBall c r ∧ cauchyTransform b =ᵐ[CMeasure] S ∧
      (∀ᵐ z ∂CMeasure, b z = m z * a z + α z) := by
  have hp1 : 1 < p := (show (1 : ℝ≥0∞) < 2 by norm_num).trans hp
  let B := beurlingLp (F := ℂ) p hp1 hpTop
  let A := hαp.toLp α
  obtain ⟨g, hg⟩ := exists_linftyBeurlingLp_solve hp1 hpTop m hbound A
  let a := fun z => B g z
  let b := (closedBall c r).indicator (fun z => g z)
  have hEq : ∀ᵐ z ∂CMeasure, g z = m z * a z + α z := by
    have h : g = m • B g + A := (sub_eq_iff_eq_add.mp hg).trans (add_comm _ _)
    filter_upwards [Lp.coeFn_add (m • B g) A, Lp.coeFn_lpSMul (r := p) m (B g), hαp.coeFn_toLp]
      with z hsum hmul hαz
    calc
      g z = (m • B g + A) z := congrArg (fun v : CLp p => v z) h
      _ = m z * a z + α z := by
        rw [hsum, Pi.add_apply, hmul, Pi.smul_apply', hαz]
        rfl
  have hbg : ∀ᵐ z ∂CMeasure, g z = b z := by
    filter_upwards [hEq, hms] with z hz hmz
    by_cases h : z ∈ closedBall c r
    · exact (indicator_of_mem h _).symm
    · have ha : α z = 0 := Function.notMem_support.mp (fun h' => h (hαs h'))
      rw [hz, hmz h, ha, zero_mul, add_zero, show b z = 0 from indicator_of_notMem h _]
  have hbp : MemLp b p CMeasure := (Lp.memLp g).ae_eq hbg
  have hbToLp : hbp.toLp b = g := by
    rw [← Lp.toLp_coeFn g (Lp.memLp g), MemLp.toLp_eq_toLp_iff]
    exact Filter.EventuallyEq.symm hbg
  have hbs : support b ⊆ closedBall c r := support_indicator_subset
  let U := cauchyTransform b
  let S := TauCeti.MeasureTheory.preciseRepresentative CMeasure U
  have hU : MemWkpLoc p (univ : Set ℂ) 1 U :=
    memWkpLoc_one_cauchyTransform_of_memLp hp1 hpTop hbp hbs _
  have hUc : Continuous S := by
    apply continuousOn_univ.1
    change ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative CMeasure U) (↑(⊤ : Opens ℂ))
    exact MemWkpLoc.continuousOn_preciseRepresentative (Ω := (⊤ : Opens ℂ)) hp hU
  have hae : U =ᵐ[(CMeasure).restrict ((⊤ : Opens ℂ) : Set ℂ)] S :=
    MemLpLoc.ae_eq_preciseRepresentative (Ω := (⊤ : Opens ℂ)) hp1.le hU.memLpLoc
  have hD := hasWeakFDerivOn_cauchyTransform_of_memLp hp1 hpTop hbp hbs (⊤ : Opens ℂ)
  rw [hbToLp] at hD
  have hS : HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) S (fun z => wirtingerPartsCLM (a z) (b z)) :=
    hD.congr_ae hae
  refine ⟨S, a, b, hUc, hU.congr_ae hae, hS, Lp.memLp (B g), hbp, hbs,
    by simpa only [Opens.coe_top, Measure.restrict_univ] using hae, ?_⟩
  filter_upwards [hEq, hbg] with z hz hbz
  exact hbz.symm.trans hz

/-- A bounded measurable coefficient and a bounded source on the
same supporting disk give a continuous weak potential at any
supercritical exponent with the strict contraction bound. -/
theorem exists_continuous_weakBeltrami_potential_at_exponent
    {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ ∞) [Fact (1 ≤ p)]
    (m : CLp ∞) (hbound : ‖m‖ * ‖beurlingLp (F := ℂ) p
      ((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp) hpTop‖ < 1)
    {α : ℂ → ℂ} (hα : MemLp α ∞ CMeasure) {c : ℂ} {r : ℝ}
    (hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0)
    (hαs : support α ⊆ closedBall c r) :
    ∃ S a b : ℂ → ℂ, Continuous S ∧ MemWkpLoc p univ 1 S ∧
      HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) S (fun z => wirtingerPartsCLM (a z) (b z)) ∧
      MemLp a p CMeasure ∧ MemLp b p CMeasure ∧
      support b ⊆ closedBall c r ∧ cauchyTransform b =ᵐ[CMeasure] S ∧
      (∀ᵐ z ∂CMeasure, b z = m z * a z + α z) := by
  have hαp : MemLp α p CMeasure :=
    hα.mono_exponent_of_measure_support_ne_top (fun _ hz => Function.notMem_support.mp
      (fun h => hz (hαs h))) (isCompact_closedBall c r).measure_lt_top.ne le_top
  exact exists_continuous_weakBeltrami_potential_at_exponent_of_memLp hp hpTop m hbound hαp hms hαs

/-- Choose a common exponent above two from the given strict ellipticity bound. -/
theorem exists_continuous_weakBeltrami_potential_with_source
    (m : CLp ∞) (K : ℝ≥0) (hK : K < 1) (hm : ‖m‖ ≤ K)
    {α : ℂ → ℂ} (hα : MemLp α ∞ CMeasure) {c : ℂ} {r : ℝ}
    (hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0)
    (hαs : support α ⊆ closedBall c r) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ ∞ ∧
      ∃ S a b : ℂ → ℂ, Continuous S ∧ MemWkpLoc p univ 1 S ∧
      HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) S (fun z => wirtingerPartsCLM (a z) (b z)) ∧
      MemLp a p CMeasure ∧ MemLp b p CMeasure ∧
      support b ⊆ closedBall c r ∧ cauchyTransform b =ᵐ[CMeasure] S ∧
      (∀ᵐ z ∂CMeasure, b z = m z * a z + α z) := by
  obtain ⟨p, hp, hpTop, hnorm⟩ := exists_beurlingLp_norm_lt_for_ellipticity K hK
  let _ : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  refine ⟨p, hp, hpTop, exists_continuous_weakBeltrami_potential_at_exponent hp hpTop m ?_ hα hms hαs⟩
  exact (mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_lt hnorm

/-- Continuous weak integrating factor data without its source-support certificate. -/
theorem exists_continuous_weakBeltrami_potential
    (m : CLp ∞) (K : ℝ≥0) (hK : K < 1) (hm : ‖m‖ ≤ K)
    {α : ℂ → ℂ} (hα : MemLp α ∞ CMeasure) {c : ℂ} {r : ℝ}
    (hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0)
    (hαs : support α ⊆ closedBall c r) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ ∞ ∧
      ∃ S a b : ℂ → ℂ, Continuous S ∧ MemWkpLoc p univ 1 S ∧
      HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) S (fun z => wirtingerPartsCLM (a z) (b z)) ∧
      MemLp a p CMeasure ∧ MemLp b p CMeasure ∧
      ∀ᵐ z ∂CMeasure, b z = m z * a z + α z := by
  obtain ⟨p, hp, hpt, S, a, b, hc, hSob, hD, hA, hB, _, _, he⟩ :=
    exists_continuous_weakBeltrami_potential_with_source m K hK hm hα hms hαs
  exact ⟨p, hp, hpt, S, a, b, hc, hSob, hD, hA, hB, he⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_continuous_weakBeltrami_potential
