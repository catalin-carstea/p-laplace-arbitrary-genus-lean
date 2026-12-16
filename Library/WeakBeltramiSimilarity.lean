module

public import WeakBeltramiGauge
import WeakBeltramiPotential
import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Lp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped NNReal ENNReal Topology

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

set_option maxHeartbeats 2800000 in
/-- The zeroth-order term of a bounded measurable weak Beltrami system
can be removed by multiplication by a continuous nonvanishing
factor. The remaining weak Beltrami equation has the original
principal coefficient. -/
theorem exists_continuous_weakBeltrami_gauge_with_memLp
    {Ω : Opens ℂ} {c : ℂ} {r : ℝ} (hΩr : (Ω : Set ℂ) ⊆ closedBall c r)
    {f μ α a b : ℂ → ℂ} (hf : ContinuousOn f Ω) (hμ : Measurable μ) (hα : Measurable α)
    {k d : ℝ≥0} (hk : k < 1)
    (hco : ∀ᵐ z ∂(CMeasure).restrict (Ω : Set ℂ), ‖μ z‖ ≤ (k : ℝ) ∧ ‖α z‖ ≤ (d : ℝ))
    (hfD : HasWeakFDerivOn CMeasure Ω f (fun z => wirtingerPartsCLM (a z) (b z)))
    (ha : MemLp a 2 ((CMeasure).restrict (Ω : Set ℂ)))
    (hb : MemLp b 2 ((CMeasure).restrict (Ω : Set ℂ)))
    (he : ∀ᵐ z ∂(CMeasure).restrict (Ω : Set ℂ), b z = μ z * a z + α z * f z) :
    ∃ S A : ℂ → ℂ, Continuous S ∧
      HasWeakFDerivOn CMeasure Ω (fun z => Complex.exp (-S z) * f z)
        (fun z => wirtingerPartsCLM (A z) (μ z * A z)) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → MemLp A 2 ((CMeasure).restrict K) := by
  classical
  let m := (Ω : Set ℂ).indicator μ
  let g := (Ω : Set ℂ).indicator α
  have hm : Measurable m := hμ.indicator Ω.isOpen.measurableSet
  have hg : Measurable g := hα.indicator Ω.isOpen.measurableSet
  have hco0 := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hco
  have hmB : ∀ᵐ z ∂CMeasure, ‖m z‖ ≤ (k : ℝ) := by
    filter_upwards [hco0] with z hz
    by_cases hin : z ∈ (Ω : Set ℂ)
    · rw [show m z = μ z from indicator_of_mem hin μ]
      exact (hz hin).1
    · rw [show m z = 0 from indicator_of_notMem hin μ, norm_zero]
      exact k.coe_nonneg
  have hgB : ∀ᵐ z ∂CMeasure, ‖g z‖ ≤ (d : ℝ) := by
    filter_upwards [hco0] with z hz
    by_cases hin : z ∈ (Ω : Set ℂ)
    · rw [show g z = α z from indicator_of_mem hin α]
      exact (hz hin).2
    · rw [show g z = 0 from indicator_of_notMem hin α, norm_zero]
      exact d.coe_nonneg
  have hmp := memLp_top_of_bound hm.aestronglyMeasurable (k : ℝ) hmB
  have hgp := memLp_top_of_bound hg.aestronglyMeasurable (d : ℝ) hgB
  let M := hmp.toLp m
  have hM : ‖M‖ ≤ (k : ℝ) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hmp.coeFn_toLp]
    apply ENNReal.toReal_le_of_le_ofReal k.coe_nonneg
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hmB
  have hMzero : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → M z = 0 := by
    filter_upwards [hmp.coeFn_toLp] with z hz hn
    exact hz.trans (indicator_of_notMem (fun h => hn (hΩr h)) μ)
  have hgs : support g ⊆ closedBall c r := support_indicator_subset.trans hΩr
  obtain ⟨p, hp, hpTop, S, A, B, hS, _, hSD, hAp, hBp, hSB⟩ :=
    exists_continuous_weakBeltrami_potential M k hk hM hgp hMzero hgs
  have hSB' : ∀ᵐ z ∂(CMeasure).restrict (Ω : Set ℂ), B z = μ z * A z + α z := by
    filter_upwards [ae_restrict_of_ae hSB, ae_restrict_of_ae hmp.coeFn_toLp,
      ae_restrict_mem (μ := CMeasure) Ω.isOpen.measurableSet] with z hz hMz hmz
    rw [hz, hMz, show m z = μ z from indicator_of_mem hmz μ,
      show g z = α z from indicator_of_mem hmz α]
  have hSL (K : Set ℂ) (hK : IsCompact K) (_ : K ⊆ (Ω : Set ℂ)) :
      MemLp (fun z => wirtingerPartsCLM (A z) (B z)) 2 ((CMeasure).restrict K) := by
    have : IsFiniteMeasure ((CMeasure).restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact (((hAp.restrict K).mono_exponent hp.le)).wirtingerPartsCLM ((hBp.restrict K).mono_exponent hp.le)
  have hfL (K : Set ℂ) (_ : IsCompact K) (hKΩ : K ⊆ (Ω : Set ℂ)) :
      MemLp (fun z => wirtingerPartsCLM (a z) (b z)) 2 ((CMeasure).restrict K) :=
    (ha.wirtingerPartsCLM hb).mono_measure (Measure.restrict_mono_set CMeasure hKΩ)
  refine ⟨S, fun z => Complex.exp (-S z) * (a z - f z * A z), hS,
    weakBeltrami_exp_neg_mul hf hS.continuousOn hfD (hSD.mono le_top) hfL hSL he hSB', ?_⟩
  intro K hK hKΩ
  have : IsFiniteMeasure ((CMeasure).restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hFtop := memLp_continuousOn_compact hK (hf.mono hKΩ) ∞
  have hEtop := memLp_continuousOn_compact hK ((Complex.continuous_exp.comp hS.neg).continuousOn) ∞
  have hap := ha.mono_measure (Measure.restrict_mono_set CMeasure hKΩ)
  have hAp' := (hAp.restrict K).mono_exponent hp.le
  exact hEtop.smul (hap.sub (hFtop.smul hAp'))

/-- The zeroth-order term of a bounded measurable weak Beltrami system
can be removed by multiplication by a continuous nonvanishing factor. -/
theorem exists_continuous_weakBeltrami_gauge
    {Ω : Opens ℂ} {c : ℂ} {r : ℝ} (hΩr : (Ω : Set ℂ) ⊆ closedBall c r)
    {f μ α a b : ℂ → ℂ} (hf : ContinuousOn f Ω) (hμ : Measurable μ) (hα : Measurable α)
    {k d : ℝ≥0} (hk : k < 1)
    (hco : ∀ᵐ z ∂(CMeasure).restrict (Ω : Set ℂ), ‖μ z‖ ≤ (k : ℝ) ∧ ‖α z‖ ≤ (d : ℝ))
    (hfD : HasWeakFDerivOn CMeasure Ω f (fun z => wirtingerPartsCLM (a z) (b z)))
    (ha : MemLp a 2 ((CMeasure).restrict (Ω : Set ℂ)))
    (hb : MemLp b 2 ((CMeasure).restrict (Ω : Set ℂ)))
    (he : ∀ᵐ z ∂(CMeasure).restrict (Ω : Set ℂ), b z = μ z * a z + α z * f z) :
    ∃ S A : ℂ → ℂ, Continuous S ∧
      HasWeakFDerivOn CMeasure Ω (fun z => Complex.exp (-S z) * f z)
        (fun z => wirtingerPartsCLM (A z) (μ z * A z)) := by
  obtain ⟨S, A, hS, hD, _⟩ :=
    exists_continuous_weakBeltrami_gauge_with_memLp hΩr hf hμ hα hk hco hfD ha hb he
  exact ⟨S, A, hS, hD⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_continuous_weakBeltrami_gauge

#print axioms PLaplaceGenus.exists_continuous_weakBeltrami_gauge_with_memLp
