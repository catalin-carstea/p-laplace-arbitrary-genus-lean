module

public import WeakBeltramiPotential
import BeurlingNearTwo
import TauCeti.Analysis.Complex.Pompeiu.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

theorem tendsto_Cauchy_representative_cobounded {b S : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hb : Integrable b CMeasure) (hs : support b ⊆ closedBall c r) (hS : Continuous S)
    (hEq : cauchyTransform b =ᵐ[CMeasure] S) : Tendsto S (Bornology.cobounded ℂ) (𝓝 0) := by
  have hct : HasCompactSupport b :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure
      (closure_minimal hs isClosed_closedBall)
  have hsub : (closedBall c r)ᶜ ⊆ (tsupport b)ᶜ :=
    compl_subset_compl.mpr (closure_minimal hs isClosed_closedBall)
  have hctC : ContinuousOn (cauchyTransform b) (closedBall c r)ᶜ :=
    (differentiableOn_cauchyTransform_compl_tsupport hb).continuousOn.mono hsub
  have he : EqOn (cauchyTransform b) S (closedBall c r)ᶜ :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hEq) isClosed_closedBall.isOpen_compl hctC hS.continuousOn
  have hfar : (closedBall c r)ᶜ ∈ Bornology.cobounded ℂ := (isCompact_closedBall c r).isBounded
  exact (hct.tendsto_cauchyTransform_cobounded hb).congr' (Filter.Eventually.mono hfar (fun z hz => he hz))

/-- A compactly supported strictly elliptic measurable Beltrami
coefficient admits a continuous weak solution normalized at
infinity. This constructs the analytic candidate for the global
change of coordinates. -/
theorem exists_normalized_weakBeltrami_map_at_exponent
    {p : ℝ≥0∞} (hp : 2 < p) (hpTop : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ p)]
    (m : Lp ℂ ∞ CMeasure) (hbound : ‖m‖ * ‖beurlingLp (F := ℂ) p
      ((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp) hpTop‖ < 1)
    {c : ℂ} {r : ℝ} (hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0) :
    ∃ χ A B : ℂ → ℂ, Continuous χ ∧
      Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) χ (fun z => wirtingerPartsCLM (A z) (B z)) ∧
      MemLp (fun z => A z - 1) p CMeasure ∧ MemLp B p CMeasure ∧
      support B ⊆ closedBall c r ∧
      (∀ᵐ z ∂CMeasure, B z = m z * A z) := by
  let α := (closedBall c r).indicator (fun z => m z)
  have hα : MemLp α ∞ CMeasure := MemLp.indicator isClosed_closedBall.measurableSet.nullMeasurableSet (Lp.memLp m)
  have haes : α =ᵐ[CMeasure] fun z => m z := by
    filter_upwards [hms] with z hz
    by_cases hh : z ∈ closedBall c r
    · exact indicator_of_mem hh _
    · exact (indicator_of_notMem hh _).trans (hz hh).symm
  have hs : support α ⊆ closedBall c r := support_indicator_subset
  obtain ⟨S, a, b, hS, _, hD, hap, hbp, hbs, hae, he⟩ :=
    exists_continuous_weakBeltrami_potential_at_exponent hp hpTop m hbound hα hms hs
  let χ := fun z : ℂ => z + S z
  let A := fun z => a z + 1
  have hp1 : 1 ≤ p := (show (1 : ℝ≥0∞) ≤ 2 by norm_num).trans hp.le
  have : IsFiniteMeasure ((CMeasure).restrict (closedBall c r)) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall c r).measure_lt_top.ne
  have hb : Integrable b CMeasure :=
    (integrableOn_iff_integrable_of_support_subset hbs).1 ((hbp.restrict _).integrable hp1)
  have ht := tendsto_Cauchy_representative_cobounded hb hbs hS hae
  have hχ : Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [χ, add_sub_cancel_left] using ht
  have hid : HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) id
      (fun _ => ContinuousLinearMap.id ℝ ℂ) := by
    have h : ContDiffOn ℝ 1 (id : ℂ → ℂ) univ := contDiff_id.contDiffOn
    exact (h.hasWeakFDerivOn_fderiv (μ := CMeasure) (Ω := (⊤ : Opens ℂ))).congr_ae_deriv
      (Eventually.of_forall fun z => fderiv_id)
  have hχD : HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) χ
      (fun z => wirtingerPartsCLM (A z) (b z)) := by
    refine (hid.add hD).congr_ae_deriv (Eventually.of_forall fun z => ?_)
    ext w
    change ((ContinuousLinearMap.id ℝ ℂ + wirtingerPartsCLM (a z) (b z)) w) = _
    simp only [add_apply, ContinuousLinearMap.id_apply, wirtingerPartsCLM_apply, smul_eq_mul, A]
    ring
  refine ⟨χ, A, b, continuous_id.add hS, hχ, hχD, ?_, hbp, hbs, ?_⟩
  · simpa only [A, add_sub_cancel_right] using hap
  · filter_upwards [he, haes] with z hz ha
    change b z = m z * (a z + 1)
    rw [hz, ha, mul_add, mul_one]

/-- A compactly supported strictly elliptic measurable coefficient
admits a continuous weak solution normalized at infinity. -/
theorem exists_normalized_weakBeltrami_map
    (m : Lp ℂ ∞ CMeasure) (K : ℝ≥0) (hK : K < 1) (hm : ‖m‖ ≤ K)
    {c : ℂ} {r : ℝ} (hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ (∞ : ℝ≥0∞) ∧
      ∃ χ A B : ℂ → ℂ, Continuous χ ∧
        Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
        HasWeakFDerivOn CMeasure (⊤ : Opens ℂ) χ (fun z => wirtingerPartsCLM (A z) (B z)) ∧
        MemLp (fun z => A z - 1) p CMeasure ∧ MemLp B p CMeasure ∧
        ∀ᵐ z ∂CMeasure, B z = m z * A z := by
  obtain ⟨p, hp, hpTop, hnorm⟩ := exists_beurlingLp_norm_lt_for_ellipticity K hK
  let _ : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  obtain ⟨χ, A, B, hχ, hInf, hD, hA, hB, _, he⟩ :=
    exists_normalized_weakBeltrami_map_at_exponent hp hpTop m
      ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_lt hnorm) hms
  exact ⟨p, hp, hpTop, χ, A, B, hχ, hInf, hD, hA, hB, he⟩

/-- A continuous normalized planar map is proper. -/
theorem isProperMap_of_tendsto_sub_id {χ : ℂ → ℂ} (hc : Continuous χ)
    (h : Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0)) :
    IsProperMap χ := by
  refine isProperMap_iff_tendsto_cocompact.2 ⟨hc, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop.2 fun a => ?_
  have hNorm : Tendsto (fun z => ‖χ z - z‖) (Bornology.cobounded ℂ) (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using h.norm
  have hnear : ∀ᶠ z in Bornology.cobounded ℂ, ‖χ z - z‖ < 1 :=
    hNorm (Iio_mem_nhds (by norm_num) : Iio (1 : ℝ) ∈ 𝓝 0)
  filter_upwards [hnear, eventually_cobounded_le_norm (a + 1)] with z hz hlarge
  have htri := norm_sub_le (χ z) (χ z - z)
  rw [sub_sub_cancel] at htri
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_normalized_weakBeltrami_map
#print axioms PLaplaceGenus.isProperMap_of_tendsto_sub_id
