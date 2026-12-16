import HalfSpaceTraceStrongSlices
import NaturalTraceGraphContinuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
private abbrev H := normalHalfSpace (E := ℝ) 0
local notation "Vol" => (volume : Measure F)
local notation "ν" => (volume : Measure ℝ)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3000000 in
/-- Taking the flat-face trace commutes locally with the graph term of the
boundary shear, provided the graph term and the normal field are Sobolev.
Strong inward slices and joint continuity identify the trace. -/
theorem halfSpaceTrace_naturalTraceGraph
    {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) {O : Opens ℝ}
    (n v : W1p Vol H 2) {N V : F → ℝ} {b : ℝ → ℝ}
    (hN : ContinuousOn N H) (hV : ContinuousOn V H)
    (hn : (W1p.value n : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] N)
    (hv : (W1p.value v : F → ℝ) =ᵐ[(Vol).restrict (H : Set F)] V)
    (hgraph : ∀ t ∈ Ioo (0 : ℝ) r, ∀ y ∈ O,
      V (WithLp.toLp 2 (t, y)) = naturalTraceGraph hs (b y) (N (WithLp.toLp 2 (t, y)))) :
    let h2 : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    ∀ᵐ y ∂(ν).restrict (O : Set ℝ),
      W1p.halfSpaceTrace h2 0 v y = naturalTraceGraph hs (b y) (W1p.halfSpaceTrace h2 0 n y) := by
  intro h2
  obtain ⟨Sn, hSn, hSnread⟩ := exists_halfSpaceTrace_strong_normal_slices h2 n hN hn
  obtain ⟨Sv, hSv, hSvread⟩ := exists_halfSpaceTrace_strong_normal_slices h2 v hV hv
  obtain ⟨t, ht, hnt⟩ := (tendstoInMeasure_of_tendsto_Lp hSn).exists_seq_tendsto_ae'
  obtain ⟨k, hk, hvk⟩ := ((tendstoInMeasure_of_tendsto_Lp hSv).comp ht).exists_seq_tendsto_ae
  have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with x hx hxr
    exact ⟨hx, hxr⟩
  have htk := ht.comp hk.tendsto_atTop
  have hsmalltk : ∀ᶠ j in atTop, t (k j) ∈ Ioo (0 : ℝ) r := htk.eventually hsmall
  have hread : ∀ᵐ y ∂ν, ∀ j : ℕ, 0 < t (k j) →
      Sn (t (k j)) y = N (WithLp.toLp 2 (t (k j), y)) ∧
      Sv (t (k j)) y = V (WithLp.toLp 2 (t (k j), y)) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : 0 < t (k j)
    · filter_upwards [hSnread _ hj, hSvread _ hj] with y hyn hyv _
      exact ⟨hyn, hyv⟩
    · exact Eventually.of_forall fun _ hj' => False.elim (hj hj')
  filter_upwards [hnt.filter_mono (ae_mono Measure.restrict_le_self),
    hvk.filter_mono (ae_mono Measure.restrict_le_self),
    hread.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (μ := ν) O.isOpen.measurableSet] with y hyN hyV hyRead hyO
  have hnlim := hyN.comp hk.tendsto_atTop
  have hG : Continuous (fun z : ℝ => naturalTraceGraph hs (b y) z) := (lipschitz_naturalTraceGraph hs (b y)).continuous
  have hlim := hG.continuousAt.tendsto.comp hnlim
  have heq : (fun j => naturalTraceGraph hs (b y) (Sn (t (k j)) y)) =ᶠ[atTop]
      (fun j => Sv (t (k j)) y) := by
    filter_upwards [hsmalltk] with j hj
    rw [(hyRead j hj.1).1, (hyRead j hj.1).2, hgraph _ hj y hyO]
  exact tendsto_nhds_unique hyV (hlim.congr' heq)

end PLaplaceGenus

#print axioms PLaplaceGenus.halfSpaceTrace_naturalTraceGraph
