import WeakNaturalGradientContinuity
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Local.Morrey
import Mathlib.MeasureTheory.Measure.OpenPos

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped ENNReal NNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev M := E →L[ℝ] E
local notation "Vol" => (volume : Measure E)
local notation "CVol" => (volume : Measure ℂ)

private theorem morrey_plane_exponent_bounds {p : ℝ≥0∞} (hp : 2 < p) (hpt : p ≠ ∞) :
    let α := (((1 : ℝ≥0∞) - 2 / p).toNNReal)
    0 < α ∧ α < 1 := by
  intro α
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  have hdiv : (2 : ℝ≥0∞) / p < 1 :=
    (ENNReal.div_lt_iff (Or.inl hp0) (Or.inl hpt)).2 (by simpa only [one_mul] using hp)
  have hαt : (1 : ℝ≥0∞) - 2 / p < ∞ := tsub_le_self.trans_lt ENNReal.one_lt_top
  refine ⟨ENNReal.toNNReal_pos_iff.2 ⟨tsub_pos_of_lt hdiv, hαt⟩, ?_⟩
  have hd₀ : 0 < (2 : ℝ≥0∞) / p := ENNReal.div_pos (by norm_num) hpt
  have ht : (1 : ℝ≥0∞) - 2 / p < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hd₀.ne'
  exact (ENNReal.toNNReal_lt_toNNReal hαt.ne ENNReal.one_ne_top).2 ht

set_option maxHeartbeats 7000000 in
/-- The actual continuous natural gradient of a weak Beltrami field is
locally Hölder with some exponent strictly between zero and one. -/
theorem exists_holderOnWith_of_weakNaturalGradient_beltrami
    {Ω : Opens E} {N : E → E} {D : E → M}
    (h : HasWeakFDerivOn Vol Ω N D) (hN : MemLp N 2 ((Vol).restrict (Ω : Set E)))
    (hD : MemLp D 2 ((Vol).restrict (Ω : Set E))) (hNc : ContinuousOn N Ω)
    {k d : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1) (hd : 0 ≤ d)
    (hI : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖chartDerivativeBarZ (D x)‖ ≤
      k * ‖chartDerivativeZ (D x)‖ + d * ‖conjugateChartIso (N x)‖)
    {x : E} {r : ℝ} (hr : 0 < r) (hBall : closedBall x r ⊆ Ω) :
    ∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α N (closedBall x (r / 4)) := by
  let O := chartComplexOpens Ω
  let c := chartComplexIso x
  let F := conjugateChartIso ∘ N ∘ chartComplexIso.symm
  let W : Opens ℂ := ⟨ball c (r / 2), isOpen_ball⟩
  let S := closedBall c (r / 4)
  have hK : closedBall c r ⊆ O := by
    intro z hz
    apply hBall
    rw [mem_closedBall] at hz ⊢
    simpa only [← chartComplexIso.dist_map, LinearIsometryEquiv.apply_symm_apply] using hz
  have hSW : S ⊆ (W : Set ℂ) := closedBall_subset_ball (by linarith)
  have hWO : (W : Set ℂ) ⊆ O := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans hK)
  obtain ⟨hf, hb, hW, m, γ, hm, hγ, hEq⟩ := weakNaturalGradient_exists_complex_beltrami h hN hD hk hd hI
  have hk' : (⟨k, hk⟩ : ℝ≥0) < 1 := hk₁
  obtain ⟨p, hp, hpt, f, hfC, hfEq, hWp⟩ := exists_local_continuous_of_weakBeltrami_with_bounded_lower_term
    hr hK hf hb hW hk' hd hm.aestronglyMeasurable hγ.aestronglyMeasurable
    (hEq.mono fun _ hz => hz.1) (hEq.mono fun _ hz => hz.2.1) (hEq.mono fun _ hz => hz.2.2)
  have hFc : ContinuousOn F O :=
    conjugateChartIso.continuous.comp_continuousOn
      (hNc.comp chartComplexIso.symm.continuous.continuousOn (fun _ hz => hz))
  let FP := TauCeti.MeasureTheory.preciseRepresentative CVol F
  have hPrecC : ContinuousOn FP W := MemWkpLoc.continuousOn_preciseRepresentative hp hWp
  have hPrecAE : F =ᵐ[(CVol).restrict (W : Set ℂ)] FP := by
    apply TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative W.isOpen
    exact hWp.memLpLoc.locallyIntegrableOn (one_le_two.trans hp.le) W.isOpen.isLocallyClosed
  have hPrecEq : EqOn F FP W := Measure.eqOn_open_of_ae_eq hPrecAE W.isOpen (hFc.mono hWO) hPrecC
  obtain ⟨K, hPrecH⟩ := MemWkpLoc.exists_holderOnWith_preciseRepresentative_of_isCompact hp hWp
    (isCompact_closedBall c (r / 4)) hSW
  let α := ((1 : ℝ≥0∞) - 2 / p).toNNReal
  obtain ⟨ha, ha₁⟩ := morrey_plane_exponent_bounds hp hpt
  have hFH : HolderOnWith K α F S := by
    intro y hy z hz
    rw [hPrecEq (hSW hy), hPrecEq (hSW hz)]
    exact hPrecH y hy z hz
  refine ⟨α, K, ha, ha₁, HolderOnWith.of_dist_le ?_⟩
  intro y hy z hz
  have hIn (w : E) (hw : w ∈ closedBall x (r / 4)) : chartComplexIso w ∈ S := by
    simpa only [S, mem_closedBall, c, chartComplexIso.dist_map] using hw
  have hD := hFH.dist_le (hIn y hy) (hIn z hz)
  change dist (conjugateChartIso (N (chartComplexIso.symm (chartComplexIso y))))
    (conjugateChartIso (N (chartComplexIso.symm (chartComplexIso z)))) ≤ _ at hD
  simpa only [LinearIsometryEquiv.symm_apply_apply, conjugateChartIso.dist_map, chartComplexIso.dist_map] using hD

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_of_weakNaturalGradient_beltrami
