import HalfSpaceTraceExponent
import SurfaceChartLift
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Multiplication

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal ContDiff Gradient
namespace PLaplaceGenus
private abbrev H := normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem halfSpaceTrace_zero_on_of_values_crossExponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp : p ≠ ⊤) (hq : q ≠ ⊤) {O : Set NormalPlane} (hO : IsOpen O)
    (u : W1p (volume : Measure NormalPlane) H p) (v : W1p (volume : Measure NormalPlane) H q)
    (huv : ∀ᵐ w ∂(volume.restrict (H : Set NormalPlane)),
      w ∈ O → W1p.value u w = W1p.value v w)
    (hu : ∀ᵐ y ∂(volume.restrict {y : ℝ | WithLp.toLp 2 (0, y) ∈ O}),
      W1p.halfSpaceTrace hp 0 u y = 0) :
    ∀ᵐ y ∂(volume.restrict {y : ℝ | WithLp.toLp 2 (0, y) ∈ O}),
      W1p.halfSpaceTrace hq 0 v y = 0 := by
  apply ae_eq_restrict_of_locally_closedBall
  intro y hy
  obtain ⟨ψ, hψO, hψc, hψ, _, hψy⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hO.mem_nhds hy)
  obtain ⟨B, hB, hψB, hgradB⟩ := (hψ.of_le (by simp) : ContDiff ℝ 1 ψ)
    |>.exists_abs_le_and_norm_gradient_le hψc
  let P : W1p (volume : Measure NormalPlane) H p →L[ℝ] W1p volume H p := W1p.contDiffSMulL ψ hψ hB (fun w _ => hψB w) (fun w _ => hgradB w)
  let up := P u
  let Q : W1p (volume : Measure NormalPlane) H q →L[ℝ] W1p volume H q := W1p.contDiffSMulL ψ hψ hB (fun w _ => hψB w) (fun w _ => hgradB w)
  let vq := Q v
  have hval : W1p.value up =ᵐ[volume.restrict (H : Set NormalPlane)] W1p.value vq := by
    filter_upwards [W1p.value_contDiffSMul_ae hψ hB (fun w _ => hψB w) (fun w _ => hgradB w) u,
      W1p.value_contDiffSMul_ae hψ hB (fun w _ => hψB w) (fun w _ => hgradB w) v, huv] with w hpw hqw heq
    change W1p.value (P u) w = W1p.value (Q v) w
    change W1p.value (W1p.contDiffSMul ψ hψ hB _ _ u) w = _ at hpw
    change W1p.value (W1p.contDiffSMul ψ hψ hB _ _ v) w = _ at hqw
    rw [W1p.contDiffSMulL_apply, W1p.contDiffSMulL_apply, hpw, hqw]
    by_cases hz : ψ w = 0
    · simp [hz]
    · rw [heq (hψO (subset_tsupport _ hz))]
  have hpzero : W1p.halfSpaceTrace hp 0 up = 0 := by
    apply Lp.ext
    have hm : MeasurableSet {y : ℝ | WithLp.toLp 2 (0, y) ∈ O} :=
      (hO.preimage (by fun_prop : Continuous fun y : ℝ => WithLp.toLp 2 ((0 : ℝ), y))).measurableSet
    have hzero := (ae_restrict_iff' hm).1 hu
    filter_upwards [W1p.halfSpaceTrace_contDiffSMul_ae hp 0 hψ hψB hgradB u, hzero,
      Lp.coeFn_zero ℝ p (volume : Measure ℝ)] with t ht hz hzero'
    change W1p.halfSpaceTrace hp 0 (W1p.contDiffSMul ψ hψ hB _ _ u) t = _ at ht
    change W1p.halfSpaceTrace hp 0 (P u) t = _
    rw [W1p.contDiffSMulL_apply, ht, hzero']
    by_cases hψt : ψ (WithLp.toLp 2 (0, t)) = 0
    · simp [hψt]
    · simp [hz (hψO (subset_tsupport _ hψt))]
  have hqzero := TauCeti.halfSpaceTrace_zero_of_ae_value hp hq 0 up vq hval hpzero
  have htrace := W1p.halfSpaceTrace_contDiffSMul_ae hq 0 hψ hψB hgradB v
  have hline : Continuous (fun t : ℝ => ψ (WithLp.toLp 2 (0, t))) := hψ.continuous.comp (by fun_prop)
  have hnbhd : {t : ℝ | ψ (WithLp.toLp 2 (0, t)) ≠ 0} ∈ 𝓝 y :=
    (isOpen_ne_fun hline continuous_const).mem_nhds (by change ψ (WithLp.toLp 2 (0, y)) ≠ 0; rw [hψy]; exact one_ne_zero)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnbhd
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [ae_restrict_of_ae (s := closedBall y (r / 2)) htrace,
    ae_restrict_of_ae (s := closedBall y (r / 2)) (Lp.coeFn_zero ℝ q (volume : Measure ℝ)),
    ae_restrict_mem (μ := (volume : Measure ℝ)) isClosed_closedBall.measurableSet] with t ht hz htr
  have hnonzero := hball ((closedBall_subset_ball (half_lt_self hr)) htr)
  have hmul : ψ (WithLp.toLp 2 (0, t)) * W1p.halfSpaceTrace hq 0 v t = 0 := by
    rw [← ht, ← W1p.contDiffSMulL_apply]
    change W1p.halfSpaceTrace hq 0 vq t = 0
    rw [hqzero, hz]
    rfl
  exact (mul_eq_zero.mp hmul).resolve_left hnonzero

#print axioms halfSpaceTrace_zero_on_of_values_crossExponent
end PLaplaceGenus
