module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.Analysis.Convolution.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.ContDiff.Defs

public section

open Filter Set Function MeasureTheory TopologicalSpace Metric TauCeti ContinuousLinearMap
open scoped NNReal ENNReal Topology ContDiff Convolution Pointwise

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

set_option maxHeartbeats 4200000 in
/-- A compactly supported essentially bounded planar coefficient admits a
smooth, commonly supported, pointwise norm-bounded approximation sequence
converging almost everywhere to its (L^\infty) class. -/
theorem exists_contDiff_Beltrami_coeff_approx
    (m : Lp ℂ ∞ CMeasure) {K : ℝ≥0} (hm : ‖m‖ ≤ (K : ℝ))
    {c : ℂ} {r : ℝ≥0} (hs : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → m z = 0) :
    ∃ μ : ℕ → ℂ → ℂ, (∀ n, ContDiff ℝ ∞ (μ n)) ∧
      (∀ n z, ‖μ n z‖ ≤ (K : ℝ)) ∧
      (∀ n, support (μ n) ⊆ closedBall c ((r : ℝ) + 1)) ∧
      ∀ᵐ z ∂CMeasure, Tendsto (fun n => μ n z) atTop (𝓝 (m z)) := by
  let φ := ContDiffBump.shrinking (c := (0 : ℂ)) (by norm_num : (0 : ℝ) < 1)
  let f := (closedBall c r).indicator (fun z : ℂ => m z)
  have hfae : f =ᵐ[CMeasure] fun z => m z := by
    filter_upwards [hs] with z hz
    by_cases hz' : z ∈ closedBall c r
    · exact indicator_of_mem hz' _
    · exact (indicator_of_notMem hz' _).trans (hz hz').symm
  have hfp : MemLp f ∞ CMeasure := (Lp.memLp m).ae_eq hfae.symm
  have hfs : support f ⊆ closedBall c r := support_indicator_subset
  have hfTs : tsupport f ⊆ closedBall c r := closure_minimal hfs isClosed_closedBall
  have hfp2 : MemLp f 2 CMeasure := hfp.mono_exponent_of_measure_support_ne_top
    (fun _ hz => Function.notMem_support.mp (fun h => hz (hfs h)))
    (isCompact_closedBall c r).measure_lt_top.ne le_top
  have hfi : Integrable f CMeasure := by
    have : IsFiniteMeasure ((CMeasure).restrict (closedBall c r)) :=
      isFiniteMeasure_restrict.2 (isCompact_closedBall c r).measure_lt_top.ne
    exact (integrableOn_iff_integrable_of_support_subset hfs).1 ((hfp2.restrict _).integrable one_le_two)
  let μ := fun n => (φ n).normed CMeasure ⋆[lsmul ℝ ℝ, CMeasure] f
  have hμ (n : ℕ) : ContDiff ℝ ∞ (μ n) := (φ n).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (φ n).contDiff_normed hfi.locallyIntegrable
  have hμK (n : ℕ) (z : ℂ) : ‖μ n z‖ ≤ (K : ℝ) := by
    have he : μ n = (φ n).normed CMeasure ⋆[lsmul ℝ ℝ, CMeasure] (fun z => m z) :=
      convolution_congr _ (Filter.EventuallyEq.rfl) hfae
    rw [he]
    have h := norm_convolution_lsmul_le_integral_norm_mul_norm (φ n).integrable_normed m z
    simp only [Real.norm_eq_abs, abs_of_nonneg ((φ n).nonneg_normed (μ := CMeasure) _),
      (φ n).integral_normed, one_mul] at h
    exact h.trans hm
  have hμs (n : ℕ) : support (μ n) ⊆ closedBall c ((r : ℝ) + 1) := by
    have hsup := (φ n).tsupport_normed_convolution_subset (μ := CMeasure) (g := f)
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.1 (hsup (subset_closure hz))
    have hy' : ‖y - c‖ ≤ (r : ℝ) := by
      simpa only [mem_closedBall, dist_eq_norm] using hfTs hy
    have hx' : ‖x‖ ≤ (1 : ℝ) := by
      have h := (show ‖x‖ ≤ (φ n).rOut from by simpa only [mem_closedBall, dist_zero_right] using hx)
      refine h.trans ?_
      rw [show (φ n).rOut = 1 / ((n : ℝ) + 1) from ContDiffBump.rOut_shrinking _ n]
      exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [mem_closedBall, dist_eq_norm, add_sub_assoc]
    exact (norm_add_le _ _).trans (by linarith)
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let M := fun n => normedBumpLp (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top (φ n) CMeasure (hfp2.toLp f)
  have hMT : Tendsto M atTop (𝓝 (hfp2.toLp f)) :=
    tendsto_normedBumpLp ENNReal.ofNat_ne_top (ContDiffBump.tendsto_rOut_shrinking (by norm_num)) _
  have hMa : (∀ᵐ z ∂CMeasure, ∀ n, M n z = μ n z) :=
    ae_all_iff.2 fun n => normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (φ n) hfp2
  obtain ⟨j, _, hj⟩ := (tendstoInMeasure_of_tendsto_Lp hMT).exists_seq_tendsto_ae
  refine ⟨μ ∘ j, fun n => hμ (j n), fun n z => hμK (j n) z, fun n => hμs (j n), ?_⟩
  filter_upwards [hj, hMa, hfp2.coeFn_toLp, hfae] with z hjz hMz hfz hmz
  have hseq : (fun n => M (j n) z) = fun n => μ (j n) z := funext fun n => hMz (j n)
  rw [hseq, hfz, hmz] at hjz
  exact hjz

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiff_Beltrami_coeff_approx
