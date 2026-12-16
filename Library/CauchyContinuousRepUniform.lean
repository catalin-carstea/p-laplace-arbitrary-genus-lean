module

public import CauchyQuantitative
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import Mathlib.Topology.MetricSpace.Pseudo.Basic

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

private theorem cauchyTransform_sub_of_memLp
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : q < 2)
    {f g : ℂ → ℂ} (hf : MemLp f p CMeasure) (hg : MemLp g p CMeasure)
    {c : ℂ} {r : ℝ} (hsf : support f ⊆ closedBall c r) (hsg : support g ⊆ closedBall c r) :
    cauchyTransform (f - g) = cauchyTransform f - cauchyTransform g := by
  ext z : 1
  simp only [cauchyTransform_apply, Pi.sub_apply, smul_sub]
  rw [integral_sub (integrable_sub_inv_smul_of_memLp hq hf hsf z)
    (integrable_sub_inv_smul_of_memLp hq hg hsg z), smul_sub]

/-- Strong convergence of compactly supported sources in a common
supercritical Lebesgue exponent implies locally uniform convergence of
their continuous Cauchy representatives. -/
theorem tendstoUniformlyOn_Cauchy_representatives_of_tendsto_Lp
    {p : ℝ≥0∞} (hp : 2 < p) [Fact (1 ≤ p)]
    {B : ℕ → ℂ → ℂ} {B₀ : ℂ → ℂ} (hB : ∀ n, MemLp (B n) p CMeasure)
    (hB₀ : MemLp B₀ p CMeasure)
    {c : ℂ} {r : ℝ} (hs : ∀ n, support (B n) ⊆ closedBall c r)
    (hs₀ : support B₀ ⊆ closedBall c r)
    {S : ℕ → ℂ → ℂ} {S₀ : ℂ → ℂ} (hS : ∀ n, Continuous (S n)) (hS₀ : Continuous S₀)
    (he : ∀ n, cauchyTransform (B n) =ᵐ[CMeasure] S n)
    (he₀ : cauchyTransform B₀ =ᵐ[CMeasure] S₀)
    (ht : Tendsto (fun n => (hB n).toLp (B n)) atTop (𝓝 (hB₀.toLp B₀)))
    (R : ℝ) :
    TendstoUniformlyOn S S₀ atTop (closedBall c R) := by
  obtain ⟨q, hq, hq2⟩ := exists_holderConjugate_lt_two hp
  let _ : p.HolderConjugate q := hq
  obtain ⟨C, _, hC⟩ := exists_Cauchy_rep_norm_bound hp c r R
  let M := fun n => (hB n).toLp (B n)
  let M₀ := hB₀.toLp B₀
  have ht' : Tendsto (fun n => C * ‖M n - M₀‖) atTop (𝓝 0) := by
    have h := (((tendsto_iff_norm_sub_tendsto_zero.1 ht)).const_mul C)
    simpa only [mul_zero] using h
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hε' : ∀ᶠ n in atTop, C * ‖M n - M₀‖ < ε :=
    ht' (Iio_mem_nhds hε : Iio ε ∈ 𝓝 0)
  filter_upwards [hε'] with n hn z hz
  have hpDiff := (hB n).sub hB₀
  have hsup : support (B n - B₀) ⊆ closedBall c r := by
    intro z h
    by_contra hz
    exact h (by rw [Pi.sub_apply, Function.notMem_support.1 (fun hh => hz (hs n hh)),
      Function.notMem_support.1 (fun hh => hz (hs₀ hh)), sub_self])
  have hae : cauchyTransform (B n - B₀) =ᵐ[CMeasure] S n - S₀ := by
    rw [cauchyTransform_sub_of_memLp hq2 (hB n) hB₀ (hs n) hs₀]
    exact (he n).sub he₀
  have hc := hC hpDiff hsup ((hS n).sub hS₀) hae z hz
  rw [MemLp.toLp_sub (hB n) hB₀] at hc
  rw [dist_comm, dist_eq_norm]
  exact hc.trans_lt hn

end PLaplaceGenus

#print axioms PLaplaceGenus.tendstoUniformlyOn_Cauchy_representatives_of_tendsto_Lp
