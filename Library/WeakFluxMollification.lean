module

public import WeakChartDivergenceCurl
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped Convolution ContDiff Distributions InnerProductSpace

noncomputable section

namespace PLaplaceGenus

set_option maxHeartbeats 6000000 in
/-- Convolution of a weakly divergence-free current has zero
classical divergence at every point whose translated kernel support
is contained in the tested domain. -/
theorem mollified_weakFlux_divergence_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [μ.IsNegInvariant]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) {Ω : Opens E} {J : E → E}
    (hJ : LocallyIntegrable J μ)
    (hweak : ∀ ψ : 𝓓(Ω, ℝ), ∫ y in (Ω : Set E), fderiv ℝ (ψ : E → ℝ) y (J y) ∂μ = 0)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) {r : ℝ} (hρs : tsupport ρ ⊆ closedBall (0 : E) r)
    {x : E} (hx : closedBall x r ⊆ Ω) :
    (∑ i, ⟪e i, fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] J) x (e i)⟫_ℝ) = 0 := by
  classical
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hρc : HasCompactSupport ρ :=
    (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure hρs
  have hρ₁ : ContDiff ℝ 1 ρ := hρ.of_le (by simp)
  have hFc : Continuous (fderiv ℝ ρ) := hρ₁.continuous_fderiv one_ne_zero
  have hDer := hρc.hasFDerivAt_convolution_left L hρ₁ hJ x
  let F := fun y => L.precompL E (fderiv ℝ ρ (x - y)) (J y)
  have hFi : Integrable F μ := by
    have hEx := (hρc.fderiv ℝ).convolutionExists_left (L.precompL E) hFc hJ (μ := μ)
    exact ConvolutionExistsAt.integrable_swap (hEx x)
  have hRead : fderiv ℝ (ρ ⋆[L, μ] J) x = ∫ y, F y ∂μ := by
    rw [hDer.fderiv, ← convolution_flip, convolution_def]
    rfl
  let ψ : E → ℝ := fun y => ρ (x - y)
  have hψ : ContDiff ℝ ∞ ψ := hρ.comp (contDiff_const.sub contDiff_id)
  have hψS : tsupport ψ ⊆ closedBall x r := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hmem : x - y ∈ tsupport ρ := subset_closure hy
    have hrad := mem_closedBall.1 (hρs hmem)
    rw [dist_zero_right] at hrad
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hrad
  have hψc : HasCompactSupport ψ :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure hψS
  let φ : 𝓓(Ω, ℝ) := ⟨ψ, hψ, hψc, hψS.trans hx⟩
  have hFder (y : E) : fderiv ℝ (φ : E → ℝ) y = -fderiv ℝ ρ (x - y) := by
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
    have h := ((hρ₁.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y hsub
    change HasFDerivAt ψ ((fderiv ℝ ρ (x - y)).comp (-ContinuousLinearMap.id ℝ E)) y at h
    change fderiv ℝ ψ y = _
    rw [h.fderiv, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id]
  have hTest := hweak φ
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hy (φ.tsupport_subset h)), zero_apply])] at hTest
  have hT : (∫ y, fderiv ℝ ρ (x - y) (J y) ∂μ) = 0 := by
    simp_rw [hFder, neg_apply, integral_neg] at hTest
    exact neg_eq_zero.mp hTest
  rw [show fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] J) x = ∫ y, F y ∂μ from hRead]
  let Ti := fun i : ι => (innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ E (e i))
  have hEval (i : ι) (y : E) : Ti i (F y) = fderiv ℝ ρ (x - y) (e i) * ⟪e i, J y⟫_ℝ := by
    dsimp only [Ti, F, L]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, innerSL_apply_apply,
      real_inner_smul_right]
  calc
    _ = ∑ i, Ti i (∫ y, F y ∂μ) := by rfl
    _ = ∑ i, ∫ y, Ti i (F y) ∂μ := Finset.sum_congr rfl fun i _ => ((Ti i).integral_comp_comm hFi).symm
    _ = ∫ y, ∑ i, Ti i (F y) ∂μ :=
      (integral_finsetSum _ fun i _ => (Ti i).integrable_comp hFi).symm
    _ = _ := by
      refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans hT
      simp_rw [hEval, ← e.repr_apply_apply, mul_comm]
      change (∑ i, e.repr (J y) i * fderiv ℝ ρ (x - y) (e i)) = _
      simp_rw [← smul_eq_mul, ← map_smul]
      rw [← map_sum, e.sum_repr]

end PLaplaceGenus

#print axioms PLaplaceGenus.mollified_weakFlux_divergence_eq_zero
