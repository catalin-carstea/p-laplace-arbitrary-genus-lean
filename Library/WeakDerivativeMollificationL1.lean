/-
The local mollification argument is adapted from
TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule.
Copyright (c) 2026 The Tau Ceti contributors.
Released under the Apache 2.0 license as described in the Tau Ceti LICENSE.
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Convolution ENNReal NNReal Topology

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}

/-- Approximation of a weakly differentiable map by mollification,
with L¹ convergence of both the values and weak differentials on
compactly contained open sets. -/
theorem exists_smooth_approx_l1_of_isCompact_closure (hu : HasWeakFDerivOn μ Ω u Du)
    (V : Opens E) (hVc : IsCompact (closure (V : Set E)))
    (hVΩ : closure (V : Set E) ⊆ Ω) :
    ∃ (un : ℕ → E → F) (Dn : ℕ → E → E →L[ℝ] F), (∀ n, Continuous (un n)) ∧
      (∀ n, Continuous (Dn n)) ∧ (∀ n, ∀ x ∈ (V : Set E), HasFDerivAt (un n) (Dn n x) x) ∧
      Tendsto (fun n => ∫⁻ x in V, ‖un n x - u x‖ₑ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ x in V, ‖Dn n x - Du x‖ₑ ∂μ) atTop (𝓝 0) := by
  have : CompleteSpace F := hu.completeSpace
  set S := closure (V : Set E)
  -- A compact neighbourhood of `S` inside `Ω`, and an open set `Ω'` between them.
  obtain ⟨δ, hδ, hδΩ⟩ := hVc.exists_cthickening_subset_open Ω.isOpen hVΩ
  have hK : IsCompact (cthickening δ S) := hVc.cthickening
  let Ω' : Opens E := ⟨thickening δ S, isOpen_thickening⟩
  have hΩ'K : (Ω' : Set E) ⊆ cthickening δ S := thickening_subset_cthickening δ S
  have hSΩ' : S ⊆ Ω' := self_subset_thickening hδ S
  have huK : IntegrableOn u (cthickening δ S) μ :=
    hu.locallyIntegrableOn.integrableOn_compact_subset hδΩ hK
  have hDuK : IntegrableOn Du (cthickening δ S) μ :=
    hu.locallyIntegrableOn_deriv.integrableOn_compact_subset hδΩ hK
  -- Mollifiers of outer radius `δ / 2 / (n + 1) < δ`.
  let φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (half_pos hδ)
  have hφ : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking (half_pos hδ)
  have hball (n : ℕ) (x : E) (hx : x ∈ S) : closedBall x (φ n).rOut ⊆ Ω' := fun y hy => by
    have hr : (φ n).rOut < δ := by
      simp only [φ, ContDiffBump.rOut_shrinking]
      exact (div_le_self (half_pos hδ).le (by linarith [n.cast_nonneg' (α := ℝ)])).trans_lt
        (half_lt_self hδ)
    exact mem_thickening_iff.2 ⟨x, hx, (mem_closedBall.1 hy).trans_lt hr⟩
  set uext := (Ω' : Set E).indicator u
  set Dext := (Ω' : Set E).indicator Du
  have huext : Integrable uext μ :=
    (huK.mono_set hΩ'K).integrable_indicator Ω'.isOpen.measurableSet
  have hDext : Integrable Dext μ :=
    (hDuK.mono_set hΩ'K).integrable_indicator Ω'.isOpen.measurableSet
  refine ⟨fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] uext,
    fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Dext,
    fun n => (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
      huext.locallyIntegrable,
    fun n => (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
      hDext.locallyIntegrable, fun n x hx => ?_, ?_, ?_⟩
  · -- The classical derivative of a mollification is the mollified weak derivative.
    have h := (hu.mono (hΩ'K.trans hδΩ)).hasFDerivAt_indicator_convolution_normed (p := 1)
      (q := 1) (memLp_one_iff_integrable.2 (huK.mono_set hΩ'K))
      (memLp_one_iff_integrable.2 (hDuK.mono_set hΩ'K)) le_rfl le_rfl (φ n) x
      (hball n x (subset_closure hx))
    simpa only [convolution_flip] using h
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_setLIntegral_enorm_normed_convolution_sub hφ
        huext.locallyIntegrable hVc) (fun _ => zero_le) fun n => ?_
    calc ∫⁻ x in V, ‖((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] uext) x - u x‖ₑ ∂μ
        = ∫⁻ x in V, ‖((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] uext) x - uext x‖ₑ ∂μ :=
          setLIntegral_congr_fun V.isOpen.measurableSet fun x hx => by
            simp only [uext, indicator_of_mem (hSΩ' (subset_closure hx))]
      _ ≤ _ := lintegral_mono_set subset_closure
  · -- `L¹(V)` convergence of the derivatives.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_setLIntegral_enorm_normed_convolution_sub hφ
        hDext.locallyIntegrable hVc) (fun _ => zero_le) fun n => ?_
    calc ∫⁻ x in V, ‖((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Dext) x - Du x‖ₑ ∂μ
        = ∫⁻ x in V, ‖((φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] Dext) x - Dext x‖ₑ ∂μ :=
          setLIntegral_congr_fun V.isOpen.measurableSet fun x hx => by
            simp only [Dext, indicator_of_mem (hSΩ' (subset_closure hx))]
      _ ≤ _ := lintegral_mono_set subset_closure

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_smooth_approx_l1_of_isCompact_closure
