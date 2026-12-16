module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.MeasureTheory.Function.Holder
public import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Distributions Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

/-- A weak divergence-free law tested on smooth compactly supported
functions automatically holds for every zero-trace Sobolev test in
the conjugate gradient exponent. -/
theorem integral_inner_weakFlux_gradient_eq_zero_of_mem_w1p0
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    {J : E → E} (hJ : MemLp J q (μ.restrict (Ω : Set E)))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0)
    {w : W1p μ Ω p} (hw : w ∈ w1p0Submodule μ Ω p) :
    ∫ x in (Ω : Set E), ⟪J x, W1p.gradient w x⟫_ℝ ∂μ = 0 := by
  let M := μ.restrict (Ω : Set E)
  let L := (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing M q p (hJ.toLp J))).comp
    (W1p.gradientL : W1p μ Ω p →L[ℝ] Lp E p M)
  have hRead (v : W1p μ Ω p) : L v = ∫ x, ⟪J x, W1p.gradient v x⟫_ℝ ∂M := by
    dsimp only [L, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hJ.coeFn_toLp] with x hx
    rw [hx, W1p.gradientL_apply, innerSL_apply_apply]
  let Z := {u : W1p μ Ω p | L u = 0}
  have hZ : IsClosed Z := isClosed_eq L.continuous continuous_const
  have htest (φ : 𝓓(Ω, ℝ)) : W1p.ofTestFunctionₗ μ Ω p φ ∈ Z := by
    change L _ = 0
    rw [hRead, W1p.gradient_ofTestFunctionₗ]
    refine (integral_congr_ae ?_).trans (hweak φ)
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) p φ] with x hx
    rw [hx]
  have hz : L w = 0 := w1p0Submodule_subset_of_isClosed hZ htest hw
  exact (hRead w).symm.trans hz

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_inner_weakFlux_gradient_eq_zero_of_mem_w1p0
