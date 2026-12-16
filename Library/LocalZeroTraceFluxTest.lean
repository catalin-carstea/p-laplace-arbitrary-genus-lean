import ZeroTraceFluxDifference
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace Distributions Gradient ContDiff

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {V Ω : Opens E} {J : E → E}

/-- A weak flux law on a boundary patch can be tested by the cutoff of a
zero-trace Sobolev function on the ambient flat domain. -/
theorem integral_inner_weakFlux_gradient_cutoff_zeroTrace_eq_zero
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (hV : V ≤ Ω) (hJ : MemLp J q (μ.restrict (Ω : Set E)))
    (hweak : ∀ φ : 𝓓(V, ℝ), ∫ x in (V : Set E), ⟪J x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ = 0)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψV : tsupport ψ ∩ (Ω : Set E) ⊆ V)
    {B : ℝ} (hB : 0 ≤ B)
    (hψB : ∀ x ∈ Ω, |ψ x| ≤ B) (hgB : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ B)
    {w : W1p μ Ω p} (hw : w ∈ w1p0Submodule μ Ω p) :
    ∫ x in (Ω : Set E), ⟪J x, W1p.gradient (W1p.contDiffSMul ψ hψ hB hψB hgB w) x⟫_ℝ ∂μ = 0 := by
  let M := μ.restrict (Ω : Set E)
  let C := W1p.contDiffSMulL ψ hψ hB hψB hgB (mu := μ) (p := p)
  let L := (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).lpPairing M q p (hJ.toLp J))).comp
    (W1p.gradientL : W1p μ Ω p →L[ℝ] Lp E p M)
  have hRead (v : W1p μ Ω p) : L v = ∫ x, ⟪J x, W1p.gradient v x⟫_ℝ ∂M := by
    dsimp only [L, ContinuousLinearMap.comp_apply, W1p.gradientL_apply]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hJ.coeFn_toLp] with x hx
    rw [hx, W1p.gradientL_apply, innerSL_apply_apply]
  let Z := {u : W1p μ Ω p | L (C u) = 0}
  have hZ : IsClosed Z := isClosed_eq (L.continuous.comp C.continuous) continuous_const
  have htest (φ : 𝓓(Ω, ℝ)) : W1p.ofTestFunctionₗ μ Ω p φ ∈ Z := by
    obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hψ.contDiffOn φ
    have hΦV : tsupport (Φ : E → ℝ) ⊆ V := by
      intro x hx
      apply hψV
      refine ⟨?_, Φ.tsupport_subset hx⟩
      apply closure_mono _ hx
      rw [hΦ]
      intro y hy
      exact Function.mem_support.mpr (fun hz => hy (by simp [hz]))
    let Ψ : 𝓓(V, ℝ) := ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, hΦV⟩
    change L (C _) = 0
    simp only [C, W1p.contDiffSMulL_apply]
    rw [W1p.contDiffSMul_ofTestFunctionₗ hψ hB hψB hgB φ Φ hΦ, hRead,
      W1p.gradient_ofTestFunctionₗ]
    have hInt : (∫ x, ⟪J x, ∇ (Φ : E → ℝ) x⟫_ℝ ∂M) =
        ∫ x in (V : Set E), ⟪J x, ∇ (Ψ : E → ℝ) x⟫_ℝ ∂μ := by
      rw [← integral_indicator Ω.isOpen.measurableSet, ← integral_indicator V.isOpen.measurableSet]
      apply congrArg (fun f : E → ℝ => ∫ x, f x ∂μ)
      funext x
      by_cases hx : x ∈ V
      · rw [indicator_of_mem (hV hx), indicator_of_mem hx]
        rfl
      · have hd : ∇ (Φ : E → ℝ) x = 0 := by
          rw [gradient, fderiv_of_notMem_tsupport ℝ (fun hs => hx (hΦV hs)), map_zero]
        rw [indicator_of_notMem hx]
        by_cases hΩ : x ∈ Ω
        · rw [indicator_of_mem hΩ, hd, inner_zero_right]
        · rw [indicator_of_notMem hΩ]
    refine (integral_congr_ae ?_).trans (hInt.trans (hweak Ψ))
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) p Φ] with x hx
    rw [hx]
  have hz : L (C w) = 0 := w1p0Submodule_subset_of_isClosed hZ htest hw
  simpa only [hRead, C, W1p.contDiffSMulL_apply] using hz

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_inner_weakFlux_gradient_cutoff_zeroTrace_eq_zero
