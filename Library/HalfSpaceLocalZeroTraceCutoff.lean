import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Multiplication
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
local notation "H" => normalHalfSpace (E := ℝ) 0

/-- A cutoff supported on a locally zero-trace window gives a globally
zero-trace half-space function; in the plateau its value and first weak
gradient coincide with the original data. -/
theorem exists_halfSpace_zeroTrace_cutoff_of_local
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : W1p Vol H p)
    {O : Set ℝ} (htrace : ∀ᵐ y ∂(volume : Measure ℝ).restrict O, W1p.halfSpaceTrace hp 0 u y = 0)
    {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hSupp : ∀ y, ψ (WithLp.toLp 2 (0, y)) ≠ 0 → y ∈ O)
    {V : Opens F} (hVH : V ≤ H) (hOne : EqOn ψ 1 V) :
    ∃ w : W1p Vol H p, W1p.halfSpaceTrace hp 0 w = 0 ∧
      (W1p.value w : F → ℝ) =ᵐ[(Vol).restrict (V : Set F)] W1p.value u ∧
      (W1p.gradient w : F → F) =ᵐ[(Vol).restrict (V : Set F)] W1p.gradient u := by
  obtain ⟨M, hM, hM₀, hM₁⟩ := (hψ.of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).exists_abs_le_and_norm_gradient_le hψc
  let w := W1p.contDiffSMul ψ hψ hM (fun x _ => hM₀ x) (fun x _ => hM₁ x) u
  have hrestr : (Vol).restrict (V : Set F) ≤ (Vol).restrict (H : Set F) := Measure.restrict_mono_set _ hVH
  refine ⟨w, ?_, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [W1p.halfSpaceTrace_contDiffSMul_ae hp 0 hψ hM₀ hM₁ u,
      ae_imp_of_ae_restrict htrace, Lp.coeFn_zero ℝ p (volume : Measure ℝ)] with y hy ht hz
    rw [hy, hz]
    by_cases h : ψ (WithLp.toLp 2 (0, y)) = 0
    · simp [h]
    · simp [ht (hSupp y h)]
  · filter_upwards [(W1p.value_contDiffSMul_ae hψ hM (fun x _ => hM₀ x) (fun x _ => hM₁ x) u).filter_mono (ae_mono hrestr),
      ae_restrict_mem (μ := Vol) V.isOpen.measurableSet] with x hx hxV
    rw [hx, hOne hxV]
    simp
  · filter_upwards [(W1p.gradient_contDiffSMul_ae hψ hM (fun x _ => hM₀ x) (fun x _ => hM₁ x) u).filter_mono (ae_mono hrestr),
      ae_restrict_mem (μ := Vol) V.isOpen.measurableSet] with x hx hxV
    have he : ψ =ᶠ[𝓝 x] (1 : F → ℝ) := by
      filter_upwards [V.isOpen.mem_nhds hxV] with y hy
      exact hOne hy
    have hg : ∇ ψ x = 0 := by rw [gradient, he.fderiv_eq]; simp
    rw [hx, hOne hxV, hg]
    simp

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_zeroTrace_cutoff_of_local
