import ExponentialSolutionsGradient

/-!
# Lemma "Existence and differentiated leading term" (chart-family form, regularity premise
explicit)

Packages parts 1–3 (`ExponentialSolutionsFixed`, `ExponentialSolutionsEquation`,
`ExponentialSolutionsGradient`). For `|k|` large, with `r k` the fixed point of
`K_k = S ∘ E_k⁻¹ ∘ T ∘ E_k ∘ (Qc ·)` and `σ_k = expRem … k (r k)` its global representative,
`u_k = expSol … k (r k) = e^{kΦ} (a + σ_k)`:

* `‖σ_k‖ ≤ ‖r k‖ → 0` uniformly over `X` (all charts);
* if `σ_k` is `C¹` over `interior X`, then `∂ ∂̄ u_k = Qc u_k` there;
* if `σ_k` is `C²` over `interior X` for large `|k|`, then `|k|⁻¹ ‖dσ_k‖ → 0` uniformly on
  compact sets of chart coordinates over `interior X`.

All limits are along `cobounded ℂ`, i.e. uniform in the direction of `k`. The regularity of
`σ_k` is the one premise not discharged here (see `ExponentialSolutionsEquation`).
-/

open Set Filter Function Complex Metric Bornology
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

namespace ParametrixData

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} {F : HolChartFamily Y ι}
  [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {X : Set Y} {D D' : F.ParametrixData X}

/-- **Lemma "Existence and differentiated leading term"**, chart-family form, with the
regularity of the remainder as an explicit premise of the last two assertions. -/
theorem exponentialSolutions (hX : IsCompact X) (hF : F.covers X) {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) {Qc a : ι → ℂ → ℂ} (hQf : Qc ∈ F.formSpace 1 1)
    (hQ : ∀ i, ContDiffOn ℝ ∞ (Qc i) (F.chart i).target) (haf : a ∈ F.formSpace 0 0)
    (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target) :
    ∃ r : ℂ → F.SliceSpace X,
      (∀ᶠ k in cobounded ℂ,
        r k = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r k)) ∧
      Tendsto (fun k => ‖r k‖) (cobounded ℂ) (𝓝 0) ∧
      (∀ᶠ k in cobounded ℂ, ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ X →
        ‖expRem hX Φ RS RT Qc a k (r k) j z‖ ≤ ‖r k‖) ∧
      (∀ᶠ k in cobounded ℂ,
        (∀ i, ContDiffOn ℝ 1 (expRem hX Φ RS RT Qc a k (r k) i) (F.interiorSlice X i)) →
        ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ interior X →
          dz (dzbar (expSol hX Φ RS RT Qc a k (r k) j)) z =
            Qc j z * expSol hX Φ RS RT Qc a k (r k) j z) ∧
      ((∀ᶠ k in cobounded ℂ, ∀ i,
          ContDiffOn ℝ 2 (expRem hX Φ RS RT Qc a k (r k) i) (F.interiorSlice X i)) →
        ∀ j (K : Set ℂ), IsCompact K → K ⊆ F.interiorSlice X j → ∀ ε > 0,
          ∀ᶠ k in cobounded ℂ, ∀ z ∈ K,
            ‖fderiv ℝ (expRem hX Φ RS RT Qc a k (r k) j) z‖ ≤ ε * ‖k‖) := by
  obtain ⟨r, hr, hr0⟩ :=
    exists_expKernel_fixedPoint hX hΦ RS RT (sliceRestr' F hX Qc) (sliceRestr' F hX a)
  have hr' := hr.mono fun _ h => h.1
  have hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target := fun i => (hQ i).continuousOn
  have hac : ∀ i, ContinuousOn (a i) (F.chart i).target := fun i => (ha i).continuousOn
  refine ⟨r, hr', hr0, ?_, ?_, ?_⟩
  · filter_upwards [hr'] with k hk j z hz hzX
    exact norm_expRem_le hF hΦ hQc hac hk hz hzX
  · filter_upwards [hr'] with k hk hreg j z hz hzX
    exact dz_dzbar_expSol hΦ hQf hQ haf ha hk hreg hz hzX
  · intro hreg j K hK hKU
    exact eventually_norm_fderiv_expRem_le hX hF hΦ RS RT hQf hQ haf ha hr' hr0 hreg j hK hKU

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exponentialSolutions
