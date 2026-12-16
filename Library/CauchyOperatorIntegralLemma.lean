import CauchyOperatorIntegralSmoothWeights
import CauchyOperatorIntegralInverseBound
import CauchyOperatorRightInverse

/-!
# Lemma 3 ("Global inverses"), parts 2 and 3, unconditionally

On a connected Riemann surface `Y` and a compact `X ⊆ Y` with nonempty complement covered by a
finite holomorphic chart family:

* `HolChartFamily.exists_del_rightInverse_integral` : there is a right inverse `T` of `∂` over
  `interior X` (for `(1,1)`-forms continuous on the core slices and `C¹` over `interior X`), with an
  extension `T₁` to measurable data agreeing with `T` on data continuous on the core slices, such
  that `T₁ : L¹ → L^{3/2}` is bounded and compact (chartwise norms on the core slices) and the
  **left estimate** `‖T ∂ b‖_{3/2} ≤ C (‖b‖_{3/2} + ‖b‖_1)` holds for families `b` smooth on the
  chart targets and vanishing near chart points over the complement of `X`.
* `HolChartFamily.exists_dbar_rightInverse_integral` : the same for `∂̄` (without the left
  estimate): a right inverse `S` of `∂̄` with a bounded compact extension `S₁ : L¹ → L^{3/2}`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y] [Fintype ι]
  (F : HolChartFamily Y ι) {X : Set Y}

/-- **Lemma 3 for `∂`: right inverse, `L¹ → L^{3/2}` bound and compactness, left estimate.** -/
theorem exists_del_rightInverse_integral (hX : IsCompact X) (hXc : (Xᶜ).Nonempty)
    (hF : F.covers X) :
    ∃ T T₁ : (ι → ℂ → ℂ) → (ι → ℂ → ℂ),
      (∀ f, T f ∈ F.formSpace 0 1) ∧
      (∀ f ∈ F.formSpace 1 1, (∀ i, ContinuousOn (f i) (F.coreSlice X i)) →
        (∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) →
          ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ interior X →
            dz (T f j) z = f j z) ∧
      (∀ f, (∀ i, ContinuousOn (f i) (F.coreSlice X i)) → T f = T₁ f) ∧
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
        F.lpNormOn X (3 / 2) (T₁ f) ≤ C * F.lpNormOn X 1 f) ∧
      (∀ (M : ℝ) {δ : ℝ}, 0 < δ → ∃ N : Finset (ι → ℂ → ℂ), ∀ f : ι → ℂ → ℂ,
        (∀ i, Measurable (f i)) → F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
          ∃ g ∈ N, F.lpNormOn X (3 / 2) (T₁ f - g) ≤ ENNReal.ofReal δ) ∧
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b : ι → ℂ → ℂ, (∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target) →
        (∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) →
          F.lpNormOn X (3 / 2) (T fun i => dz (b i)) ≤
            C * (F.lpNormOn X (3 / 2) b + F.lpNormOn X 1 b)) := by
  obtain ⟨D⟩ := F.exists_parametrixData hX hF
  obtain ⟨R, hR⟩ := D.exists_finiteRankCorrectionDel_smoothWeights hX (F.delDenseOn hX hXc hF)
  exact ⟨R.S hX, R.S1 hX, R.S_mem hX,
    fun f hf hcont hsmooth j z hz hzX => R.dz_S_apply hX hf hcont hsmooth hz hzX,
    fun f hcont => R.S_eq_S1 hX hcont, R.exists_lpNormOn_S1_le hX,
    fun M _ hδ => R.exists_S1_net hX M hδ, R.exists_lpNormOn_S_dz_le hX hR⟩

/-- **Lemma 3 for `∂̄`: right inverse, `L¹ → L^{3/2}` bound and compactness.** -/
theorem exists_dbar_rightInverse_integral (hX : IsCompact X) (hXc : (Xᶜ).Nonempty)
    (hF : F.covers X) :
    ∃ S S₁ : (ι → ℂ → ℂ) → (ι → ℂ → ℂ),
      (∀ f, S f ∈ F.formSpace 0 0) ∧
      (∀ f ∈ F.formSpace 0 1, (∀ i, ContinuousOn (f i) (F.coreSlice X i)) →
        (∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) →
          ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ interior X →
            dzbar (S f j) z = f j z) ∧
      (∀ f, (∀ i, ContinuousOn (f i) (F.coreSlice X i)) → S f = S₁ f) ∧
      (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
        F.lpNormOn X (3 / 2) (S₁ f) ≤ C * F.lpNormOn X 1 f) ∧
      (∀ (M : ℝ) {δ : ℝ}, 0 < δ → ∃ N : Finset (ι → ℂ → ℂ), ∀ f : ι → ℂ → ℂ,
        (∀ i, Measurable (f i)) → F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
          ∃ g ∈ N, F.lpNormOn X (3 / 2) (S₁ f - g) ≤ ENNReal.ofReal δ) := by
  obtain ⟨D⟩ := F.exists_parametrixData hX hF
  obtain ⟨R⟩ := D.exists_finiteRankCorrection hX (F.dbarDenseOn hX hXc hF)
  exact ⟨R.S hX, R.S1 hX, R.S_mem hX,
    fun f hf hcont hsmooth j z hz hzX => R.dzbar_S_apply hX hf hcont hsmooth hz hzX,
    fun f hcont => R.S_eq_S1 hX hcont, R.exists_lpNormOn_S1_le hX,
    fun M _ hδ => R.exists_S1_net hX M hδ⟩

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.exists_del_rightInverse_integral
#print axioms PLaplaceGenus.HolChartFamily.exists_dbar_rightInverse_integral
