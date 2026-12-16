import CauchyOperatorDensity
import CauchyOperatorDensityDel
import CauchyOperatorInverse
import CauchyOperatorInverseDel

/-!
# Lemma 3: global right inverses of `∂̄` and `∂`, unconditionally

The density hypotheses `DbarDenseOn` and `DelDenseOn` of the Neumann-series construction are
discharged by the global density theorems `exists_dbar_approx` and `exists_del_approx`, on a
connected Riemann surface `Y` and a compact `X ⊆ Y` with nonempty complement.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y] [Fintype ι]
  (F : HolChartFamily Y ι) {X : Set Y}

/-- A positive extended real dominates `ENNReal.ofReal` of a positive real. -/
private lemma exists_ofReal_lt {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
  by_cases htop : ε = ⊤
  · exact ⟨1, one_pos, by simp [htop]⟩
  · refine ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, ?_⟩
    rw [ENNReal.ofReal_toReal htop]

theorem dbarDenseOn (hX : IsCompact X) (hXc : (Xᶜ).Nonempty) (hF : F.covers X) :
    F.DbarDenseOn X := by
  intro g hg hgc ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_ofReal_lt hε
  obtain ⟨v, hv, hlt⟩ := F.exists_dbar_approx hX hXc hF hg hgc hδ
  exact ⟨⟨F.ofFun v, F.ofFun_mem_smooth hv.1⟩, lt_of_lt_of_le hlt hδε⟩

theorem delDenseOn (hX : IsCompact X) (hXc : (Xᶜ).Nonempty) (hF : F.covers X) :
    F.DelDenseOn X := by
  intro g hg hgc ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_ofReal_lt hε
  obtain ⟨b, hb, hlt⟩ := F.exists_del_approx hX hXc hF hg hgc hδ
  exact ⟨⟨b, F.compactForms_le hb⟩, lt_of_lt_of_le hlt hδε⟩

/-- **Lemma 3, right inverse of `∂̄`.** -/
theorem exists_dbar_rightInverse_of_covers (hX : IsCompact X) (hXc : (Xᶜ).Nonempty)
    (hF : F.covers X) :
    ∃ S : (ι → ℂ → ℂ) → (ι → ℂ → ℂ), (∀ f, S f ∈ F.formSpace 0 0) ∧
      ∀ f ∈ F.formSpace 0 1, (∀ i, ContinuousOn (f i) (F.coreSlice X i)) →
        (∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) →
          ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ interior X →
            dzbar (S f j) z = f j z := by
  obtain ⟨D⟩ := F.exists_parametrixData hX hF
  exact exists_dbar_rightInverse hX D (F.dbarDenseOn hX hXc hF)

/-- **Lemma 3, right inverse of `∂`.** -/
theorem exists_del_rightInverse_of_covers (hX : IsCompact X) (hXc : (Xᶜ).Nonempty)
    (hF : F.covers X) :
    ∃ T : (ι → ℂ → ℂ) → (ι → ℂ → ℂ), (∀ f, T f ∈ F.formSpace 0 1) ∧
      ∀ f ∈ F.formSpace 1 1, (∀ i, ContinuousOn (f i) (F.coreSlice X i)) →
        (∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) →
          ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ interior X →
            dz (T f j) z = f j z := by
  obtain ⟨D⟩ := F.exists_parametrixData hX hF
  exact exists_del_rightInverse hX D (F.delDenseOn hX hXc hF)

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.exists_dbar_rightInverse_of_covers
#print axioms PLaplaceGenus.HolChartFamily.exists_del_rightInverse_of_covers
