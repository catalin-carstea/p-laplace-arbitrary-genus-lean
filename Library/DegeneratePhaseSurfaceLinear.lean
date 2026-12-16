import CauchyOperatorIntegralLemma
import CauchyOperatorCompactDel

/-!
# Lemma 12, surface part: linearity of the global operator `T₁`

The extension `T₁ = S1 = Q - B - (Q - B)(I + H)⁻¹ H` of the right inverse `T` of `∂` to integrable
data (`FiniteRankCorrectionDel.S1`) is linear:

* `FiniteRankCorrectionDel.S1_smul` : `T₁ (c • f) = c • T₁ f` for all data;
* `FiniteRankCorrectionDel.S1_add` : `T₁ (f + g) = T₁ f + T₁ g` for data measurable and bounded on
  the core slices (the Cauchy integrals are then absolutely convergent at every point; for merely
  integrable data the two sides could differ on a null set where the Cauchy integral diverges).
* `HolChartFamily.exists_del_rightInverse_integral_linear` : Lemma 3 for `∂` (as in
  `exists_del_rightInverse_integral`) with these two linearity statements for `T₁` added.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

/-- Data measurable and bounded on the core slices. -/
def BddData (F : HolChartFamily Y ι) (X : Set Y) (f : ι → ℂ → ℂ) : Prop :=
  (∀ i, Measurable (f i)) ∧ ∀ i, ∃ C : ℝ, ∀ z ∈ F.coreSlice X i, ‖f i z‖ ≤ C

omit [Fintype ι] in
theorem BddData.add {f g : ι → ℂ → ℂ} (hf : F.BddData X f) (hg : F.BddData X g) :
    F.BddData X (f + g) := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i), fun i => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 i
  obtain ⟨C', hC'⟩ := hg.2 i
  exact ⟨C + C', fun z hz => (norm_add_le _ _).trans (add_le_add (hC z hz) (hC' z hz))⟩

omit [Fintype ι] in
theorem BddData.smul {f : ι → ℂ → ℂ} (hf : F.BddData X f) (c : ℂ) : F.BddData X (c • f) := by
  refine ⟨fun i => (hf.1 i).const_smul c, fun i => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 i
  exact ⟨‖c‖ * C, fun z hz => by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg _)⟩

omit [Fintype ι] in
theorem BddData.sub {f g : ι → ℂ → ℂ} (hf : F.BddData X f) (hg : F.BddData X g) :
    F.BddData X (f - g) := by
  refine ⟨fun i => (hf.1 i).sub (hg.1 i), fun i => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 i
  obtain ⟨C', hC'⟩ := hg.2 i
  exact ⟨C + C', fun z hz => (norm_sub_le _ _).trans (add_le_add (hC z hz) (hC' z hz))⟩

theorem BddData.lpNormOn_ne_top [T2Space Y] (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hf : F.BddData X f) (r : ℝ≥0∞) : F.lpNormOn X r f ≠ ⊤ := by
  refine ENNReal.sum_ne_top.2 fun i _ => ?_
  obtain ⟨C, hC⟩ := hf.2 i
  have hs := (F.isCompact_coreSlice hX i).measurableSet
  refine ne_top_of_le_ne_top ?_ (eLpNorm_le_of_ae_bound (hf.1 i).aestronglyMeasurable
    ((ae_restrict_iff' hs).2 (Eventually.of_forall hC)))
  refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
  rw [Measure.restrict_apply_univ]
  exact ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (F.isCompact_coreSlice hX i).measure_ne_top

/-- Restriction to the slice space is homogeneous (no continuity needed: both sides are junk `0`
together). -/
theorem sliceRestr'_smul [T2Space Y] (hX : IsCompact X) (c : ℂ) (g : ι → ℂ → ℂ) :
    sliceRestr' F hX (c • g) = c • sliceRestr' F hX g := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_smul, zero_smul]
    have h0 : ∀ i, ContinuousOn ((0 : ι → ℂ → ℂ) i) (F.coreSlice X i) :=
      fun i => continuousOn_const
    rw [sliceRestr'_eq hX h0]
    funext i
    ext z
    simp
  by_cases hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)
  · have hcg : ∀ i, ContinuousOn ((c • g) i) (F.coreSlice X i) :=
      fun i => (hg i).const_smul c
    rw [sliceRestr'_eq hX hcg, sliceRestr'_eq hX hg]
    funext i
    ext z
    simp
  · have hcg : ¬ ∀ i, ContinuousOn ((c • g) i) (F.coreSlice X i) := by
      intro h
      refine hg fun i => ?_
      have := (h i).const_smul c⁻¹
      simpa [smul_smul, inv_mul_cancel₀ hc] using this
    unfold sliceRestr'
    rw [dite_eq_right_of_eq_false (eq_false hcg), dite_eq_right_of_eq_false (eq_false hg), smul_zero]

theorem sliceRestr'_add [T2Space Y] (hX : IsCompact X) {g h : ι → ℂ → ℂ}
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i))
    (hh : ∀ i, ContinuousOn (h i) (F.coreSlice X i)) :
    sliceRestr' F hX (g + h) = sliceRestr' F hX g + sliceRestr' F hX h := by
  have hgh : ∀ i, ContinuousOn ((g + h) i) (F.coreSlice X i) := fun i => (hg i).add (hh i)
  rw [sliceRestr'_eq hX hgh, sliceRestr'_eq hX hg, sliceRestr'_eq hX hh]
  funext i
  ext z
  simp

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

theorem bdd_data_of_bdd (D : F.ParametrixData X) {f : ι → ℂ → ℂ} (hf : F.BddData X f) (i : ι) :
    ∃ C, ∀ w, ‖D.data f i w‖ ≤ C := by
  obtain ⟨L, hL0, hL⟩ := D.exists_loc_bound
  obtain ⟨C, hC⟩ := hf.2 i
  refine ⟨L * max C 0, fun w => ?_⟩
  by_cases hw : w ∈ F.coreSlice X i
  · simp only [data, indicator_of_mem hw, norm_mul]
    exact mul_le_mul (hL i w) ((hC w hw).trans (le_max_left _ _)) (norm_nonneg _) hL0
  · simp only [data, indicator_of_notMem hw, norm_zero]
    positivity

/-- Additivity of `Q` on data measurable and bounded on the core slices. -/
theorem Q_add_of_bdd (D : F.ParametrixData X) (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : F.BddData X f) (hg : F.BddData X g) : D.Q (f + g) = D.Q f + D.Q g := by
  simp only [Q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← F.push_add]
  congr 1
  funext w
  rw [D.data_add, cauchyTransformConj_add_of_bdd (D.measurable_data hX (hf.1 i)).aestronglyMeasurable
    (D.bdd_data_of_bdd hf i) (D.hasCompactSupport_data hX f i)
    (D.measurable_data hX (hg.1 i)).aestronglyMeasurable
    (D.bdd_data_of_bdd hg i) (D.hasCompactSupport_data hX g i)]
  simp only [Pi.add_apply]
  ring

namespace FiniteRankCorrectionDel

variable {D : F.ParametrixData X} (R : D.FiniteRankCorrectionDel)

omit [T2Space Y] in
theorem B_smul (c : ℂ) (f : ι → ℂ → ℂ) : R.B (c • f) = c • R.B f := by
  simp only [B, R.coeff_smul, Finset.smul_sum, smul_smul]

theorem coeff_add_of_ne_top (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : F.lpNormOn X 1 f ≠ ⊤) (hg : F.lpNormOn X 1 g ≠ ⊤) (i : ι) (t : R.T i) :
    R.coeff (f + g) i t = R.coeff f i t + R.coeff g i t := by
  simp only [coeff, Pi.add_apply, indicator_add', mul_add]
  exact integral_add
    (integrable_mul_indicator_of_integrableOn hX
      (continuous_ofReal.comp (R.continuous_φ i t)).continuousOn (integrableOn_of_lpNormOn hf i))
    (integrable_mul_indicator_of_integrableOn hX
      (continuous_ofReal.comp (R.continuous_φ i t)).continuousOn (integrableOn_of_lpNormOn hg i))

theorem B_add_of_ne_top (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : F.lpNormOn X 1 f ≠ ⊤) (hg : F.lpNormOn X 1 g ≠ ⊤) : R.B (f + g) = R.B f + R.B g := by
  simp only [B, R.coeff_add_of_ne_top hX hf hg, add_smul, Finset.sum_add_distrib]

theorem wH_smul (hX : IsCompact X) (c : ℂ) (f : ι → ℂ → ℂ) : R.wH hX (c • f) = c • R.wH hX f := by
  simp only [wH, kernelOp_smul, sliceRestr'_smul]

theorem wH_add (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : F.lpNormOn X 1 f ≠ ⊤) (hg : F.lpNormOn X 1 g ≠ ⊤) :
    R.wH hX (f + g) = R.wH hX f + R.wH hX g := by
  have hint : ∀ {u : ι → ℂ → ℂ}, F.lpNormOn X 1 u ≠ ⊤ → ∀ i j w,
      Integrable fun ζ => R.corrKernel i j w ζ * (F.coreSlice X i).indicator (u i) ζ :=
    fun hu i j w => integrable_mul_indicator_of_integrableOn hX
      (R.continuous_corrKernel_right i j w).continuousOn (integrableOn_of_lpNormOn hu i)
  rw [wH, kernelOp_add (hint hf) (hint hg)]
  exact sliceRestr'_add hX (R.continuousOn_kernelOp_corr_of_ne_top hX hf)
    (R.continuousOn_kernelOp_corr_of_ne_top hX hg)

theorem PsiT_add (hX : IsCompact X) (u v : F.SliceSpace X) :
    R.PsiT (u + v) = R.PsiT u + R.PsiT v := by
  have h := R.PsiT_sub hX (u + v) v
  rw [add_sub_cancel_right] at h
  rw [← h, sub_add_cancel]

omit [T2Space Y] in
theorem PsiT_smul (c : ℂ) (u : F.SliceSpace X) : R.PsiT (c • u) = c • R.PsiT u := by
  simp only [PsiT, sliceExt_smul, D.Q_smul, R.B_smul, Submodule.coe_smul, smul_sub]

/-- **`T₁` is homogeneous.** -/
theorem S1_smul (hX : IsCompact X) (c : ℂ) (f : ι → ℂ → ℂ) :
    R.S1 hX (c • f) = c • R.S1 hX f := by
  rw [S1_eq, S1_eq, D.Q_smul, R.B_smul, R.wH_smul, map_smul, R.PsiT_smul, Submodule.coe_smul,
    smul_sub, smul_sub]

/-- **`T₁` is additive** on data measurable and bounded on the core slices. -/
theorem S1_add (hX : IsCompact X) {f g : ι → ℂ → ℂ} (hf : F.BddData X f) (hg : F.BddData X g) :
    R.S1 hX (f + g) = R.S1 hX f + R.S1 hX g := by
  have hf1 := hf.lpNormOn_ne_top hX 1
  have hg1 := hg.lpNormOn_ne_top hX 1
  rw [S1_eq, S1_eq, S1_eq, D.Q_add_of_bdd hX hf hg, R.B_add_of_ne_top hX hf1 hg1,
    R.wH_add hX hf1 hg1, map_add, R.PsiT_add hX, Submodule.coe_add]
  abel

theorem S1_sub (hX : IsCompact X) {f g : ι → ℂ → ℂ} (hf : F.BddData X f) (hg : F.BddData X g) :
    R.S1 hX (f - g) = R.S1 hX f - R.S1 hX g := by
  have h := R.S1_add hX (hf.sub hg) hg
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

end FiniteRankCorrectionDel

end ParametrixData

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y]
  (F : HolChartFamily Y ι)

/-- **Lemma 3 for `∂`, with linearity of `T₁`**: the statement of
`exists_del_rightInverse_integral`, plus `T₁ (c • f) = c • T₁ f` and `T₁ (f + g) = T₁ f + T₁ g`
for data measurable and bounded on the core slices. -/
theorem exists_del_rightInverse_integral_linear (hX : IsCompact X) (hXc : (Xᶜ).Nonempty)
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
            C * (F.lpNormOn X (3 / 2) b + F.lpNormOn X 1 b)) ∧
      (∀ (c : ℂ) f, T₁ (c • f) = c • T₁ f) ∧
      (∀ f g, F.BddData X f → F.BddData X g → T₁ (f + g) = T₁ f + T₁ g) := by
  obtain ⟨D⟩ := F.exists_parametrixData hX hF
  obtain ⟨R, hR⟩ := D.exists_finiteRankCorrectionDel_smoothWeights hX (F.delDenseOn hX hXc hF)
  exact ⟨R.S hX, R.S1 hX, R.S_mem hX,
    fun f hf hcont hsmooth j z hz hzX => R.dz_S_apply hX hf hcont hsmooth hz hzX,
    fun f hcont => R.S_eq_S1 hX hcont, R.exists_lpNormOn_S1_le hX,
    fun M _ hδ => R.exists_S1_net hX M hδ, R.exists_lpNormOn_S_dz_le hX hR,
    fun c f => R.S1_smul hX c f, fun f g hf hg => R.S1_add hX hf hg⟩

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.S1_smul
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.S1_add
#print axioms PLaplaceGenus.HolChartFamily.exists_del_rightInverse_integral_linear
