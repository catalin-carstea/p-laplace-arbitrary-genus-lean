import CauchyOperatorCurveT1
import CauchyOperatorCompact

/-!
# Lemma 12, boundary part: the curve operators as bounded operators `L^{3/2} → L¹(arc)`

For a chart curve `γ : [a, b] → target j` which is chord-arc and Lipschitz:

* `FiniteRankCorrection.exists_lintegral_S1_curve_le` :
  `∫_a^b |(S₁ f)_j (γ s)| ds ≤ C ‖f‖_{3/2}` (chartwise `L^{3/2}` norm on the core slices);
* `FiniteRankCorrectionDel.exists_lintegral_T1_curve_le` : the same for `T₁`;
* `FiniteRankCorrection.exists_lintegral_Sop_curve_le` : for a curve inside the core slice of
  chart `j`, the slice-space form `∫_a^b |(S w)_j (γ s)| ds ≤ C ‖w‖_{3/2}`.

(This file does not import `DegeneratePhaseSurfaceBridge`: both `CauchyOperatorCurveS1` and
`DegeneratePhaseSurfaceBridge` declare `HolChartFamily.lpNormOn_one_le`.)
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y} [T2Space Y]

namespace ParametrixData

namespace FiniteRankCorrection

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {D : F.ParametrixData X}
  (R : D.FiniteRankCorrection)

/-- **The curve operator of `S` is bounded `L^{3/2} → L¹[a, b]`.** -/
theorem exists_lintegral_S1_curve_le (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hab : a ≤ b) (hγ : ChordArcOn γ (Icc a b) κ Λ)
    (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      ∫⁻ s in Icc a b, ‖R.S1 hX f j (γ s)‖ₑ ≤ C * F.lpNormOn X (3 / 2) f := by
  obtain ⟨CP, hCP, hP⟩ := D.exists_lintegral_patchOp_curve_le hX 0 0
    planarCurveCompact_cauchyTransform hab hγ hγt
  obtain ⟨CB, hCB, hB⟩ := R.exists_lintegral_B_curve_le hX hγ hγt
  obtain ⟨L, hL, hPsi⟩ := R.exists_lintegral_PsiT_curve_le hX hab hγ hγt
  obtain ⟨V, hV, hV1⟩ := curve_lpNormOn_one_le (F := F) hX
  set c : ℝ := ‖R.resolvent hX‖ * max R.M 0
  refine ⟨CP + (CB + L * ENNReal.ofReal c) * V + 1,
    by simp [hCP, hCB, hL, hV, ENNReal.mul_eq_top], fun f hf => ?_⟩
  by_cases h32 : F.lpNormOn X (3 / 2) f = ⊤
  · rw [h32, ENNReal.mul_top (by simp)]
    exact le_top
  have h1le := hV1 f hf
  have hfin : F.lpNormOn X 1 f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hV h32) h1le
  have hPm : AEMeasurable (fun s => ‖D.P f j (γ s)‖ₑ) (volume.restrict (Icc a b)) :=
    (D.aemeasurable_patchOp_curve hX 0 0 planarCurveCompact_cauchyTransform hγ.continuousOn
      hf).eNorm
  have hBm : AEMeasurable (fun s => ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s)‖ₑ)
      (volume.restrict (Icc a b)) := (R.aemeasurable_B_curve hγ hγt f).eNorm
  have hres : ‖R.resolvent hX (R.wH hX f)‖ ≤ c * (F.lpNormOn X 1 f).toReal := by
    refine ((R.resolvent hX).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (R.norm_wH_le hX hf hfin) (norm_nonneg _)
  calc ∫⁻ s in Icc a b, ‖R.S1 hX f j (γ s)‖ₑ
      ≤ ∫⁻ s in Icc a b, (‖D.P f j (γ s)‖ₑ +
          ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s)‖ₑ +
          ‖R.PsiT (R.resolvent hX (R.wH hX f)) j (γ s)‖ₑ) := by
        refine lintegral_mono fun s => ?_
        rw [S1_eq]
        simp only [Pi.sub_apply]
        exact eNorm_sub_le.trans (add_le_add eNorm_sub_le le_rfl)
    _ = (∫⁻ s in Icc a b, ‖D.P f j (γ s)‖ₑ) +
          (∫⁻ s in Icc a b, ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s)‖ₑ) +
          ∫⁻ s in Icc a b, ‖R.PsiT (R.resolvent hX (R.wH hX f)) j (γ s)‖ₑ := by
        rw [lintegral_add_left' (f := fun s => ‖D.P f j (γ s)‖ₑ +
          ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s)‖ₑ) (hPm.add hBm),
          lintegral_add_left' hPm]
    _ ≤ CP * F.lpNormOn X (3 / 2) f + CB * F.lpNormOn X 1 f +
          L * ENNReal.ofReal ‖R.resolvent hX (R.wH hX f)‖ :=
        add_le_add (add_le_add (hP f hf) (hB f hf)) (hPsi _)
    _ ≤ CP * F.lpNormOn X (3 / 2) f + CB * F.lpNormOn X 1 f +
          L * (ENNReal.ofReal c * F.lpNormOn X 1 f) := by
        gcongr
        refine (ENNReal.ofReal_le_ofReal hres).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]
    _ = CP * F.lpNormOn X (3 / 2) f + (CB + L * ENNReal.ofReal c) * F.lpNormOn X 1 f := by ring
    _ ≤ CP * F.lpNormOn X (3 / 2) f +
          (CB + L * ENNReal.ofReal c) * (V * F.lpNormOn X (3 / 2) f) := by gcongr
    _ = (CP + (CB + L * ENNReal.ofReal c) * V) * F.lpNormOn X (3 / 2) f := by ring
    _ ≤ (CP + (CB + L * ENNReal.ofReal c) * V + 1) * F.lpNormOn X (3 / 2) f := by
        exact mul_le_mul_of_nonneg_right le_self_add bot_le

/-- `S` on continuous slice data agrees with `S₁` of the extension by zero on the core slices. -/
theorem sliceExt_Sop_eq_S1 (hX : IsCompact X) (w : F.SliceSpace X) {i : ι} {z : ℂ}
    (hz : z ∈ F.coreSlice X i) : sliceExt (R.Sop hX w) i z = R.S1 hX (sliceExt w) i z := by
  have hw : sliceRestr hX (sliceExt w) (continuousOn_sliceExt w) = w := by
    funext j
    ext z
    rw [sliceRestr_apply, sliceExt_of_mem _ z.2]
  rw [sliceExt_of_mem _ hz, ← R.S_eq_S1 hX (continuousOn_sliceExt w)]
  conv_lhs => rw [← hw]
  rw [R.Sop_sliceRestr hX]
  rfl

/-- **The curve operator of `S` on slice data** (curve inside the core slice of chart `j`). -/
theorem exists_lintegral_Sop_curve_le (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hab : a ≤ b) (hγ : ChordArcOn γ (Icc a b) κ Λ)
    (hγs : ∀ t ∈ Icc a b, γ t ∈ F.coreSlice X j) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : F.SliceSpace X,
      ∫⁻ s in Icc a b, ‖sliceExt (R.Sop hX w) j (γ s)‖ₑ ≤
        C * F.lpNormOn X (3 / 2) (sliceExt w) := by
  obtain ⟨C, hC, h⟩ := R.exists_lintegral_S1_curve_le hX hab hγ
    (fun t ht => F.coreSlice_subset_target X j (hγs t ht))
  refine ⟨C, hC, fun w => ?_⟩
  rw [setLIntegral_congr_fun measurableSet_Icc
    (g := fun s => ‖R.S1 hX (sliceExt w) j (γ s)‖ₑ)
    (fun s hs => by rw [R.sliceExt_Sop_eq_S1 hX w (hγs s hs)])]
  exact h _ (measurable_sliceExt hX w)

end FiniteRankCorrection

namespace FiniteRankCorrectionDel

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {D : F.ParametrixData X}
  (R : D.FiniteRankCorrectionDel)

/-- **The curve operator of `T` is bounded `L^{3/2} → L¹[a, b]`.** -/
theorem exists_lintegral_T1_curve_le (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hab : a ≤ b) (hγ : ChordArcOn γ (Icc a b) κ Λ)
    (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      ∫⁻ s in Icc a b, ‖R.S1 hX f j (γ s)‖ₑ ≤ C * F.lpNormOn X (3 / 2) f := by
  obtain ⟨CP, hCP, hP⟩ := D.exists_lintegral_patchOp_curve_le hX 0 1
    planarCurveCompact_cauchyTransformConj hab hγ hγt
  obtain ⟨CB, hCB, hB⟩ := R.exists_lintegral_B_curve_le hX hγ hγt
  obtain ⟨L, hL, hPsi⟩ := R.exists_lintegral_PsiT_curve_le hX hab hγ hγt
  obtain ⟨V, hV, hV1⟩ := curve_lpNormOn_one_le (F := F) hX
  set c : ℝ := ‖R.resolvent hX‖ * max R.M 0
  refine ⟨CP + (CB + L * ENNReal.ofReal c) * V + 1,
    by simp [hCP, hCB, hL, hV, ENNReal.mul_eq_top], fun f hf => ?_⟩
  by_cases h32 : F.lpNormOn X (3 / 2) f = ⊤
  · rw [h32, ENNReal.mul_top (by simp)]
    exact le_top
  have h1le := hV1 f hf
  have hfin : F.lpNormOn X 1 f ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hV h32) h1le
  have hPm : AEMeasurable (fun s => ‖D.Q f j (γ s)‖ₑ) (volume.restrict (Icc a b)) :=
    (D.aemeasurable_patchOp_curve hX 0 1 planarCurveCompact_cauchyTransformConj hγ.continuousOn
      hf).eNorm
  have hBm : AEMeasurable (fun s => ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s)‖ₑ)
      (volume.restrict (Icc a b)) := (R.aemeasurable_B_curve hγ hγt f).eNorm
  have hres : ‖R.resolvent hX (R.wH hX f)‖ ≤ c * (F.lpNormOn X 1 f).toReal := by
    refine ((R.resolvent hX).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (R.norm_wH_le hX hf hfin) (norm_nonneg _)
  calc ∫⁻ s in Icc a b, ‖R.S1 hX f j (γ s)‖ₑ
      ≤ ∫⁻ s in Icc a b, (‖D.Q f j (γ s)‖ₑ +
          ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s)‖ₑ +
          ‖R.PsiT (R.resolvent hX (R.wH hX f)) j (γ s)‖ₑ) := by
        refine lintegral_mono fun s => ?_
        rw [S1_eq]
        simp only [Pi.sub_apply]
        exact eNorm_sub_le.trans (add_le_add eNorm_sub_le le_rfl)
    _ = (∫⁻ s in Icc a b, ‖D.Q f j (γ s)‖ₑ) +
          (∫⁻ s in Icc a b, ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s)‖ₑ) +
          ∫⁻ s in Icc a b, ‖R.PsiT (R.resolvent hX (R.wH hX f)) j (γ s)‖ₑ := by
        rw [lintegral_add_left' (f := fun s => ‖D.Q f j (γ s)‖ₑ +
          ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s)‖ₑ) (hPm.add hBm),
          lintegral_add_left' hPm]
    _ ≤ CP * F.lpNormOn X (3 / 2) f + CB * F.lpNormOn X 1 f +
          L * ENNReal.ofReal ‖R.resolvent hX (R.wH hX f)‖ :=
        add_le_add (add_le_add (hP f hf) (hB f hf)) (hPsi _)
    _ ≤ CP * F.lpNormOn X (3 / 2) f + CB * F.lpNormOn X 1 f +
          L * (ENNReal.ofReal c * F.lpNormOn X 1 f) := by
        gcongr
        refine (ENNReal.ofReal_le_ofReal hres).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]
    _ = CP * F.lpNormOn X (3 / 2) f + (CB + L * ENNReal.ofReal c) * F.lpNormOn X 1 f := by ring
    _ ≤ CP * F.lpNormOn X (3 / 2) f +
          (CB + L * ENNReal.ofReal c) * (V * F.lpNormOn X (3 / 2) f) := by gcongr
    _ = (CP + (CB + L * ENNReal.ofReal c) * V) * F.lpNormOn X (3 / 2) f := by ring
    _ ≤ (CP + (CB + L * ENNReal.ofReal c) * V + 1) * F.lpNormOn X (3 / 2) f := by
        exact mul_le_mul_of_nonneg_right le_self_add bot_le

end FiniteRankCorrectionDel

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_lintegral_S1_curve_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_lintegral_Sop_curve_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_lintegral_T1_curve_le
