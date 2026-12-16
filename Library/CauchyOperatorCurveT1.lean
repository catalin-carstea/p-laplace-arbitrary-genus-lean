import CauchyOperatorCurveS1
import CauchyOperatorIntegralInverseDel

/-!
# Curve restriction of `T` (Lemma 3, part 2, curve assertion for `T`)

The `∂` analogue of `CauchyOperatorCurveS1`, for `R : D.FiniteRankCorrectionDel` and the extension
`T₁ = Q - B - (Q - B)(I + H)⁻¹ H` (`FiniteRankCorrectionDel.S1`):

* `FiniteRankCorrectionDel.exists_lintegral_PsiT_curve_le` : `‖(PsiT u)_j ∘ γ‖_{L¹} ≤ L ‖u‖`;
* `FiniteRankCorrectionDel.exists_T1_curve_net` : **compactness**: for a chart curve `γ` which is
  chord-arc and Lipschitz, `f ↦ (T₁ f)_j ∘ γ` maps balls of `lpNormOn X (3/2)` to totally bounded
  subsets of `L¹[a, b]` (finite nets).
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y} [T2Space Y]

namespace ParametrixData

namespace FiniteRankCorrectionDel

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {D : F.ParametrixData X}
  (R : D.FiniteRankCorrectionDel)

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem B_apply (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    ((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z =
      ∑ i, ∑ t, R.coeff f i t * ((R.v i t : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z := by
  rw [R.coe_B_eq]
  simp [Finset.sum_apply, smul_eq_mul]

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem continuousOn_v_curve {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target)
    (i : ι) (t : R.T i) :
    ContinuousOn (fun s => ((R.v i t : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s))
      (Icc a b) :=
  ((R.v i t).2.2 j).continuousOn.comp hγ.continuousOn fun s hs => hγt s hs

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **The finite-rank part along the curve is bounded** by the `L¹` norm. -/
theorem exists_lintegral_B_curve_le (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      ∫⁻ s in Icc a b, ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s)‖ₑ ≤
        C * F.lpNormOn X 1 f := by
  obtain ⟨Mφ, -, hMφ⟩ := R.exists_φ_bound hX
  obtain ⟨Cw, hCw, hb⟩ := exists_finCombo_curve_le _ (R.continuousOn_v_curve hγ hγt)
  refine ⟨ENNReal.ofReal Mφ * Cw, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCw,
    fun f hf => ?_⟩
  simp_rw [R.B_apply]
  refine (hb _ _ fun i t => R.enorm_coeff_le hX hMφ hf i t).trans (le_of_eq ?_)
  ring

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem aemeasurable_B_curve {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target)
    (f : ι → ℂ → ℂ) :
    AEMeasurable (fun s => ((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s))
      (volume.restrict (Icc a b)) := by
  simp_rw [R.B_apply]
  exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun t _ =>
    aemeasurable_const.mul ((R.continuousOn_v_curve hγ hγt i t).aemeasurable measurableSet_Icc)

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **The finite-rank part along the curve is compact.** -/
theorem exists_B_curve_net (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target)
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ℝ → ℂ), (∀ g ∈ N, AEMeasurable g (volume.restrict (Icc a b))) ∧
      ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) → F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, ∫⁻ s in Icc a b,
          ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s) - g s‖ₑ ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨Mφ, hMφ0, hMφ⟩ := R.exists_φ_bound hX
  set w : (i : ι) → R.T i → ℝ → ℂ :=
    fun i t s => ((R.v i t : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s) with hw
  obtain ⟨N, hN⟩ := exists_finCombo_curve_net w (R.continuousOn_v_curve hγ hγt)
    (Mφ * max M 0) hδ
  refine ⟨N.image fun e s => ∑ i, ∑ t, e i t * w i t s, ?_, fun f hf hfM => ?_⟩
  · intro g hg
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hg
    exact Finset.aemeasurable_fun_sum _ fun i _ => Finset.aemeasurable_fun_sum _ fun t _ =>
      aemeasurable_const.mul ((R.continuousOn_v_curve hγ hγt i t).aemeasurable measurableSet_Icc)
  have hc : ∀ i t, ‖R.coeff f i t‖ ≤ Mφ * max M 0 := by
    intro i t
    have h := R.enorm_coeff_le hX hMφ hf i t
    have h2 : ENNReal.ofReal Mφ * F.lpNormOn X 1 f ≤ ENNReal.ofReal (Mφ * max M 0) := by
      rw [ENNReal.ofReal_mul hMφ0]
      gcongr
      exact hfM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    rw [← ofReal_norm] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans h2)
  obtain ⟨e, heN, he⟩ := hN (R.coeff f) hc
  refine ⟨fun s => ∑ i, ∑ t, e i t * w i t s, Finset.mem_image.2 ⟨e, heN, rfl⟩, ?_⟩
  simp_rw [R.B_apply]
  exact he

/-! ### The correction term `(P - B)(I + H)⁻¹ H` -/

/-- **`PsiT` along the curve is bounded** by the sup norm on the slices. -/
theorem exists_lintegral_PsiT_curve_le (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hab : a ≤ b) (hγ : ChordArcOn γ (Icc a b) κ Λ)
    (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ u : F.SliceSpace X,
      ∫⁻ s in Icc a b, ‖R.PsiT u j (γ s)‖ₑ ≤ L * ENNReal.ofReal ‖u‖ := by
  obtain ⟨CP, hCP, hP⟩ := D.exists_lintegral_patchOp_curve_le hX 0 1
    planarCurveCompact_cauchyTransformConj hab hγ hγt
  obtain ⟨CB, hCB, hB⟩ := R.exists_lintegral_B_curve_le hX hγ hγt
  set V32 := ∑ i, volume (F.coreSlice X i) ^ ((3 : ℝ≥0∞) / 2).toReal⁻¹
  set V1 := ∑ i, volume (F.coreSlice X i) ^ (1 : ℝ≥0∞).toReal⁻¹
  refine ⟨CP * V32 + CB * V1, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hCP (sliceVol_ne_top hX _),
    ENNReal.mul_ne_top hCB (sliceVol_ne_top hX _)⟩, fun u => ?_⟩
  have hm : ∀ i, Measurable (sliceExt u i) := measurable_sliceExt hX u
  have hPm : AEMeasurable (fun s => ‖D.Q (sliceExt u) j (γ s)‖ₑ) (volume.restrict (Icc a b)) :=
    (D.aemeasurable_patchOp_curve hX 0 1 planarCurveCompact_cauchyTransformConj hγ.continuousOn
      hm).eNorm
  calc ∫⁻ s in Icc a b, ‖R.PsiT u j (γ s)‖ₑ
      ≤ ∫⁻ s in Icc a b, (‖D.Q (sliceExt u) j (γ s)‖ₑ +
          ‖((R.B (sliceExt u) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s)‖ₑ) := by
        refine lintegral_mono fun s => ?_
        simp only [PsiT, Pi.sub_apply]
        exact eNorm_sub_le
    _ = (∫⁻ s in Icc a b, ‖D.Q (sliceExt u) j (γ s)‖ₑ) +
          ∫⁻ s in Icc a b, ‖((R.B (sliceExt u) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s)‖ₑ :=
        lintegral_add_left' hPm _
    _ ≤ CP * F.lpNormOn X (3 / 2) (sliceExt u) + CB * F.lpNormOn X 1 (sliceExt u) :=
        add_le_add (hP _ hm) (hB _ hm)
    _ ≤ CP * (V32 * ENNReal.ofReal ‖u‖) + CB * (V1 * ENNReal.ofReal ‖u‖) := by
        gcongr
        · exact lpNormOn_sliceExt_le hX _ u
        · exact lpNormOn_sliceExt_le hX _ u
    _ = (CP * V32 + CB * V1) * ENNReal.ofReal ‖u‖ := by ring

/-- **Compactness of the curve restriction of `T`** (the right inverse of `∂`, extended form `T₁`): for a chart curve `γ` on `[a, b]` in the
target of chart `j` which is chord-arc and Lipschitz, every ball of the chartwise `L^{3/2}` norm is
mapped by `f ↦ (T₁ f)_j ∘ γ` into a totally bounded subset of `L¹[a, b]`: for all `M, δ` there are
finitely many `g` with every image within `δ` of one of them. -/
theorem exists_T1_curve_net (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ} (hab : a ≤ b)
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target)
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ℝ → ℂ), ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, ∫⁻ s in Icc a b, ‖R.S1 hX f j (γ s) - g s‖ₑ ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨V, hV, hV1⟩ := curve_lpNormOn_one_le (F := F) hX
  set M1 : ℝ := V.toReal * max M 0 with hM1
  have hL1 : ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) f ≤ ENNReal.ofReal M → F.lpNormOn X 1 f ≤ ENNReal.ofReal M1 := by
    intro f hf hfM
    refine (hV1 f hf).trans ?_
    rw [hM1, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV]
    gcongr
    exact hfM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨NP, hNPm, hNP⟩ := D.exists_patchOp_curve_net hX 0 1 planarCurveCompact_cauchyTransformConj
    hab hγ hγt M (δ := δ / 3) (by positivity)
  obtain ⟨NB, hNBm, hNB⟩ := R.exists_B_curve_net hX hγ hγt M1 (δ := δ / 3) (by positivity)
  obtain ⟨L, hL, hPsi⟩ := R.exists_lintegral_PsiT_curve_le hX hab hγ hγt
  set ρ : ℝ := ‖R.resolvent hX‖
  set η : ℝ := δ / 3 / ((L.toReal + 1) * (ρ + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨NW, hNW⟩ := R.exists_wH_net hX M1 hη0
  refine ⟨((NP ×ˢ NB) ×ˢ NW).image fun x s => x.1.1 s - x.1.2 s -
    R.PsiT (R.resolvent hX x.2) j (γ s), fun f hf hfM => ?_⟩
  have hfM1 := hL1 f hf hfM
  obtain ⟨a', haN, ha⟩ := hNP f hf hfM
  obtain ⟨b', hbN, hb⟩ := hNB f hf hfM1
  obtain ⟨w, hwN, hw⟩ := hNW f hf hfM1
  refine ⟨fun s => a' s - b' s - R.PsiT (R.resolvent hX w) j (γ s), Finset.mem_image.2
    ⟨((a', b'), w), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨haN, hbN⟩, hwN⟩, rfl⟩, ?_⟩
  have hdiff : ∀ s, R.S1 hX f j (γ s) - (a' s - b' s - R.PsiT (R.resolvent hX w) j (γ s)) =
      (D.Q f j (γ s) - a' s) -
        (((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s) - b' s) -
        R.PsiT (R.resolvent hX (R.wH hX f - w)) j (γ s) := by
    intro s
    have h1 : R.PsiT (R.resolvent hX (R.wH hX f - w)) =
        R.PsiT (R.resolvent hX (R.wH hX f)) - R.PsiT (R.resolvent hX w) := by
      rw [map_sub, R.PsiT_sub hX]
    rw [h1, S1_eq]
    simp only [Pi.sub_apply]
    ring
  simp_rw [hdiff]
  have hres : ‖R.resolvent hX (R.wH hX f - w)‖ ≤ ρ * η :=
    ((R.resolvent hX).le_opNorm _).trans (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
  have h3 : ∫⁻ s in Icc a b, ‖R.PsiT (R.resolvent hX (R.wH hX f - w)) j (γ s)‖ₑ ≤
      ENNReal.ofReal (δ / 3) := by
    refine (hPsi _).trans ?_
    rw [← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hL0 : 0 ≤ L.toReal := ENNReal.toReal_nonneg
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    calc L.toReal * ‖R.resolvent hX (R.wH hX f - w)‖ ≤ L.toReal * (ρ * η) :=
          mul_le_mul_of_nonneg_left hres hL0
      _ ≤ (L.toReal + 1) * ((ρ + 1) * η) := by gcongr <;> linarith
      _ = δ / 3 := by
          rw [hη]
          field_simp
  have hAm : AEMeasurable (fun s => ‖D.Q f j (γ s) - a' s‖ₑ) (volume.restrict (Icc a b)) :=
    ((D.aemeasurable_patchOp_curve hX 0 1 planarCurveCompact_cauchyTransformConj hγ.continuousOn
      hf).sub (hNPm a' haN)).eNorm
  have hBm : AEMeasurable (fun s => ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s) -
      b' s‖ₑ) (volume.restrict (Icc a b)) :=
    ((R.aemeasurable_B_curve hγ hγt f).sub (hNBm b' hbN)).eNorm
  calc ∫⁻ s in Icc a b, ‖(D.Q f j (γ s) - a' s) -
        (((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s) - b' s) -
        R.PsiT (R.resolvent hX (R.wH hX f - w)) j (γ s)‖ₑ
      ≤ ∫⁻ s in Icc a b, (‖D.Q f j (γ s) - a' s‖ₑ +
          ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s) - b' s‖ₑ +
          ‖R.PsiT (R.resolvent hX (R.wH hX f - w)) j (γ s)‖ₑ) :=
        lintegral_mono fun s => eNorm_sub_le.trans (add_le_add eNorm_sub_le le_rfl)
    _ = (∫⁻ s in Icc a b, ‖D.Q f j (γ s) - a' s‖ₑ) +
          (∫⁻ s in Icc a b, ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s) - b' s‖ₑ) +
          ∫⁻ s in Icc a b, ‖R.PsiT (R.resolvent hX (R.wH hX f - w)) j (γ s)‖ₑ := by
        rw [lintegral_add_left' (f := fun s => ‖D.Q f j (γ s) - a' s‖ₑ +
          ‖((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j (γ s) - b' s‖ₑ) (hAm.add hBm),
          lintegral_add_left' hAm]
    _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) :=
        add_le_add (add_le_add ha hb) h3
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end FiniteRankCorrectionDel

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_B_curve_net
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_lintegral_PsiT_curve_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_T1_curve_net
