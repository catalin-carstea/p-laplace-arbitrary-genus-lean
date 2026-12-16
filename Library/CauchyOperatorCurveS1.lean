import CauchyOperatorCurvePatch
import CauchyOperatorIntegralInverseBound

/-!
# Curve restriction of `S` (Lemma 3, part 2, curve assertion for `S`)

For a chart curve `γ : [a, b] → target j` which is chord-arc and Lipschitz
(`κ |s - t| ≤ |γ s - γ t| ≤ Λ |s - t|`, e.g. a `C¹` chord-arc parametrization of an arc of `∂X` or
of a smooth curve in `X°` in chart `j`), the restriction `f ↦ (S₁ f)_j ∘ γ` maps every ball of
the chartwise `L^{3/2}` norm `lpNormOn X (3/2)` to a totally bounded subset of `L¹[a, b]`:

* `curve_lpNormOn_one_le` : `‖f‖_1 ≤ V ‖f‖_{3/2}` chartwise;
* `exists_finCombo_curve_le`, `exists_finCombo_curve_net` : finite-rank combinations of curve
  functions continuous on `[a, b]`;
* `FiniteRankCorrection.exists_lintegral_PsiT_curve_le` : `‖(PsiT u)_j ∘ γ‖_{L¹} ≤ L ‖u‖`;
* `FiniteRankCorrection.exists_S1_curve_net` : **compactness** of the curve restriction of
  `S₁ = P - B - (P - B)(I + H)⁻¹ H` as finite nets in `L¹[a, b]`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

/-! ### Finite-rank combinations along a curve -/

section FinCombo

variable {ι : Type*} [Fintype ι] {T : ι → Type*} [∀ i, Fintype (T i)] {a b : ℝ}

theorem lintegral_curve_ne_top {w : ℝ → ℂ} (hw : ContinuousOn w (Icc a b)) :
    ∫⁻ s in Icc a b, ‖w s‖ₑ ≠ ⊤ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Icc a b, ENNReal.ofReal B) ?_
    (setLIntegral_mono' measurableSet_Icc fun s hs => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB s hs))
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- **Bound for finite combinations** `∑ᵢ ∑ₜ dᵢₜ wᵢₜ` along the curve. -/
theorem exists_finCombo_curve_le (w : (i : ι) → T i → ℝ → ℂ)
    (hw : ∀ i t, ContinuousOn (w i t) (Icc a b)) :
    ∃ Cw : ℝ≥0∞, Cw ≠ ⊤ ∧ ∀ (d : (i : ι) → T i → ℂ) (ρ : ℝ≥0∞), (∀ i t, ‖d i t‖ₑ ≤ ρ) →
      ∫⁻ s in Icc a b, ‖∑ i, ∑ t, d i t * w i t s‖ₑ ≤ ρ * Cw := by
  refine ⟨∑ i, ∑ t, ∫⁻ s in Icc a b, ‖w i t s‖ₑ, ENNReal.sum_ne_top.2 fun i _ =>
    ENNReal.sum_ne_top.2 fun t _ => lintegral_curve_ne_top (hw i t), fun d ρ hd => ?_⟩
  have hm : ∀ i t, AEMeasurable (fun s => ‖w i t s‖ₑ) (volume.restrict (Icc a b)) :=
    fun i t => ((hw i t).aemeasurable measurableSet_Icc).eNorm
  calc ∫⁻ s in Icc a b, ‖∑ i, ∑ t, d i t * w i t s‖ₑ
      ≤ ∫⁻ s in Icc a b, ∑ i, ∑ t, ρ * ‖w i t s‖ₑ := by
        refine lintegral_mono fun s => (eNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => (eNorm_sum_le _ _).trans
            (Finset.sum_le_sum fun t _ => ?_))
        rw [eNorm_mul]
        gcongr
        exact hd i t
    _ = ρ * ∑ i, ∑ t, ∫⁻ s in Icc a b, ‖w i t s‖ₑ := by
        rw [lintegral_finsetSum' _ fun i _ => Finset.aemeasurable_fun_sum _ fun t _ =>
          (hm i t).const_mul ρ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_finsetSum' _ fun t _ => (hm i t).const_mul ρ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        exact lintegral_const_mul'' _ (hm i t)

/-- **Finite nets for bounded finite combinations** along the curve. -/
theorem exists_finCombo_curve_net (w : (i : ι) → T i → ℝ → ℂ)
    (hw : ∀ i t, ContinuousOn (w i t) (Icc a b)) (ρ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset ((i : ι) → T i → ℂ), ∀ d : (i : ι) → T i → ℂ, (∀ i t, ‖d i t‖ ≤ ρ) →
      ∃ e ∈ N, ∫⁻ s in Icc a b, ‖∑ i, ∑ t, d i t * w i t s - ∑ i, ∑ t, e i t * w i t s‖ₑ ≤
        ENNReal.ofReal δ := by
  classical
  obtain ⟨Cw, hCw, hb⟩ := exists_finCombo_curve_le w hw
  set η : ℝ := δ / (Cw.toReal + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨S, hSf, hScov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : ℂ) ρ).totallyBounded η hη0
  refine ⟨Fintype.piFinset fun i => Fintype.piFinset fun _ : T i => hSf.toFinset,
    fun d hd => ?_⟩
  have hc : ∀ i (t : T i), ∃ e ∈ S, ‖d i t - e‖ < η := by
    intro i t
    obtain ⟨e, he, hde⟩ := mem_iUnion₂.1 (hScov (mem_closedBall_zero_iff.2 (hd i t)))
    exact ⟨e, he, by rw [← dist_eq_norm]; exact mem_ball.1 hde⟩
  choose e heS he using hc
  refine ⟨e, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun t =>
    hSf.mem_toFinset.2 (heS i t), ?_⟩
  have hdiff : ∀ s, ∑ i, ∑ t, d i t * w i t s - ∑ i, ∑ t, e i t * w i t s =
      ∑ i, ∑ t, (d i t - e i t) * w i t s := fun s => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => (sub_mul _ _ _).symm
  simp_rw [hdiff]
  refine (hb (fun i t => d i t - e i t) (ENNReal.ofReal η) fun i t => ?_).trans ?_
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (he i t).le
  · rw [← ENNReal.ofReal_toReal hCw, ← ENNReal.ofReal_mul hη0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [ENNReal.toReal_nonneg (a := Cw)]

end FinCombo

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y} [T2Space Y]

/-- **`L¹` by `L^{3/2}`** on the core slices: `‖f‖_1 ≤ V ‖f‖_{3/2}`. -/
theorem curve_lpNormOn_one_le (hX : IsCompact X) :
    ∃ V : ℝ≥0∞, V ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X 1 f ≤ V * F.lpNormOn X (3 / 2) f := by
  refine ⟨∑ i, volume (F.coreSlice X i) ^ (1 / 3 : ℝ), ENNReal.sum_ne_top.2 fun i _ =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (F.isCompact_coreSlice hX i).measure_ne_top,
    fun f hf => ?_⟩
  have ht : (1 / (1 : ℝ≥0∞).toReal - 1 / ((3 : ℝ≥0∞) / 2).toReal) = 1 / 3 := by
    rw [ENNReal.toReal_div]
    norm_num
  calc F.lpNormOn X 1 f = ∑ i, eLpNorm (f i) 1 (volume.restrict (F.coreSlice X i)) := rfl
    _ ≤ ∑ i, F.lpNormOn X (3 / 2) f * volume (F.coreSlice X i) ^ (1 / 3 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_three_halves
          (hf i).aestronglyMeasurable.restrict).trans ?_
        rw [Measure.restrict_apply_univ, ht]
        gcongr
        exact eLpNorm_le_lpNormOn X _ f i
    _ = (∑ i, volume (F.coreSlice X i) ^ (1 / 3 : ℝ)) * F.lpNormOn X (3 / 2) f := by
        rw [← Finset.mul_sum, mul_comm]

namespace ParametrixData

namespace FiniteRankCorrection

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {D : F.ParametrixData X}
  (R : D.FiniteRankCorrection)

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem B_apply (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j z =
      ∑ i, ∑ t, R.coeff f i t * ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j z := by
  rw [R.coe_B_eq]
  simp [Finset.sum_apply, smul_eq_mul]

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem continuousOn_v_curve {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target)
    (i : ι) (t : R.T i) :
    ContinuousOn (fun s => ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s))
      (Icc a b) :=
  ((R.v i t).2.2 j).continuousOn.comp hγ.continuousOn fun s hs => hγt s hs

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **The finite-rank part along the curve is bounded** by the `L¹` norm. -/
theorem exists_lintegral_B_curve_le (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ}
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      ∫⁻ s in Icc a b, ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s)‖ₑ ≤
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
    AEMeasurable (fun s => ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s))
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
          ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s) - g s‖ₑ ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨Mφ, hMφ0, hMφ⟩ := R.exists_φ_bound hX
  set w : (i : ι) → R.T i → ℝ → ℂ :=
    fun i t s => ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s) with hw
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
  obtain ⟨CP, hCP, hP⟩ := D.exists_lintegral_patchOp_curve_le hX 0 0
    planarCurveCompact_cauchyTransform hab hγ hγt
  obtain ⟨CB, hCB, hB⟩ := R.exists_lintegral_B_curve_le hX hγ hγt
  set V32 := ∑ i, volume (F.coreSlice X i) ^ ((3 : ℝ≥0∞) / 2).toReal⁻¹
  set V1 := ∑ i, volume (F.coreSlice X i) ^ (1 : ℝ≥0∞).toReal⁻¹
  refine ⟨CP * V32 + CB * V1, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hCP (sliceVol_ne_top hX _),
    ENNReal.mul_ne_top hCB (sliceVol_ne_top hX _)⟩, fun u => ?_⟩
  have hm : ∀ i, Measurable (sliceExt u i) := measurable_sliceExt hX u
  have hPm : AEMeasurable (fun s => ‖D.P (sliceExt u) j (γ s)‖ₑ) (volume.restrict (Icc a b)) :=
    (D.aemeasurable_patchOp_curve hX 0 0 planarCurveCompact_cauchyTransform hγ.continuousOn
      hm).eNorm
  calc ∫⁻ s in Icc a b, ‖R.PsiT u j (γ s)‖ₑ
      ≤ ∫⁻ s in Icc a b, (‖D.P (sliceExt u) j (γ s)‖ₑ +
          ‖((R.B (sliceExt u) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s)‖ₑ) := by
        refine lintegral_mono fun s => ?_
        simp only [PsiT, Pi.sub_apply]
        exact eNorm_sub_le
    _ = (∫⁻ s in Icc a b, ‖D.P (sliceExt u) j (γ s)‖ₑ) +
          ∫⁻ s in Icc a b, ‖((R.B (sliceExt u) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s)‖ₑ :=
        lintegral_add_left' hPm _
    _ ≤ CP * F.lpNormOn X (3 / 2) (sliceExt u) + CB * F.lpNormOn X 1 (sliceExt u) :=
        add_le_add (hP _ hm) (hB _ hm)
    _ ≤ CP * (V32 * ENNReal.ofReal ‖u‖) + CB * (V1 * ENNReal.ofReal ‖u‖) := by
        gcongr
        · exact lpNormOn_sliceExt_le hX _ u
        · exact lpNormOn_sliceExt_le hX _ u
    _ = (CP * V32 + CB * V1) * ENNReal.ofReal ‖u‖ := by ring

/-- **Compactness of the curve restriction of `S`**: for a chart curve `γ` on `[a, b]` in the
target of chart `j` which is chord-arc and Lipschitz, every ball of the chartwise `L^{3/2}` norm is
mapped by `f ↦ (S₁ f)_j ∘ γ` into a totally bounded subset of `L¹[a, b]`: for all `M, δ` there are
finitely many `g` with every image within `δ` of one of them. -/
theorem exists_S1_curve_net (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ} (hab : a ≤ b)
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
  obtain ⟨NP, hNPm, hNP⟩ := D.exists_patchOp_curve_net hX 0 0 planarCurveCompact_cauchyTransform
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
      (D.P f j (γ s) - a' s) -
        (((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s) - b' s) -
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
  have hAm : AEMeasurable (fun s => ‖D.P f j (γ s) - a' s‖ₑ) (volume.restrict (Icc a b)) :=
    ((D.aemeasurable_patchOp_curve hX 0 0 planarCurveCompact_cauchyTransform hγ.continuousOn
      hf).sub (hNPm a' haN)).eNorm
  have hBm : AEMeasurable (fun s => ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s) -
      b' s‖ₑ) (volume.restrict (Icc a b)) :=
    ((R.aemeasurable_B_curve hγ hγt f).sub (hNBm b' hbN)).eNorm
  calc ∫⁻ s in Icc a b, ‖(D.P f j (γ s) - a' s) -
        (((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s) - b' s) -
        R.PsiT (R.resolvent hX (R.wH hX f - w)) j (γ s)‖ₑ
      ≤ ∫⁻ s in Icc a b, (‖D.P f j (γ s) - a' s‖ₑ +
          ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s) - b' s‖ₑ +
          ‖R.PsiT (R.resolvent hX (R.wH hX f - w)) j (γ s)‖ₑ) :=
        lintegral_mono fun s => eNorm_sub_le.trans (add_le_add eNorm_sub_le le_rfl)
    _ = (∫⁻ s in Icc a b, ‖D.P f j (γ s) - a' s‖ₑ) +
          (∫⁻ s in Icc a b, ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s) - b' s‖ₑ) +
          ∫⁻ s in Icc a b, ‖R.PsiT (R.resolvent hX (R.wH hX f - w)) j (γ s)‖ₑ := by
        rw [lintegral_add_left' (f := fun s => ‖D.P f j (γ s) - a' s‖ₑ +
          ‖((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j (γ s) - b' s‖ₑ) (hAm.add hBm),
          lintegral_add_left' hAm]
    _ ≤ ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3) :=
        add_le_add (add_le_add ha hb) h3
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.curve_lpNormOn_one_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_B_curve_net
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_lintegral_PsiT_curve_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_S1_curve_net
