import CauchyOperatorIntegralInverse

/-!
# `S : L¹ → L^{3/2}` is bounded and compact (Lemma 3, part 2 for `S`)

For the extension `S₁ = P - B - (P - B)(I + H)⁻¹ H` of the right inverse `S` of `∂̄`
(`FiniteRankCorrection.S1`, equal to `S` on continuous data by `S_eq_S1`):

* `exists_bcf_net` : Arzelà–Ascoli in the form of finite nets for a bounded equicontinuous family.
* `FiniteRankCorrection.exists_lpNormOn_B_le`, `exists_B_net` : the finite-rank part.
* `FiniteRankCorrection.exists_wH_net` : `f ↦ H f` maps `L¹`-balls to totally bounded subsets of
  the slice space `C` (continuous kernel on compact sets).
* `FiniteRankCorrection.exists_lpNormOn_S1_le` : `‖S₁ f‖_{3/2} ≤ C ‖f‖_1`.
* `FiniteRankCorrection.exists_S1_net` : **compactness**: the images of `L¹`-balls are totally
  bounded in the chartwise `L^{3/2}` norm.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

/-- **Arzelà–Ascoli** as finite nets: a uniformly bounded equicontinuous family of bounded
continuous functions on a compact space is totally bounded. -/
theorem exists_bcf_net {α κ : Type*} [TopologicalSpace α] [CompactSpace α] (G : κ → α →ᵇ ℂ)
    {C : ℝ} (hb : ∀ k x, ‖G k x‖ ≤ C) (he : Equicontinuous fun k => (G k : α → ℂ)) {η : ℝ}
    (hη : 0 < η) : ∃ N : Finset (α →ᵇ ℂ), ∀ k, ∃ u ∈ N, ‖G k - u‖ < η := by
  set A : Set (α →ᵇ ℂ) := range G
  have hin : ∀ (u : α →ᵇ ℂ) (x : α), u ∈ A → u x ∈ closedBall (0 : ℂ) C := by
    rintro u x ⟨k, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    exact hb k x
  have heq : Equicontinuous ((↑) : A → α → ℂ) := by
    have h := he.comp (fun a : A => a.2.choose)
    convert h using 1
    funext a x
    simp only [Function.comp_apply]
    exact (DFunLike.congr_fun a.2.choose_spec x).symm
  have hcpt := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) C)
    (isCompact_closedBall _ _) A hin heq
  obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1 hcpt.totallyBounded η hη
  classical
  refine ⟨htf.toFinset, fun k => ?_⟩
  obtain ⟨u, hu, hku⟩ := mem_iUnion₂.1 (hcov (subset_closure ⟨k, rfl⟩))
  exact ⟨u, htf.mem_toFinset.2 hu, by rw [← dist_eq_norm]; exact mem_ball.1 hku⟩

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

/-! ### Norms of families bounded on the core slices -/

variable [T2Space Y]

omit [T2Space Y] in
theorem integrableOn_of_lpNormOn {f : ι → ℂ → ℂ} (hfin : F.lpNormOn X 1 f ≠ ⊤) (i : ι) :
    IntegrableOn (f i) (F.coreSlice X i) :=
  memLp_one_iff_integrable.1 (lt_of_le_of_lt (eLpNorm_le_lpNormOn X 1 f i) hfin.lt_top)

theorem integrable_indicator_of_ne_top (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hfin : F.lpNormOn X 1 f ≠ ⊤) (i : ι) : Integrable ((F.coreSlice X i).indicator (f i)) :=
  (integrable_indicator_iff (F.isCompact_coreSlice hX i).measurableSet).2
    (integrableOn_of_lpNormOn hfin i)

/-- The real `L¹` mass of a family on the core slices. -/
theorem sum_integral_le_of_lpNormOn (hX : IsCompact X) {f : ι → ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i, Measurable (f i)) (hfM : F.lpNormOn X 1 f ≤ ENNReal.ofReal M) :
    ∑ i, ∫ ζ, ‖(F.coreSlice X i).indicator (f i) ζ‖ ≤ M := by
  have hfin : F.lpNormOn X 1 f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfM
  have h : ∀ i, ∫ ζ, ‖(F.coreSlice X i).indicator (f i) ζ‖ =
      (eLpNorm (f i) 1 (volume.restrict (F.coreSlice X i))).toReal := by
    intro i
    rw [integral_norm_eq_lintegral_eNorm (integrable_indicator_of_ne_top hX hfin i).1,
      eLpNorm_one_eq_lintegral_eNorm (hf i).aestronglyMeasurable.restrict]
    simp only [eNorm_indicator_eq_indicator_eNorm]
    rw [lintegral_indicator (F.isCompact_coreSlice hX i).measurableSet]
  simp only [h]
  rw [← ENNReal.toReal_sum fun i _ =>
    ne_top_of_le_ne_top hfin (eLpNorm_le_lpNormOn X 1 f i)]
  exact ENNReal.toReal_le_of_le_ofReal hM hfM

/-- Families bounded and continuous on the core slices. -/
theorem lpNormOn_le_of_bound (hX : IsCompact X) (r : ℝ≥0∞) {a : ι → ℂ → ℂ}
    (ha : ∀ i, ContinuousOn (a i) (F.coreSlice X i)) {C : ℝ}
    (hC : ∀ i, ∀ z ∈ F.coreSlice X i, ‖a i z‖ ≤ C) :
    F.lpNormOn X r a ≤ (∑ i, volume (F.coreSlice X i) ^ r.toReal⁻¹) * ENNReal.ofReal C := by
  rw [lpNormOn, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs := (F.isCompact_coreSlice hX i).measurableSet
  refine (eLpNorm_le_of_ae_bound ((ha i).aestronglyMeasurable hs)
    ((ae_restrict_iff' hs).2 (Eventually.of_forall (hC i)))).trans ?_
  rw [Measure.restrict_apply_univ]

theorem sliceVol_ne_top (hX : IsCompact X) (r : ℝ≥0∞) :
    (∑ i, volume (F.coreSlice X i) ^ r.toReal⁻¹) ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg
    (inv_nonneg.2 ENNReal.toReal_nonneg) (F.isCompact_coreSlice hX i).measure_ne_top

omit [Fintype ι] [T2Space Y] in
theorem sliceExt_sub (u v : F.SliceSpace X) : sliceExt (u - v) = sliceExt u - sliceExt v := by
  funext i z
  by_cases h : z ∈ F.coreSlice X i
  · simp [sliceExt_of_mem _ h]
  · simp [sliceExt_of_notMem _ h]

theorem lpNormOn_sliceExt_le (hX : IsCompact X) (r : ℝ≥0∞) (u : F.SliceSpace X) :
    F.lpNormOn X r (sliceExt u) ≤
      (∑ i, volume (F.coreSlice X i) ^ r.toReal⁻¹) * ENNReal.ofReal ‖u‖ :=
  lpNormOn_le_of_bound hX r (continuousOn_sliceExt u) fun i z _ => norm_sliceExt_le u i z

theorem lpNormOn_ne_top_of_continuousOn (hX : IsCompact X) (r : ℝ≥0∞) {a : ι → ℂ → ℂ}
    (ha : ∀ i, ContinuousOn (a i) (F.coreSlice X i)) : F.lpNormOn X r a ≠ ⊤ := by
  have hb : ∀ i, ∃ C, ∀ z ∈ F.coreSlice X i, ‖a i z‖ ≤ C := fun i =>
    (F.isCompact_coreSlice hX i).exists_bound_of_continuousOn (ha i)
  choose C hC using hb
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (sliceVol_ne_top hX r) ENNReal.ofReal_ne_top)
    (lpNormOn_le_of_bound hX r ha (C := ∑ i, max (C i) 0) fun i z hz => ?_)
  exact (hC i z hz).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (C i) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ i)))

omit [Fintype ι] in
theorem integrable_mul_indicator_of_integrableOn (hX : IsCompact X) {u v : ℂ → ℂ} {i : ι}
    (hu : ContinuousOn u (F.coreSlice X i)) (hv : IntegrableOn v (F.coreSlice X i)) :
    Integrable fun ζ => u ζ * (F.coreSlice X i).indicator v ζ := by
  have h : (fun ζ => u ζ * (F.coreSlice X i).indicator v ζ) =
      (F.coreSlice X i).indicator fun ζ => u ζ * v ζ := by
    funext ζ
    by_cases hζ : ζ ∈ F.coreSlice X i <;> simp [hζ]
  rw [h, integrable_indicator_iff (F.isCompact_coreSlice hX i).measurableSet]
  exact hv.continuousOn_mul hu (F.isCompact_coreSlice hX i)

namespace ParametrixData

namespace FiniteRankCorrection

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {D : F.ParametrixData X}
  (R : D.FiniteRankCorrection)

/-! ### The finite-rank part -/

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem coe_B_eq (f : ι → ℂ → ℂ) :
    ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) =
      ∑ i, ∑ t, R.coeff f i t • ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) := by
  simp [B]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem exists_φ_bound (hX : IsCompact X) :
    ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ i t, ∀ ζ ∈ F.coreSlice X i, ‖(R.φ i t ζ : ℂ)‖ ≤ Mφ := by
  have h : ∀ i (t : R.T i), ∃ C, ∀ ζ ∈ F.coreSlice X i, ‖(R.φ i t ζ : ℂ)‖ ≤ C := fun i t =>
    (F.isCompact_coreSlice hX i).exists_bound_of_continuousOn
      (continuous_ofReal.comp (R.continuous_φ i t)).continuousOn
  choose C hC using h
  refine ⟨∑ i, ∑ t, max (C i t) 0, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
    le_max_right _ _, fun i t ζ hζ => (hC i t ζ hζ).trans ((le_max_left (C i t) 0).trans ?_)⟩
  refine (Finset.single_le_sum (f := fun t => max (C i t) 0) (fun _ _ => le_max_right _ _)
    (Finset.mem_univ t)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ t, max (C i t) 0)
    (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ i)

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem enorm_coeff_le (hX : IsCompact X) {Mφ : ℝ}
    (hMφ : ∀ i t, ∀ ζ ∈ F.coreSlice X i, ‖(R.φ i t ζ : ℂ)‖ ≤ Mφ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, Measurable (f i)) (i : ι) (t : R.T i) :
    ‖R.coeff f i t‖ₑ ≤ ENNReal.ofReal Mφ * F.lpNormOn X 1 f := by
  have hs := (F.isCompact_coreSlice hX i).measurableSet
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ ζ, ‖(R.φ i t ζ : ℂ) * (F.coreSlice X i).indicator (f i) ζ‖ₑ
      ≤ ∫⁻ ζ, (F.coreSlice X i).indicator (fun ζ => ENNReal.ofReal Mφ * ‖f i ζ‖ₑ) ζ := by
        refine lintegral_mono fun ζ => ?_
        by_cases hζ : ζ ∈ F.coreSlice X i
        · rw [indicator_of_mem hζ, indicator_of_mem hζ, eNorm_mul, ← ofReal_norm (R.φ i t ζ : ℂ)]
          gcongr
          exact hMφ i t ζ hζ
        · simp [indicator_of_notMem hζ]
    _ = ENNReal.ofReal Mφ * eLpNorm (f i) 1 (volume.restrict (F.coreSlice X i)) := by
        rw [lintegral_indicator hs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          eLpNorm_one_eq_lintegral_eNorm (hf i).aestronglyMeasurable.restrict]
    _ ≤ ENNReal.ofReal Mφ * F.lpNormOn X 1 f := by
        gcongr
        exact eLpNorm_le_lpNormOn X 1 f i

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem lpNormOn_v_ne_top (hX : IsCompact X) (r : ℝ≥0∞) (i : ι) (t : R.T i) :
    F.lpNormOn X r ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) ≠ ⊤ :=
  lpNormOn_ne_top_of_continuousOn hX r fun j =>
    ((R.v i t).2.2 j).continuousOn.mono (F.coreSlice_subset_target X j)

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **`B : L¹ → L^{3/2}` is bounded.** -/
theorem exists_lpNormOn_B_le (hX : IsCompact X) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) ≤
        C * F.lpNormOn X 1 f := by
  obtain ⟨Mφ, -, hMφ⟩ := R.exists_φ_bound hX
  refine ⟨∑ i, ∑ t, ENNReal.ofReal Mφ *
    F.lpNormOn X (3 / 2) ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ), ?_, fun f hf => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun t _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (R.lpNormOn_v_ne_top hX _ i t)
  rw [R.coe_B_eq, Finset.sum_mul]
  refine (lpNormOn_sum_le _ one_le_three_halves _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (lpNormOn_sum_le _ one_le_three_halves _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [lpNormOn_smul, mul_right_comm]
  gcongr
  exact R.enorm_coeff_le hX hMφ hf i t

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **`B` is compact (finite rank)**: images of `L¹`-balls are totally bounded. -/
theorem exists_B_net (hX : IsCompact X) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ι → ℂ → ℂ), ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, F.lpNormOn X (3 / 2)
          (((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) - g) ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨Mφ, hMφ0, hMφ⟩ := R.exists_φ_bound hX
  set vv : (i : ι) → R.T i → ι → ℂ → ℂ := fun i t => ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ)
  set V : ℝ := ∑ i, ∑ t, (F.lpNormOn X (3 / 2) (vv i t)).toReal with hV
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  set η : ℝ := δ / (V + 1) with hη
  have hη0 : 0 < η := by positivity
  set ρ : ℝ := Mφ * max M 0 with hρ
  obtain ⟨T, hTf, hTcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : ℂ) ρ).totallyBounded η hη0
  refine ⟨(Fintype.piFinset fun i => Fintype.piFinset fun _ : R.T i => hTf.toFinset).image
    (fun d => ∑ i, ∑ t, d i t • vv i t), fun f hf hfM => ?_⟩
  have hc : ∀ i (t : R.T i), ∃ d ∈ T, ‖R.coeff f i t - d‖ < η := by
    intro i t
    have hle : ‖R.coeff f i t‖ ≤ ρ := by
      have h := R.enorm_coeff_le hX hMφ hf i t
      have h2 : ENNReal.ofReal Mφ * F.lpNormOn X 1 f ≤ ENNReal.ofReal ρ := by
        rw [hρ, ENNReal.ofReal_mul hMφ0]
        gcongr
        exact hfM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      rw [← ofReal_norm] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans h2)
    obtain ⟨d, hd, hcd⟩ := mem_iUnion₂.1 (hTcov (mem_closedBall_zero_iff.2 hle))
    exact ⟨d, hd, by rw [← dist_eq_norm]; exact mem_ball.1 hcd⟩
  choose d hdT hd using hc
  refine ⟨∑ i, ∑ t, d i t • vv i t, Finset.mem_image.2 ⟨d, Fintype.mem_piFinset.2 fun i =>
    Fintype.mem_piFinset.2 fun t => hTf.mem_toFinset.2 (hdT i t), rfl⟩, ?_⟩
  have hdiff : ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) - ∑ i, ∑ t, d i t • vv i t =
      ∑ i, ∑ t, (R.coeff f i t - d i t) • vv i t := by
    rw [R.coe_B_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => (sub_smul _ _ _).symm
  rw [hdiff]
  calc F.lpNormOn X (3 / 2) (∑ i, ∑ t, (R.coeff f i t - d i t) • vv i t)
      ≤ ∑ i, ∑ t, ENNReal.ofReal η * F.lpNormOn X (3 / 2) (vv i t) := by
        refine (lpNormOn_sum_le _ one_le_three_halves _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (lpNormOn_sum_le _ one_le_three_halves _).trans (Finset.sum_le_sum fun t _ => ?_)
        rw [lpNormOn_smul]
        gcongr
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hd i t).le
    _ = ENNReal.ofReal (η * V) := by
        rw [ENNReal.ofReal_mul hη0.le, hV, ENNReal.ofReal_sum_of_nonneg
          (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg), Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [ENNReal.ofReal_toReal (R.lpNormOn_v_ne_top hX _ i t)]
    _ ≤ ENNReal.ofReal δ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-! ### The kernel part `H` on integrable data -/

/-- `H f` on the core slices, as an element of the slice space (junk `0` if not continuous). -/
def wH (hX : IsCompact X) (f : ι → ℂ → ℂ) : F.SliceSpace X :=
  sliceRestr' F hX (F.kernelOp X R.corrKernel f)

theorem continuousOn_kernelOp_corr_of_ne_top (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hfin : F.lpNormOn X 1 f ≠ ⊤) (j : ι) :
    ContinuousOn (F.kernelOp X R.corrKernel f j) (F.coreSlice X j) :=
  (continuousOn_kernelOp (F.chart j).open_target (fun i => R.continuousOn_corrKernel i j)
    (fun i => integrable_indicator_of_ne_top hX hfin i)).mono (F.coreSlice_subset_target X j)

theorem wH_apply (hX : IsCompact X) {f : ι → ℂ → ℂ} (hfin : F.lpNormOn X 1 f ≠ ⊤) (j : ι)
    (z : F.coreSlice X j) : R.wH hX f j z = F.kernelOp X R.corrKernel f j z := by
  rw [wH, sliceRestr'_eq hX (R.continuousOn_kernelOp_corr_of_ne_top hX hfin), sliceRestr_apply]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem norm_kernelOp_corr_le (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hfin : F.lpNormOn X 1 f ≠ ⊤) {j : ι} {z : ℂ} (hz : z ∈ F.coreSlice X j) :
    ‖F.kernelOp X R.corrKernel f j z‖ ≤
      max R.M 0 * ∑ i, ∫ ζ, ‖(F.coreSlice X i).indicator (f i) ζ‖ := by
  simp only [kernelOp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_of_ne_top hX hfin i).norm.const_mul _)
    (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ F.coreSlice X i
  · rw [norm_mul]
    gcongr
    exact (R.bound i j z hz ζ hζ).trans (le_max_left _ _)
  · simp [indicator_of_notMem hζ]

/-- Uniform modulus of continuity of `H f` on the core slices. -/
theorem exists_modulus_kernelOp_corr (hX : IsCompact X) {δ : ℝ} (hδ : 0 < δ) (j : ι) :
    ∃ η > 0, ∀ f : ι → ℂ → ℂ, F.lpNormOn X 1 f ≠ ⊤ → ∀ z ∈ F.coreSlice X j,
      ∀ z' ∈ F.coreSlice X j, dist z z' < η →
        ‖F.kernelOp X R.corrKernel f j z - F.kernelOp X R.corrKernel f j z'‖ ≤
          δ * ∑ i, ∫ ζ, ‖(F.coreSlice X i).indicator (f i) ζ‖ := by
  have hev : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ F.coreSlice X j, ∀ z' ∈ F.coreSlice X j,
      ∀ ζ ∈ F.coreSlice X i, dist z z' < r →
        ‖R.corrKernel i j z ζ - R.corrKernel i j z' ζ‖ < δ := by
    intro i
    have huc := ((F.isCompact_coreSlice hX j).prod (F.isCompact_coreSlice hX i)).uniformContinuousOn_of_continuous
      ((R.continuousOn_corrKernel i j).mono
        (prod_mono (F.coreSlice_subset_target X j) (subset_univ _)))
    obtain ⟨r0, hr0, hr⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
    filter_upwards [Ioo_mem_nhdsGT hr0] with r hr' z hz z' hz' ζ hζ hd
    have h := hr (z, ζ) ⟨hz, hζ⟩ (z', ζ) ⟨hz', hζ⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hd.trans hr'.2)
    rwa [dist_eq_norm] at h
  obtain ⟨η, hη, hη0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  refine ⟨η, hη0, fun f hfin z hz z' hz' hd => ?_⟩
  have hint : ∀ i w, Integrable fun ζ => R.corrKernel i j w ζ * (F.coreSlice X i).indicator (f i) ζ :=
    fun i w => integrable_mul_indicator_of_integrableOn hX
      (R.continuous_corrKernel_right i j w).continuousOn (integrableOn_of_lpNormOn hfin i)
  simp only [kernelOp, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← integral_sub (hint i z) (hint i z'), ← integral_const_mul]
  refine norm_integral_le_of_norm_le
    ((integrable_indicator_of_ne_top hX hfin i).norm.const_mul _)
    (Eventually.of_forall fun ζ => ?_)
  by_cases hζ : ζ ∈ F.coreSlice X i
  · rw [← sub_mul, norm_mul]
    gcongr
    exact (hη i z hz z' hz' ζ hζ hd).le
  · simp [indicator_of_notMem hζ]

/-- **`H : L¹ → C` is compact**: images of `L¹`-balls are totally bounded in the slice space. -/
theorem exists_wH_net (hX : IsCompact X) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : Finset (F.SliceSpace X), ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X 1 f ≤ ENNReal.ofReal M → ∃ w ∈ N, ‖R.wH hX f - w‖ < η := by
  classical
  set κ := {f : ι → ℂ → ℂ // (∀ i, Measurable (f i)) ∧ F.lpNormOn X 1 f ≤ ENNReal.ofReal M}
  have hfin : ∀ f : κ, F.lpNormOn X 1 f.1 ≠ ⊤ := fun f =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top f.2.2
  have hmass : ∀ f : κ, ∑ i, ∫ ζ, ‖(F.coreSlice X i).indicator (f.1 i) ζ‖ ≤ max M 0 := fun f =>
    sum_integral_le_of_lpNormOn hX (le_max_right _ _) f.2.1
      (f.2.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hnet : ∀ j, ∃ N : Finset (F.coreSlice X j →ᵇ ℂ), ∀ f : κ, ∃ u ∈ N,
      ‖R.wH hX f.1 j - u‖ < η := by
    intro j
    have : CompactSpace (F.coreSlice X j) :=
      isCompact_iff_compactSpace.1 (F.isCompact_coreSlice hX j)
    refine exists_bcf_net (fun f : κ => R.wH hX f.1 j) (C := max R.M 0 * max M 0)
      (fun f z => ?_) ?_ hη
    · rw [R.wH_apply hX (hfin f)]
      exact (R.norm_kernelOp_corr_le hX (hfin f) z.2).trans
        (mul_le_mul_of_nonneg_left (hmass f) (le_max_right _ _))
    · refine (Metric.uniformEquicontinuous_iff.2 fun ε hε => ?_).equicontinuous
      obtain ⟨r, hr, hmod⟩ := R.exists_modulus_kernelOp_corr hX
        (δ := ε / 2 / (max M 0 + 1)) (by positivity) j
      refine ⟨r, hr, fun z z' hd f => ?_⟩
      rw [dist_eq_norm, R.wH_apply hX (hfin f), R.wH_apply hX (hfin f)]
      refine lt_of_le_of_lt (hmod f.1 (hfin f) z z.2 z' z'.2 hd) ?_
      have h1 := hmass f
      have hM0 : 0 ≤ max M 0 := le_max_right _ _
      calc ε / 2 / (max M 0 + 1) * ∑ i, ∫ ζ, ‖(F.coreSlice X i).indicator (f.1 i) ζ‖
          ≤ ε / 2 / (max M 0 + 1) * max M 0 := by gcongr
        _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  choose N hN using hnet
  refine ⟨Fintype.piFinset N, fun f hf hfM => ?_⟩
  have hu : ∀ j, ∃ u ∈ N j, ‖R.wH hX f j - u‖ < η := fun j => hN j ⟨f, hf, hfM⟩
  choose u huN hu using hu
  exact ⟨u, Fintype.mem_piFinset.2 huN, (pi_norm_lt_iff hη).2 hu⟩

theorem norm_wH_le (hX : IsCompact X) {f : ι → ℂ → ℂ} (hf : ∀ i, Measurable (f i))
    (hfin : F.lpNormOn X 1 f ≠ ⊤) :
    ‖R.wH hX f‖ ≤ max R.M 0 * (F.lpNormOn X 1 f).toReal := by
  have hmass := sum_integral_le_of_lpNormOn hX ENNReal.toReal_nonneg hf
    (le_of_eq (ENNReal.ofReal_toReal hfin).symm)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
  rw [R.wH_apply hX hfin]
  exact (R.norm_kernelOp_corr_le hX hfin z.2).trans
    (mul_le_mul_of_nonneg_left hmass (le_max_right _ _))

/-! ### `S₁` -/

/-- `(P - B)` applied to the extension by zero of a slice-space element. -/
def PsiT (u : F.SliceSpace X) : ι → ℂ → ℂ :=
  D.P (sliceExt u) - ((R.B (sliceExt u) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ)

theorem S1_eq (hX : IsCompact X) (f : ι → ℂ → ℂ) :
    R.S1 hX f = D.P f - ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) -
      R.PsiT (R.resolvent hX (R.wH hX f)) :=
  rfl

theorem PsiT_sub (hX : IsCompact X) (u v : F.SliceSpace X) :
    R.PsiT u - R.PsiT v = R.PsiT (u - v) := by
  simp only [PsiT, sliceExt_sub, D.P_sub hX (continuousOn_sliceExt u) (continuousOn_sliceExt v),
    R.B_sub hX (continuousOn_sliceExt u) (continuousOn_sliceExt v), Submodule.coe_sub]
  abel

theorem exists_lpNormOn_PsiT_le (hX : IsCompact X) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ u : F.SliceSpace X,
      F.lpNormOn X (3 / 2) (R.PsiT u) ≤ L * ENNReal.ofReal ‖u‖ := by
  obtain ⟨CP, hCP, hP⟩ := D.exists_lpNormOn_P_le hX
  obtain ⟨CB, hCB, hB⟩ := R.exists_lpNormOn_B_le hX
  set V := ∑ i, volume (F.coreSlice X i) ^ (1 : ℝ≥0∞).toReal⁻¹
  refine ⟨(CP + CB) * V, ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨hCP, hCB⟩)
    (sliceVol_ne_top hX 1), fun u => ?_⟩
  have hm : ∀ i, Measurable (sliceExt u i) := measurable_sliceExt hX u
  refine (lpNormOn_sub_le one_le_three_halves _ _).trans ?_
  calc F.lpNormOn X (3 / 2) (D.P (sliceExt u)) +
        F.lpNormOn X (3 / 2) ((R.B (sliceExt u) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ)
      ≤ CP * F.lpNormOn X 1 (sliceExt u) + CB * F.lpNormOn X 1 (sliceExt u) :=
        add_le_add (hP _ hm) (hB _ hm)
    _ = (CP + CB) * F.lpNormOn X 1 (sliceExt u) := (add_mul _ _ _).symm
    _ ≤ (CP + CB) * (V * ENNReal.ofReal ‖u‖) := by
        gcongr
        exact lpNormOn_sliceExt_le hX 1 u
    _ = (CP + CB) * V * ENNReal.ofReal ‖u‖ := (mul_assoc _ _ _).symm

/-- **`S : L¹ → L^{3/2}` is bounded** (in the extended form `S₁`). -/
theorem exists_lpNormOn_S1_le (hX : IsCompact X) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) (R.S1 hX f) ≤ C * F.lpNormOn X 1 f := by
  obtain ⟨CP, hCP, hP⟩ := D.exists_lpNormOn_P_le hX
  obtain ⟨CB, hCB, hB⟩ := R.exists_lpNormOn_B_le hX
  obtain ⟨L, hL, hPsi⟩ := R.exists_lpNormOn_PsiT_le hX
  set c : ℝ := ‖R.resolvent hX‖ * max R.M 0
  refine ⟨CP + CB + L * ENNReal.ofReal c + 1, by simp [hCP, hCB, hL, ENNReal.mul_eq_top],
    fun f hf => ?_⟩
  by_cases hfin : F.lpNormOn X 1 f = ⊤
  · rw [hfin, ENNReal.mul_top (by simp)]
    exact le_top
  rw [S1_eq]
  refine (lpNormOn_sub_le one_le_three_halves _ _).trans ?_
  refine (add_le_add (lpNormOn_sub_le one_le_three_halves _ _) (hPsi _)).trans ?_
  have hres : ‖R.resolvent hX (R.wH hX f)‖ ≤ c * (F.lpNormOn X 1 f).toReal := by
    refine ((R.resolvent hX).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (R.norm_wH_le hX hf hfin) (norm_nonneg _)
  calc F.lpNormOn X (3 / 2) (D.P f) +
        F.lpNormOn X (3 / 2) ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) +
        L * ENNReal.ofReal ‖R.resolvent hX (R.wH hX f)‖
      ≤ CP * F.lpNormOn X 1 f + CB * F.lpNormOn X 1 f +
          L * (ENNReal.ofReal c * F.lpNormOn X 1 f) := by
        gcongr
        · exact hP f hf
        · exact hB f hf
        · refine (ENNReal.ofReal_le_ofReal hres).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]
    _ ≤ (CP + CB + L * ENNReal.ofReal c + 1) * F.lpNormOn X 1 f := by
        rw [add_mul, add_mul, add_mul, mul_assoc]
        exact le_add_right le_rfl

/-- **`S : L¹ → L^{3/2}` is compact** (in the extended form `S₁`): the images of `L¹`-balls are
totally bounded for the chartwise `L^{3/2}` norm. -/
theorem exists_S1_net (hX : IsCompact X) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ι → ℂ → ℂ), ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, F.lpNormOn X (3 / 2) (R.S1 hX f - g) ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨NP, hNP⟩ := D.exists_P_net hX M (δ := δ / 3) (by positivity)
  obtain ⟨NB, hNB⟩ := R.exists_B_net hX M (δ := δ / 3) (by positivity)
  obtain ⟨L, hL, hPsi⟩ := R.exists_lpNormOn_PsiT_le hX
  set ρ : ℝ := ‖R.resolvent hX‖
  set η : ℝ := δ / 3 / ((L.toReal + 1) * (ρ + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨NW, hNW⟩ := R.exists_wH_net hX M hη0
  refine ⟨((NP ×ˢ NB) ×ˢ NW).image fun x => x.1.1 - x.1.2 - R.PsiT (R.resolvent hX x.2),
    fun f hf hfM => ?_⟩
  obtain ⟨a, haN, ha⟩ := hNP f hf hfM
  obtain ⟨b, hbN, hb⟩ := hNB f hf hfM
  obtain ⟨w, hwN, hw⟩ := hNW f hf hfM
  refine ⟨a - b - R.PsiT (R.resolvent hX w), Finset.mem_image.2
    ⟨((a, b), w), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨haN, hbN⟩, hwN⟩, rfl⟩, ?_⟩
  have hdiff : R.S1 hX f - (a - b - R.PsiT (R.resolvent hX w)) =
      (D.P f - a) - (((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) - b) -
        R.PsiT (R.resolvent hX (R.wH hX f - w)) := by
    rw [S1_eq, map_sub, ← R.PsiT_sub hX]
    abel
  rw [hdiff]
  have hres : ‖R.resolvent hX (R.wH hX f - w)‖ ≤ ρ * η :=
    ((R.resolvent hX).le_opNorm _).trans (mul_le_mul_of_nonneg_left hw.le (norm_nonneg _))
  have h3 : F.lpNormOn X (3 / 2) (R.PsiT (R.resolvent hX (R.wH hX f - w))) ≤
      ENNReal.ofReal (δ / 3) := by
    refine (hPsi _).trans ?_
    rw [← ENNReal.ofReal_toReal hL, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have hL0 : 0 ≤ L.toReal := ENNReal.toReal_nonneg
    have hρ0 : 0 ≤ ρ := norm_nonneg _
    calc L.toReal * ‖R.resolvent hX (R.wH hX f - w)‖ ≤ L.toReal * (ρ * η) :=
          mul_le_mul_of_nonneg_left hres hL0
      _ ≤ (L.toReal + 1) * (ρ + 1) * η := by
          have : L.toReal * (ρ * η) ≤ (L.toReal + 1) * ((ρ + 1) * η) := by
            gcongr <;> linarith
          linarith [this, show (L.toReal + 1) * ((ρ + 1) * η) = (L.toReal + 1) * (ρ + 1) * η by ring]
      _ = δ / 3 := by
          rw [hη]
          field_simp
  calc F.lpNormOn X (3 / 2) ((D.P f - a) - (((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) - b) -
        R.PsiT (R.resolvent hX (R.wH hX f - w)))
      ≤ F.lpNormOn X (3 / 2) (D.P f - a) +
          F.lpNormOn X (3 / 2) (((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) - b) +
          F.lpNormOn X (3 / 2) (R.PsiT (R.resolvent hX (R.wH hX f - w))) :=
        (lpNormOn_sub_le one_le_three_halves _ _).trans
          (add_le_add (lpNormOn_sub_le one_le_three_halves _ _) le_rfl)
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

#print axioms PLaplaceGenus.exists_bcf_net
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_lpNormOn_B_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_B_net
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_wH_net
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_lpNormOn_S1_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_S1_net
