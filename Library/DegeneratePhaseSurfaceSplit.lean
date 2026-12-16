import DegeneratePhaseSurfaceBridge
import ExponentialSolutionsEquation

/-!
# Lemma 12, surface part: the inner/outer split from chartwise integration by parts

The global operators act on arbitrary coefficient families and only see the core slices, so the
cutoff `χ` and the form `v = χ f/(k ∂Φ)` of the proof of Lemma 12 may be chosen **chart by chart**
(no compatibility between charts is needed: the left estimate applies to any family `b` smooth on
the chart targets and vanishing near chart points over the complement of `X`).

* `HolChartFamily.ChartIBPSplit` : the chartwise planar input. In every chart `i`, for every
  `A ≥ 1` and `|k|` large, the datum `f i` splits on the core slice as `g + (f i - g)` with
  - `g` measurable and bounded (the outer part `χ f`),
  - `v` smooth on the chart target, vanishing near chart points over the complement of `X`,
  - **(ibp)** `E_k g = ∂(E_k v) - E_k ∂v` on the core slice,
  - `‖v‖_{3/2} ≤ K₁ |k|⁻¹ R^{7/3-D}`, `‖∂v‖_1 ≤ K₂ |k|⁻¹ R^{2-D}` and the inner bound
    `‖f i - g‖_1 ≤ c₀ R²` on the core slice, `R = A δ`, `δ = |k|^{-1/D}`.
  This is exactly the output of the planar construction of the proof (cutoff at radius `R`
  around the finitely many critical points in the chart, `v = g/(k Φ_i')`, polar integration:
  `DegeneratePhase.outer_ibp_estimates`, `DegeneratePhase.inner_eLpNorm_one_le` for one critical
  point at the origin).
* `FiniteRankCorrectionDel.S1_congr` : `T₁` only sees the core slices.
* `FiniteRankCorrectionDel.exists_split_of_chartIBPSplit` : the decomposition
  `δ^{-2} T₁ (E_k f) = T₁ (h k) + b k` with `‖h k‖_1 ≤ c A²`,
  `‖b k‖_{3/2} ≤ C (δ^{1/3} A^{7/3-D} + A^{2-D})`, i.e. the hypothesis of
  `finNets_degenerate_phaseMul`, from the left estimate and `T₁ : L¹ → L^{3/2}`.
* `FiniteRankCorrectionDel.finNets_of_chartIBPSplit` : **(precompact)** on the surface.
* `ParametrixData.tendsto_lpNormOn_remainder_div_sq_of_chartIBPSplit` : **interior conclusion of
  Lemma 12**, `‖r_k‖_{L¹} = o(δ²)` for the Lemma 6 fixed points, from `ChartIBPSplit`.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

open DegeneratePhase

variable (F X) in
/-- **The chartwise planar integration-by-parts input of Lemma 12** (see the module docstring). -/
def ChartIBPSplit (Φ : Y → ℂ) (f : ι → ℂ → ℂ) (D c₀ K₁ K₂ : ℝ) : Prop :=
  ∀ i : ι, ∀ A : ℝ, 1 ≤ A → ∃ tA : ℝ, ∀ k : ℂ, tA ≤ ‖k‖ → ∃ g v : ℂ → ℂ,
    Measurable g ∧ (∃ C, ∀ z, ‖g z‖ ≤ C) ∧
    ContDiffOn ℝ ∞ v (F.chart i).target ∧
    (∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → v =ᶠ[𝓝 z] 0) ∧
    (∀ z ∈ F.coreSlice X i, F.phaseFactor Φ k i z * g z =
      dz (fun w => F.phaseFactor Φ k i w * v w) z - F.phaseFactor Φ k i z * dz v z) ∧
    eLpNorm v (3 / 2) (volume.restrict (F.coreSlice X i)) ≤
      ENNReal.ofReal (K₁ * ‖k‖⁻¹ * (A * ‖k‖ ^ (-1 / D)) ^ (7 / 3 - D)) ∧
    eLpNorm (dz v) 1 (volume.restrict (F.coreSlice X i)) ≤
      ENNReal.ofReal (K₂ * ‖k‖⁻¹ * (A * ‖k‖ ^ (-1 / D)) ^ (2 - D)) ∧
    eLpNorm (fun z => f i z - g z) 1 (volume.restrict (F.coreSlice X i)) ≤
      ENNReal.ofReal (c₀ * (A * ‖k‖ ^ (-1 / D)) ^ 2)

/-- Restriction to the core slices (extension by zero). -/
def coreInd (F : HolChartFamily Y ι) (X : Set Y) (a : ι → ℂ → ℂ) : ι → ℂ → ℂ := fun i =>
  (F.coreSlice X i).indicator (a i)

omit [Fintype ι] in
theorem coreInd_apply_of_mem (a : ι → ℂ → ℂ) {i : ι} {z : ℂ} (hz : z ∈ F.coreSlice X i) :
    F.coreInd X a i z = a i z := indicator_of_mem hz _

omit [Fintype ι] in
theorem bddData_coreInd [T2Space Y] (hX : IsCompact X) {a : ι → ℂ → ℂ}
    (ha : ∀ i, ContinuousOn (a i) (F.coreSlice X i)) : F.BddData X (F.coreInd X a) := by
  classical
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h : F.coreInd X a i = (F.coreSlice X i).piecewise (a i) 0 := by
      funext z
      by_cases hz : z ∈ F.coreSlice X i <;> simp [coreInd, hz]
    rw [h]
    exact (ha i).measurable_piecewise continuousOn_const
      (F.isCompact_coreSlice hX i).measurableSet
  · obtain ⟨C, hC⟩ := (F.isCompact_coreSlice hX i).exists_bound_of_continuousOn (ha i)
    exact ⟨C, fun z hz => by rw [coreInd_apply_of_mem a hz]; exact hC z hz⟩

/-- Sum of chartwise bounds. -/
theorem lpNormOn_le_of_forall (r : ℝ≥0∞) {a : ι → ℂ → ℂ} {K : ℝ}
    (h : ∀ i, eLpNorm (a i) r (volume.restrict (F.coreSlice X i)) ≤ ENNReal.ofReal K) :
    F.lpNormOn X r a ≤ ENNReal.ofReal (Fintype.card ι * K) :=
  calc F.lpNormOn X r a ≤ ∑ _i : ι, ENNReal.ofReal K := Finset.sum_le_sum fun i _ => h i
    _ = ENNReal.ofReal (Fintype.card ι * K) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]

theorem lpNormOn_mono_of_le [T2Space Y] (hX : IsCompact X) (r : ℝ≥0∞) {a b : ι → ℂ → ℂ}
    (ha : ∀ i, AEStronglyMeasurable (a i) (volume.restrict (F.coreSlice X i)))
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, ‖a i z‖ ≤ ‖b i z‖) : F.lpNormOn X r a ≤ F.lpNormOn X r b :=
  Finset.sum_le_sum fun i _ => eLpNorm_mono_ae (ha i)
    (ae_restrict_of_forall_mem (F.isCompact_coreSlice hX i).measurableSet (h i))

theorem enorm_normalization {D : ℝ} (k : ℂ) :
    ‖normalization D k‖ₑ = ENNReal.ofReal ((‖k‖ ^ (-1 / D)) ^ (-2 : ℝ)) := by
  rw [normalization, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg (Real.rpow_nonneg (norm_nonneg _) _) _)]

theorem rpow_neg_two_mul_sq {δ A : ℝ} (hδ : 0 < δ) : δ ^ (-2 : ℝ) * (A * δ) ^ 2 = A ^ 2 := by
  rw [Real.rpow_neg hδ.le, Real.rpow_two, mul_pow]
  field_simp

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

namespace FiniteRankCorrectionDel

variable {D : F.ParametrixData X} (R : D.FiniteRankCorrectionDel)

/-- `T₁` only sees the core slices. -/
theorem S1_congr (hX : IsCompact X) {f f' : ι → ℂ → ℂ}
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, f i z = f' i z) : R.S1 hX f = R.S1 hX f' := by
  simp only [S1, resH, D.Q_congr h, R.B_congr h, kernelOp_congr h]

/-- **The inner/outer split on the surface.** From the chartwise planar input `ChartIBPSplit`
(constants `c₀, K₁, K₂`), the left estimate and `T₁ : L¹ → L^{3/2}`:
`δ^{-2} T₁ (E_k f) = T₁ (h k) + b k` with `h k` measurable, `‖h k‖_1 ≤ |ι| c₀ A²` and
`‖b k‖_{3/2} ≤ C (δ^{1/3} A^{7/3-D} + A^{2-D})`. -/
theorem exists_split_of_chartIBPSplit (hX : IsCompact X) (hR : R.SmoothWeights) {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) {f : ι → ℂ → ℂ} (hf : F.BddData X f) {Dg c₀ K₁ K₂ : ℝ}
    (hD : 2 < Dg) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hsplit : F.ChartIBPSplit X Φ f Dg c₀ K₁ K₂) :
    ∃ C : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ tA : ℝ, ∃ h b : ℂ → ι → ℂ → ℂ, ∀ k : ℂ, tA ≤ ‖k‖ →
      normalization Dg k • R.S1 hX (F.phaseMul X Φ k f) = R.S1 hX (h k) + b k ∧
      (∀ i, Measurable (h k i)) ∧
      F.lpNormOn X 1 (h k) ≤ ENNReal.ofReal (Fintype.card ι * c₀ * A ^ 2) ∧
      F.lpNormOn X (3 / 2) (b k) ≤ ENNReal.ofReal
        (C * ((‖k‖ ^ (-1 / Dg)) ^ (1 / 3 : ℝ) * A ^ (7 / 3 - Dg) + A ^ (2 - Dg))) := by
  obtain ⟨CL, hCL, hleft⟩ := R.exists_lpNormOn_S_dz_le hX hR
  obtain ⟨CT, hCT, hT⟩ := R.exists_lpNormOn_S1_le hX
  set Vr := (F.volConst X).toReal with hVr
  set CLr := CL.toReal
  set CTr := CT.toReal
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hVr0 : 0 ≤ Vr := ENNReal.toReal_nonneg
  have hCLr : 0 ≤ CLr := ENNReal.toReal_nonneg
  have hCTr : 0 ≤ CTr := ENNReal.toReal_nonneg
  have hΦc : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i) := hΦ.continuousOn
  refine ⟨CLr * (1 + Vr) * (n * K₁) + CTr * (n * K₂), fun A hA => ?_⟩
  have hex := fun i => hsplit i A hA
  choose tAi htAi using hex
  choose! g v hg using htAi
  set T : ℝ := 1 + ∑ i, |tAi i|
  have hTi : ∀ i, tAi i ≤ T := fun i =>
    (le_abs_self _).trans (le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun i => |tAi i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have hT1 : 1 ≤ T := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨T, fun k => normalization Dg k • F.phaseMul X Φ k (f - fun i => g i k),
    fun k => normalization Dg k • (R.S hX (fun i => dz (fun w => F.phaseFactor Φ k i w * v i k w)) -
      R.S1 hX (F.coreInd X fun i z => F.phaseFactor Φ k i z * dz (v i k) z)), fun k hk => ?_⟩
  have H := fun i => hg i k ((hTi i).trans hk)
  have hk0 : 0 < ‖k‖ := lt_of_lt_of_le one_pos (hT1.trans hk)
  set δ : ℝ := ‖k‖ ^ (-1 / Dg)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hk0 _
  have hδm2 : 0 ≤ δ ^ (-2 : ℝ) := Real.rpow_nonneg hδ.le _
  set G : ι → ℂ → ℂ := fun i => g i k
  set V : ι → ℂ → ℂ := fun i => v i k
  set bF : ι → ℂ → ℂ := fun i w => F.phaseFactor Φ k i w * V i w
  have hG : F.BddData X G := ⟨fun i => (H i).1, fun i => by
    obtain ⟨C, hC⟩ := (H i).2.1
    exact ⟨C, fun z _ => hC z⟩⟩
  have hbS : ∀ i, ContDiffOn ℝ ∞ (bF i) (F.chart i).target := fun i =>
    (hΦ.contDiffOn_phaseFactor k i).mul (H i).2.2.1
  have hbV : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → bF i =ᶠ[𝓝 z] 0 :=
    fun i z hz hzX => ((H i).2.2.2.1 z hz hzX).mono fun w hw => by
      simp only [bF, V, Pi.zero_apply]
      rw [hw, Pi.zero_apply, mul_zero]
  have hdzb : ∀ i, ContinuousOn (dz (bF i)) (F.coreSlice X i) := fun i =>
    (contDiffOn_dz (hbS i) (F.chart i).open_target).continuousOn.mono
      (F.coreSlice_subset_target X i)
  have hdzv : ∀ i, ContinuousOn (dz (V i)) (F.coreSlice X i) := fun i =>
    (contDiffOn_dz (H i).2.2.1 (F.chart i).open_target).continuousOn.mono
      (F.coreSlice_subset_target X i)
  have hG2c : ∀ i, ContinuousOn (fun z => F.phaseFactor Φ k i z * dz (V i) z)
      (F.coreSlice X i) := fun i => (continuousOn_phaseFactor (hΦc i) k).mul (hdzv i)
  set G2 := F.coreInd X fun i z => F.phaseFactor Φ k i z * dz (V i) z
  have hG2 : F.BddData X G2 := bddData_coreInd hX hG2c
  have hdb : F.BddData X (F.coreInd X fun i => dz (bF i)) := bddData_coreInd hX hdzb
  -- the identity
  have e1 : F.phaseMul X Φ k f = F.phaseMul X Φ k (f - G) + F.phaseMul X Φ k G := by
    funext i z
    by_cases hz : z ∈ F.coreSlice X i
    · simp only [phaseMul, Pi.add_apply, Pi.sub_apply, indicator_of_mem hz]
      ring
    · simp [phaseMul, hz]
  have e2 : R.S1 hX (F.phaseMul X Φ k G) =
      R.S1 hX (F.coreInd X (fun i => dz (bF i)) - G2) := by
    refine R.S1_congr hX fun i z hz => ?_
    simp only [phaseMul, indicator_of_mem hz, Pi.sub_apply, G2, coreInd_apply_of_mem _ hz]
    exact (H i).2.2.2.2.1 z hz
  have e3 : R.S1 hX (F.coreInd X fun i => dz (bF i)) = R.S hX fun i => dz (bF i) :=
    (R.S1_congr hX fun i z hz => coreInd_apply_of_mem _ hz).trans (R.S_eq_S1 hX hdzb).symm
  refine ⟨?_, fun i => ?_, ?_, ?_⟩
  · rw [R.S1_smul, e1, R.S1_add hX ((hf.sub hG).phaseMul hX hΦc k) (hG.phaseMul hX hΦc k), e2,
      R.S1_sub hX hdb hG2, e3, smul_add]
  · exact (measurable_phaseMul hX hΦc k (hf.sub hG).1 i).const_smul (normalization Dg k)
  · rw [lpNormOn_smul, enorm_normalization]
    calc ENNReal.ofReal (δ ^ (-2 : ℝ)) * F.lpNormOn X 1 (F.phaseMul X Φ k (f - G))
        ≤ ENNReal.ofReal (δ ^ (-2 : ℝ)) * F.lpNormOn X 1 (f - G) := by
          gcongr
          exact lpNormOn_mono_of_le hX 1
            (fun i => (measurable_phaseMul hX hΦc k (hf.sub hG).1 i).aestronglyMeasurable)
            fun i z _ => norm_phaseMul_le Φ k _ i z
      _ ≤ ENNReal.ofReal (δ ^ (-2 : ℝ)) * ENNReal.ofReal (n * (c₀ * (A * δ) ^ 2)) := by
          gcongr
          exact lpNormOn_le_of_forall 1 fun i => (H i).2.2.2.2.2.2.2
      _ = ENNReal.ofReal (n * c₀ * A ^ 2) := by
          rw [← ENNReal.ofReal_mul hδm2]
          congr 1
          rw [show δ ^ (-2 : ℝ) * (n * (c₀ * (A * δ) ^ 2)) =
            n * c₀ * (δ ^ (-2 : ℝ) * (A * δ) ^ 2) by ring, rpow_neg_two_mul_sq hδ]
  · set X1 : ℝ := n * (K₁ * ‖k‖⁻¹ * (A * δ) ^ (7 / 3 - Dg))
    set X2 : ℝ := n * (K₂ * ‖k‖⁻¹ * (A * δ) ^ (2 - Dg))
    have hAδ : 0 < A * δ := mul_pos (lt_of_lt_of_le one_pos hA) hδ
    have hX1 : 0 ≤ X1 := by positivity
    have hX2 : 0 ≤ X2 := by positivity
    have hv32 : F.lpNormOn X (3 / 2) V ≤ ENNReal.ofReal X1 :=
      lpNormOn_le_of_forall _ fun i => (H i).2.2.2.2.2.1
    have hv1 : F.lpNormOn X 1 V ≤ ENNReal.ofReal (Vr * X1) := by
      refine (lpNormOn_one_le V).trans ?_
      rw [ENNReal.ofReal_mul hVr0, hVr, ENNReal.ofReal_toReal (volConst_ne_top hX)]
      gcongr
    have hdv : F.lpNormOn X 1 (fun i => dz (V i)) ≤ ENNReal.ofReal X2 :=
      lpNormOn_le_of_forall _ fun i => (H i).2.2.2.2.2.2.1
    have hbr : ∀ r, F.lpNormOn X r bF ≤ F.lpNormOn X r V := fun r =>
      lpNormOn_mono_of_le hX r (fun i => ((hbS i).continuousOn.mono
        (F.coreSlice_subset_target X i)).aestronglyMeasurable
          (F.isCompact_coreSlice hX i).measurableSet)
        fun i z _ => by simp only [bF, norm_mul, norm_phaseFactor, one_mul, le_refl]
    have hG2le : F.lpNormOn X 1 G2 ≤ F.lpNormOn X 1 (fun i => dz (V i)) :=
      lpNormOn_mono_of_le hX 1 (fun i => (hG2.1 i).aestronglyMeasurable) fun i z hz => by
        simp only [G2]
        rw [coreInd_apply_of_mem _ hz, norm_mul, norm_phaseFactor, one_mul]
    rw [lpNormOn_smul, enorm_normalization]
    calc ENNReal.ofReal (δ ^ (-2 : ℝ)) *
          F.lpNormOn X (3 / 2) (R.S hX (fun i => dz (bF i)) - R.S1 hX G2)
        ≤ ENNReal.ofReal (δ ^ (-2 : ℝ)) * (F.lpNormOn X (3 / 2) (R.S hX fun i => dz (bF i)) +
            F.lpNormOn X (3 / 2) (R.S1 hX G2)) := by
          gcongr
          exact lpNormOn_sub_le one_le_three_halves _ _
      _ ≤ ENNReal.ofReal (δ ^ (-2 : ℝ)) * (CL * (F.lpNormOn X (3 / 2) bF + F.lpNormOn X 1 bF) +
            CT * F.lpNormOn X 1 G2) := by
          gcongr
          · exact hleft bF hbS hbV
          · exact hT G2 hG2.1
      _ ≤ ENNReal.ofReal (δ ^ (-2 : ℝ)) * (ENNReal.ofReal CLr *
            (ENNReal.ofReal X1 + ENNReal.ofReal (Vr * X1)) + ENNReal.ofReal CTr *
              ENNReal.ofReal X2) := by
          rw [ENNReal.ofReal_toReal hCL, ENNReal.ofReal_toReal hCT]
          gcongr
          · exact (hbr _).trans hv32
          · exact (hbr _).trans hv1
          · exact hG2le.trans hdv
      _ = ENNReal.ofReal (δ ^ (-2 : ℝ) * (CLr * (X1 + Vr * X1) + CTr * X2)) := by
          rw [← ENNReal.ofReal_add hX1 (by positivity), ← ENNReal.ofReal_mul hCLr,
            ← ENNReal.ofReal_mul hCTr, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hδm2]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact outer_bound_scaled hk0 (lt_of_lt_of_le one_pos hA) (by linarith) hCLr hCTr hVr0
            (by positivity) (by positivity) le_rfl (le_of_eq (by ring)) (le_of_eq (by ring))

/-- **(precompact) of Lemma 12 on the surface**, from the chartwise planar input:
`{δ^{-2} T₁ (E_k f) : |k| ≥ t₀}` has finite nets in the chartwise `L^{3/2}` norm (`t₀ > 0`). -/
theorem finNets_of_chartIBPSplit (hX : IsCompact X) (hR : R.SmoothWeights) {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) {f : ι → ℂ → ℂ} (hf : F.BddData X f) {Dg c₀ K₁ K₂ t₀ : ℝ}
    (hD : 2 < Dg) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (ht₀ : 0 < t₀)
    (hsplit : F.ChartIBPSplit X Φ f Dg c₀ K₁ K₂) :
    FinNets (F.lpNormOn X (3 / 2)) (fun _ => True)
      ((fun k => normalization Dg k • R.S1 hX (F.phaseMul X Φ k f)) '' {k : ℂ | t₀ ≤ ‖k‖}) := by
  obtain ⟨C, hC⟩ := R.exists_split_of_chartIBPSplit hX hR hΦ hf hD hK₁ hK₂ hsplit
  obtain ⟨CT, hCT, hT⟩ := R.exists_lpNormOn_S1_le hX
  refine finNets_degenerate_phaseMul hX hCT hT (fun M _ hδ => R.exists_S1_net hX M hδ)
    (fun f g hf hg => R.S1_sub hX hf hg) hΦ.continuousOn hf (C' := C)
    (c₀ := Fintype.card ι * c₀) hD ht₀ fun A hA => ?_
  obtain ⟨tA, h, b, hhb⟩ := hC A hA
  exact ⟨tA, h, b, fun k hk => hhb k ((le_max_left _ _).trans hk)⟩

end FiniteRankCorrectionDel

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem sliceExt_mulPhase (hX : IsCompact X) {Φ : Y → ℂ}
    (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i)) (k : ℂ) (w : F.SliceSpace X) :
    sliceExt (F.mulPhase hX Φ k w) = F.phaseMul X Φ k (sliceExt w) := by
  funext i z
  by_cases hz : z ∈ F.coreSlice X i
  · rw [sliceExt_of_mem _ hz, phaseMul, indicator_of_mem hz, sliceExt_of_mem _ hz, mulPhase_apply,
      phaseSlice_apply hX hΦ]
  · rw [sliceExt_of_notMem _ hz, phaseMul, indicator_of_notMem hz]

variable {D D' : F.ParametrixData X} {Φ : Y → ℂ}

/-- **Interior conclusion of Lemma 12 from the chartwise planar input.** For the fixed points
`r_k = K_k (a + r_k)` of Lemma 6 (`exists_expKernel_fixedPoint`) with `T` having smooth weights
(the left estimate), if the datum `q a` admits the chartwise integration by parts
`ChartIBPSplit` with exponent `D > 2`, then `‖r_k‖_{L¹} / δ² → 0`, `δ = |k|^{-1/D}`, uniformly in
the direction of `k`. -/
theorem tendsto_lpNormOn_remainder_div_sq_of_chartIBPSplit (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (hR : RT.SmoothWeights) (q a : F.SliceSpace X)
    {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {Dg c₀ K₁ K₂ : ℝ}
    (hD : 2 < Dg) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hsplit : F.ChartIBPSplit X Φ (sliceExt (q * a)) Dg c₀ K₁ K₂) :
    Tendsto (fun k : ℂ => (F.lpNormOn X 1 (sliceExt (r k))).toReal / (‖k‖ ^ (-1 / Dg)) ^ 2)
      (cobounded ℂ) (𝓝 0) := by
  have hf : F.BddData X (sliceExt (q * a)) :=
    ⟨measurable_sliceExt hX _, fun i => ⟨‖q * a‖, fun z _ => norm_sliceExt_le _ i z⟩⟩
  have hfun := RT.finNets_of_chartIBPSplit hX hR hΦ hf hD hK₁ hK₂ one_pos hsplit
  refine tendsto_lpNormOn_remainder_div_sq hX hΦ RS RT q a hr (t₀ := 1) ?_
  refine finNets_comp_of_nets sliceExt sliceExt_sub (F.lpNormOn X (3 / 2))
    (fun a b => lpNormOn_add_le one_le_three_halves a b) (lpNormOn_neg _) fun ε hε => ?_
  obtain ⟨N, -, hN⟩ := hfun ε hε
  refine ⟨N, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨g, hg, hle⟩ := hN _ ⟨k, hk, rfl⟩
  refine ⟨g, hg, le_of_eq_of_le ?_ hle⟩
  refine lpNormOn_congr hX _ fun i z hz => ?_
  simp only [Pi.sub_apply, sliceExt_smul, Pi.smul_apply, RT.sliceExt_Sop_eq hX _ hz,
    sliceExt_mulPhase hX hΦ.continuousOn]


end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.S1_congr
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_split_of_chartIBPSplit
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.finNets_of_chartIBPSplit
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_lpNormOn_remainder_div_sq_of_chartIBPSplit
