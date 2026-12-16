import CauchyOperatorCompact
import CauchyOperatorInverseDel

/-!
# Compactness of the right inverse `T` of `∂` on continuous data (Lemma "Global inverses", 1)

The `∂` analogue of `CauchyOperatorCompact`, for `R : D.FiniteRankCorrectionDel` and
`T = (Q - B)(I + H)⁻¹` (`FiniteRankCorrectionDel.S`, from `(1,1)`-forms to `(0,1)`-forms):

* `ParametrixData.exists_bound_Q`, `ParametrixData.equicontinuousAt_Q` : uniform bounds and
  equicontinuity of `u ↦ Q (sliceExt u)` on the core slices (the conjugate Cauchy transform, pushed
  as `(0,1)`-coefficients; the factor `conj τ'` is controlled through a cutoff).
* `FiniteRankCorrectionDel.Qop` : `u ↦ (Q - B)(sliceExt u)` as a continuous linear operator on the
  slice space, `isCompactOperator_Qop` : it is compact.
* `FiniteRankCorrectionDel.Sop = Qop ∘ (I + H)⁻¹`, `isCompactOperator_Sop`, `Sop_sliceRestr` :
  `T_C (f|_C) = (T f)|_C`.
-/

open Set Filter Function TauCeti Complex MeasureTheory Metric
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal BoundedContinuousFunction Uniformity

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

namespace ParametrixData

variable {X : Set Y} (D : F.ParametrixData X)

section Bounds

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

theorem continuous_cauchyTransformConj_data (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) :
    Continuous (cauchyTransformConj (D.data f i)) := by
  obtain ⟨R, hR, K, h⟩ := D.data_mem_cauchyFamily hX hcont
  exact continuous_cauchyTransformConj_of_mem hR h

variable [Fintype ι]

/-- **`Q f` is continuous on every chart target** for data continuous on the core slices. -/
theorem continuousOn_Q (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) (j : ι) :
    ContinuousOn (D.Q f j) (F.chart j).target := by
  have h : D.Q f j = fun z => ∑ i, F.push 0 1 i
      (fun w => D.χ i w * cauchyTransformConj (D.data f i) w) j z :=
    funext fun z => D.Q_apply f j z
  rw [h]
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hc : Continuous fun w => D.χ i w * cauchyTransformConj (D.data f i) w :=
    (D.contDiff_χ i).continuous.mul (D.continuous_cauchyTransformConj_data hX (hcont i))
  exact (F.contDiffOn_push 0 1 (D.hasCompactSupport_χ i).mul_right
    ((tsupport_mul_subset_left).trans (D.tsupport_χ_subset_target i)) (n := 0)
    (contDiffOn_zero.2 hc.continuousOn) j).continuousOn

theorem exists_piece_boundsConj (hX : IsCompact X) (i : ι) :
    ∃ R, 0 < R ∧ ∃ K, 0 ≤ K ∧ ∃ C, 0 ≤ C ∧
      (∀ u : F.SliceSpace X, D.data (sliceExt u) i ∈ cauchyFamily 0 R (K * ‖u‖)) ∧
      (∀ (u : F.SliceSpace X) w, ‖cauchyTransformConj (D.data (sliceExt u) i) w‖ ≤
        2 * (K * ‖u‖) * (‖w‖ + R + 1)) ∧
      ∀ (u : F.SliceSpace X) w,
        ‖D.χ i w * cauchyTransformConj (D.data (sliceExt u) i) w‖ ≤ C * ‖u‖ := by
  obtain ⟨R, hR, hRs⟩ := exists_radius_coreSlice hX i
  obtain ⟨K, hK0, hK⟩ := D.exists_bound_loc i
  obtain ⟨Kc, hKc0, hKc⟩ := D.exists_bound_χ i
  obtain ⟨M, hM0, hM⟩ := D.exists_radius_χ i
  have hmem := fun u => D.data_sliceExt_mem hX u i hK hRs
  have hL : ∀ (u : F.SliceSpace X) w, ‖cauchyTransformConj (D.data (sliceExt u) i) w‖ ≤
      2 * (K * ‖u‖) * (‖w‖ + R + 1) := fun u w =>
    norm_cauchyTransformConj_le (hmem u).2.1 (hmem u).2.2 hR.le (by simp)
  refine ⟨R, hR, K, hK0, Kc * (2 * K * (M + R + 1)), by positivity, hmem, hL, fun u w => ?_⟩
  by_cases hw : w ∈ tsupport (D.χ i)
  · have hwM : ‖w‖ ≤ M := by simpa using hM hw
    rw [norm_mul]
    calc ‖D.χ i w‖ * ‖cauchyTransformConj (D.data (sliceExt u) i) w‖
        ≤ Kc * (2 * (K * ‖u‖) * (‖w‖ + R + 1)) :=
          mul_le_mul (hKc w) (hL u w) (norm_nonneg _) hKc0
      _ ≤ Kc * (2 * (K * ‖u‖) * (M + R + 1)) := by gcongr
      _ = Kc * (2 * K * (M + R + 1)) * ‖u‖ := by ring
  · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, norm_zero]
    positivity

/-- **Equicontinuity of `Q` on the unit ball** of the slice space, at every point of a chart
target. -/
theorem equicontinuousAt_Q (hX : IsCompact X) (j : ι) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (F.chart j).target) :
    EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 => D.Q (sliceExt k.1) j) z₀ := by
  have h := fun i => D.exists_piece_boundsConj hX i
  choose R hR K hK C hC hmem hL hb using h
  have hk1 : ∀ k : closedBall (0 : F.SliceSpace X) 1, ‖k.1‖ ≤ 1 := fun k =>
    mem_closedBall_zero_iff.1 k.2
  have hpush : ∀ i, EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 => F.push 0 1 i
      (fun w => D.χ i w * cauchyTransformConj (D.data (sliceExt k.1) i) w) j) z₀ := by
    intro i
    have hLe : Equicontinuous fun k : closedBall (0 : F.SliceSpace X) 1 =>
        cauchyTransformConj (D.data (sliceExt k.1) i) :=
      equicontinuous_cauchyTransformConj (hR i) fun k =>
        cauchyFamily_mono (hmem i k.1) (mul_le_of_le_one_right (hK i) (hk1 k))
    have hpe : Equicontinuous fun k : closedBall (0 : F.SliceSpace X) 1 =>
        fun w => D.χ i w * cauchyTransformConj (D.data (sliceExt k.1) i) w := by
      intro x
      refine equicontinuousAt_mul (C := 2 * K i * (‖x‖ + R i + 1)) (by
        have := hR i; have := hK i; positivity) (D.contDiff_χ i).continuous.continuousAt (hLe x)
        fun k => (hL i k.1 x).trans ?_
      have := hk1 k
      have : 0 ≤ ‖x‖ + R i + 1 := by have := hR i; positivity
      have := hK i
      calc 2 * (K i * ‖k.1‖) * (‖x‖ + R i + 1) ≤ 2 * (K i * 1) * (‖x‖ + R i + 1) := by gcongr
        _ = _ := by ring
    exact equicontinuousAt_push 0 1 (D.hasCompactSupport_χ i) (D.tsupport_χ_subset_target i)
      (fun k w hw => by rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]) hpe (hC i)
      (fun k w => (hb i k.1 w).trans (mul_le_of_le_one_right (hC i) (hk1 k))) hz₀
  have hsum := equicontinuousAt_finsetSum Finset.univ fun i _ => hpush i
  refine equicontinuousAt_congr hsum (Eventually.of_forall fun z k => ?_)
  exact D.Q_apply _ j z

/-- **Bound for `Q` on the slice space**, on the core slice of chart `j`. -/
theorem exists_bound_Q (hX : IsCompact X) (j : ι) :
    ∃ C, 0 ≤ C ∧ ∀ (u : F.SliceSpace X), ∀ z ∈ F.coreSlice X j,
      ‖D.Q (sliceExt u) j z‖ ≤ C * ‖u‖ := by
  have h := fun i => D.exists_piece_boundsConj hX i
  choose R hR K hK C hC hmem hL hb using h
  have hψ := fun i => exists_cutoff (D.hasCompactSupport_χ i) (F.chart i).open_target
    (D.tsupport_χ_subset_target i)
  choose ψ hψs hψc hψt U hU hχU hψ1 using hψ
  have hM := fun i => (F.isCompact_coreSlice hX j).exists_bound_of_continuousOn
    ((F.contDiffOn_push 0 1 (hψc i) (hψt i) (n := 0)
      (contDiffOn_zero.2 (hψs i).continuous.continuousOn) j).continuousOn.mono
        (F.coreSlice_subset_target X j))
  choose M hM using hM
  refine ⟨∑ i, C i * max (M i) 0, Finset.sum_nonneg fun i _ =>
    mul_nonneg (hC i) (le_max_right _ _), fun u z hz => ?_⟩
  rw [Q_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hzi : z ∈ F.overlap j i
  · have hψz := hM i z hz
    rw [F.push_of_mem 0 1 _ hzi] at hψz
    rw [F.push_of_mem 0 1 _ hzi]
    by_cases hτ : F.transition j i z ∈ tsupport (D.χ i)
    · have h1 : ψ i (F.transition j i z) = 1 := hψ1 i (hχU i hτ)
      rw [h1, one_mul] at hψz
      rw [mul_assoc, norm_mul]
      calc _ ≤ (C i * ‖u‖) * max (M i) 0 :=
            mul_le_mul (hb i u _) (hψz.trans (le_max_left _ _)) (norm_nonneg _)
              (mul_nonneg (hC i) (norm_nonneg _))
        _ = C i * max (M i) 0 * ‖u‖ := by ring
    · rw [image_eq_zero_of_notMem_tsupport hτ]
      simp only [zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (hC i) (le_max_right _ _)) (norm_nonneg _)
  · rw [F.push_of_notMem 0 1 _ hzi, norm_zero]
    exact mul_nonneg (mul_nonneg (hC i) (le_max_right _ _)) (norm_nonneg _)

end Bounds

namespace FiniteRankCorrectionDel

variable [Fintype ι] [IsManifold 𝓘(ℂ, ℂ) 1 Y] {D} (R : D.FiniteRankCorrectionDel)

theorem coeff_add [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) (i : ι) (t : R.T i) :
    R.coeff (f + g) i t = R.coeff f i t + R.coeff g i t := by
  have hφ : ContinuousOn (fun ζ => (R.φ i t ζ : ℂ)) (F.coreSlice X i) :=
    (continuous_ofReal.comp (R.continuous_φ i t)).continuousOn
  simp only [coeff]
  rw [← integral_add (integrable_mul_indicator hX hφ (hf i))
    (integrable_mul_indicator hX hφ (hg i))]
  congr 1
  funext ζ
  by_cases hζ : ζ ∈ F.coreSlice X i
  · simp only [indicator_of_mem hζ, Pi.add_apply, mul_add]
  · simp only [indicator_of_notMem hζ, mul_zero, add_zero]

theorem coeff_smul (c : ℂ) (f : ι → ℂ → ℂ) (i : ι) (t : R.T i) :
    R.coeff (c • f) i t = c * R.coeff f i t := by
  simp only [coeff]
  rw [← integral_const_mul]
  congr 1
  funext ζ
  by_cases hζ : ζ ∈ F.coreSlice X i
  · simp only [indicator_of_mem hζ, Pi.smul_apply, smul_eq_mul]; ring
  · simp [indicator_of_notMem hζ]

theorem coe_B_add [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) :
    ((R.B (f + g) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) =
      ((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) + ((R.B g : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) := by
  funext j z
  simp only [Pi.add_apply, coe_B_apply, R.coeff_add hX hf hg, add_mul, Finset.sum_add_distrib]

theorem coe_B_smul (c : ℂ) (f : ι → ℂ → ℂ) :
    ((R.B (c • f) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) =
      c • ((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) := by
  funext j z
  simp only [Pi.smul_apply, smul_eq_mul, coe_B_apply, R.coeff_smul, Finset.mul_sum, mul_assoc]

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- The coefficient functionals are bounded on the slice space. -/
theorem exists_bound_coeff (hX : IsCompact X) (i : ι) (t : R.T i) :
    ∃ C, 0 ≤ C ∧ ∀ u : F.SliceSpace X, ‖R.coeff (sliceExt u) i t‖ ≤ C * ‖u‖ := by
  obtain ⟨M, hM⟩ := (F.isCompact_coreSlice hX i).exists_bound_of_continuousOn
    (continuous_ofReal.comp (R.continuous_φ i t)).continuousOn
  set V : ℝ := volume.real (F.coreSlice X i)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨V * max M 0, by positivity, fun u => ?_⟩
  have hint : Integrable ((F.coreSlice X i).indicator fun _ => max M 0 * ‖u‖) :=
    (integrable_indicator_iff (F.isCompact_coreSlice hX i).measurableSet).2
      (continuousOn_const.integrableOn_compact (F.isCompact_coreSlice hX i))
  refine (norm_integral_le_of_norm_le hint (ae_of_all _ fun ζ => ?_)).trans (le_of_eq ?_)
  · by_cases hζ : ζ ∈ F.coreSlice X i
    · rw [indicator_of_mem hζ, indicator_of_mem hζ, norm_mul]
      have h1 := hM ζ hζ
      have h2 := norm_sliceExt_le u i ζ
      exact mul_le_mul (h1.trans (le_max_left _ _)) h2 (norm_nonneg _) (le_max_right _ _)
    · rw [indicator_of_notMem hζ, indicator_of_notMem hζ, mul_zero, norm_zero]
  · rw [integral_indicator_const _ (F.isCompact_coreSlice hX i).measurableSet, smul_eq_mul]
    ring

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **Bound for `B` on the slice space**, on the core slice of chart `j`. -/
theorem exists_bound_B (hX : IsCompact X) (j : ι) :
    ∃ C, 0 ≤ C ∧ ∀ u : F.SliceSpace X, ∀ z ∈ F.coreSlice X j,
      ‖((R.B (sliceExt u) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z‖ ≤ C * ‖u‖ := by
  have hc := fun i (t : R.T i) => R.exists_bound_coeff hX i t
  choose Cc hCc0 hCc using hc
  have hv := fun i (t : R.T i) => (F.isCompact_coreSlice hX j).exists_bound_of_continuousOn
    ((((R.v i t).2.2 j).continuousOn).mono (F.coreSlice_subset_target X j))
  choose Mv hMv using hv
  refine ⟨∑ i, ∑ t, Cc i t * max (Mv i t) 0, Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun t _ => mul_nonneg (hCc0 i t) (le_max_right _ _), fun u z hz => ?_⟩
  rw [coe_B_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [norm_mul]
  calc ‖R.coeff (sliceExt u) i t‖ * ‖((R.v i t : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z‖
      ≤ (Cc i t * ‖u‖) * max (Mv i t) 0 :=
        mul_le_mul (hCc i t u) ((hMv i t z hz).trans (le_max_left _ _)) (norm_nonneg _)
          (mul_nonneg (hCc0 i t) (norm_nonneg _))
    _ = Cc i t * max (Mv i t) 0 * ‖u‖ := by ring

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **Equicontinuity of `B` on the unit ball** at every point of a chart target. -/
theorem equicontinuousAt_B (hX : IsCompact X) (j : ι) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (F.chart j).target) :
    EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 =>
      ((R.B (sliceExt k.1) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j) z₀ := by
  have hc := fun i (t : R.T i) => R.exists_bound_coeff hX i t
  choose Cc hCc0 hCc using hc
  have hk1 : ∀ k : closedBall (0 : F.SliceSpace X) 1, ‖k.1‖ ≤ 1 := fun k =>
    mem_closedBall_zero_iff.1 k.2
  refine equicontinuousAt_congr (F := fun k z => ∑ i ∈ Finset.univ, ∑ t ∈ Finset.univ,
      ((R.v i t : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z * R.coeff (sliceExt k.1) i t) ?_
    (Eventually.of_forall fun z k => by
      rw [coe_B_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => mul_comm _ _)
  refine equicontinuousAt_finsetSum _ fun i _ => equicontinuousAt_finsetSum _ fun t _ => ?_
  exact equicontinuousAt_mul (hCc0 i t)
    ((((R.v i t).2.2 j).continuousOn.continuousAt ((F.chart j).open_target.mem_nhds hz₀)))
    equicontinuousAt_const_fun
    fun k => (hCc i t k.1).trans (mul_le_of_le_one_right (hCc0 i t) (hk1 k))

/-! ### The operator `u ↦ (Q - B)(sliceExt u)` -/

/-- `(Q - B)` applied to the extension by zero of a slice-space element. -/
def PB (u : F.SliceSpace X) : ι → ℂ → ℂ :=
  D.Q (sliceExt u) - ((R.B (sliceExt u) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ)

theorem continuousOn_PB (hX : IsCompact X) (u : F.SliceSpace X) (j : ι) :
    ContinuousOn (R.PB u j) (F.chart j).target :=
  (D.continuousOn_Q hX (continuousOn_sliceExt u) j).sub ((R.B (sliceExt u)).2.2 j).continuousOn

theorem PB_add (hX : IsCompact X) (u v : F.SliceSpace X) : R.PB (u + v) = R.PB u + R.PB v := by
  simp only [PB, sliceExt_add, D.Q_add hX (continuousOn_sliceExt u) (continuousOn_sliceExt v),
    R.coe_B_add hX (continuousOn_sliceExt u) (continuousOn_sliceExt v)]
  abel

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem PB_smul (c : ℂ) (u : F.SliceSpace X) : R.PB (c • u) = c • R.PB u := by
  simp only [PB, sliceExt_smul, D.Q_smul, R.coe_B_smul, smul_sub]

theorem exists_bound_PB (hX : IsCompact X) :
    ∃ C, 0 ≤ C ∧ ∀ (u : F.SliceSpace X) j, ∀ z ∈ F.coreSlice X j, ‖R.PB u j z‖ ≤ C * ‖u‖ := by
  have hq := fun j => D.exists_bound_Q hX j
  choose CP hCP0 hCP using hq
  have h := fun j => R.exists_bound_B hX j
  choose CB hCB0 hCB using h
  refine ⟨∑ j, (CP j + CB j), Finset.sum_nonneg fun j _ => add_nonneg (hCP0 j) (hCB0 j),
    fun u j z hz => ?_⟩
  have hj : CP j + CB j ≤ ∑ j, (CP j + CB j) :=
    Finset.single_le_sum (f := fun j => CP j + CB j) (fun j _ => add_nonneg (hCP0 j) (hCB0 j))
      (Finset.mem_univ j)
  calc ‖R.PB u j z‖ ≤ ‖D.Q (sliceExt u) j z‖ +
        ‖((R.B (sliceExt u) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z‖ := norm_sub_le _ _
    _ ≤ CP j * ‖u‖ + CB j * ‖u‖ := add_le_add (hCP j u z hz) (hCB j u z hz)
    _ ≤ (∑ j, (CP j + CB j)) * ‖u‖ := by
        rw [← add_mul]; gcongr

theorem equicontinuousAt_PB (hX : IsCompact X) (j : ι) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (F.chart j).target) :
    EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 => R.PB k.1 j) z₀ :=
  equicontinuousAt_sub (D.equicontinuousAt_Q hX j hz₀) (R.equicontinuousAt_B hX j hz₀)

/-- `u ↦ (Q - B)(sliceExt u)` on the slice space, as a linear map. -/
def Qlin (hX : IsCompact X) : F.SliceSpace X →ₗ[ℂ] F.SliceSpace X where
  toFun u := sliceRestr hX (R.PB u) fun j =>
    (R.continuousOn_PB hX u j).mono (F.coreSlice_subset_target X j)
  map_add' u v := by
    funext i
    ext z
    simp [R.PB_add hX]
  map_smul' c u := by
    funext i
    ext z
    simp [R.PB_smul]

/-- **`(Q - B)` as a continuous linear operator** on the slice space. -/
def Qop (hX : IsCompact X) : F.SliceSpace X →L[ℂ] F.SliceSpace X :=
  (R.Qlin hX).mkContinuousOfExistsBound <| by
    obtain ⟨C, hC0, hC⟩ := R.exists_bound_PB hX
    refine ⟨C, fun u => ?_⟩
    exact norm_sliceRestr_le hX (fun j =>
      (R.continuousOn_PB hX u j).mono (F.coreSlice_subset_target X j)) (by positivity) fun j z hz => hC u j z hz

theorem Qop_apply (hX : IsCompact X) (u : F.SliceSpace X) (j : ι) (z : F.coreSlice X j) :
    R.Qop hX u j z = R.PB u j z :=
  rfl

/-- **Compactness of `P - B` on continuous data** (Arzelà–Ascoli). -/
theorem isCompactOperator_Qop (hX : IsCompact X) : IsCompactOperator (R.Qop hX) := by
  obtain ⟨C, hC0, hC⟩ := R.exists_bound_PB hX
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  set A : (j : ι) → Set (F.coreSlice X j →ᵇ ℂ) := fun j =>
    range fun k : closedBall (0 : F.SliceSpace X) 1 => R.Qop hX k.1 j with hA
  have hAc : ∀ j, IsCompact (closure (A j)) := by
    intro j
    have : CompactSpace (F.coreSlice X j) :=
      isCompact_iff_compactSpace.1 (F.isCompact_coreSlice hX j)
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℂ) C)
      (isCompact_closedBall _ _) (A j) ?_ ?_
    · rintro _ z ⟨k, rfl⟩
      rw [mem_closedBall_zero_iff, Qop_apply]
      have hk : ‖k.1‖ ≤ 1 := mem_closedBall_zero_iff.1 k.2
      exact (hC k.1 j z z.2).trans (mul_le_of_le_one_right hC0 hk)
    · intro z₀
      have H : EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 =>
          fun z : F.coreSlice X j => R.PB k.1 j z) z₀ :=
        equicontinuousAt_subtype (R.equicontinuousAt_PB hX j (F.coreSlice_subset_target X j z₀.2))
      intro U hU
      filter_upwards [H U hU] with z hz
      rintro ⟨_, k, rfl⟩
      exact hz k
  refine ⟨closedBall (0 : F.SliceSpace X) 1, closedBall_mem_nhds _ one_pos,
    Set.pi univ fun j => closure (A j), isCompact_univ_pi hAc, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ j -
  exact subset_closure ⟨⟨u, hu⟩, rfl⟩

/-! ### The operator `T` on continuous data -/

/-- **The right inverse on continuous data**: `T_C = (Q - B) ∘ (I + H)⁻¹` on the slice space. -/
def Sop (hX : IsCompact X) : F.SliceSpace X →L[ℂ] F.SliceSpace X :=
  (R.Qop hX).comp (R.resolvent hX)

/-- **`T` is a compact operator on continuous data.** -/
theorem isCompactOperator_Sop (hX : IsCompact X) : IsCompactOperator (R.Sop hX) :=
  (R.isCompactOperator_Qop hX).comp_clm (R.resolvent hX)

/-- `T f = (Q - B)(sliceExt ((I + H)⁻¹ f|_C))` as coefficient families, for `f` continuous on the
core slices. -/
theorem S_eq_PB (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) :
    R.S hX f = R.PB (R.resolvent hX (sliceRestr hX f hcont)) := by
  have hd : ∀ i, D.data (R.G hX f) i = D.data (R.solve hX f) i := by
    intro i
    funext w
    by_cases hw : w ∈ F.coreSlice X i
    · simp only [data, indicator_of_mem hw, R.G_eq_solve hX hcont hw]
    · simp only [data, indicator_of_notMem hw]
  have hc : ∀ i t, R.coeff (R.G hX f) i t = R.coeff (R.solve hX f) i t := by
    intro i t
    simp only [coeff]
    congr 1
    funext ζ
    by_cases hζ : ζ ∈ F.coreSlice X i
    · simp only [indicator_of_mem hζ, R.G_eq_solve hX hcont hζ]
    · simp only [indicator_of_notMem hζ]
  have hP : D.Q (R.G hX f) = D.Q (R.solve hX f) := by
    simp only [Q, hd]
  have hB : R.B (R.G hX f) = R.B (R.solve hX f) := by
    simp only [B, hc]
  simp only [S, PB, hP, hB, solve, sliceRestr'_eq hX hcont]

theorem continuousOn_S (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) (j : ι) :
    ContinuousOn (R.S hX f j) (F.chart j).target := by
  rw [R.S_eq_PB hX hcont]
  exact R.continuousOn_PB hX _ j

/-- **`T_C` extends `T`**: on data continuous on the core slices,
`T_C (f|_C) = (S f)|_C`. -/
theorem Sop_sliceRestr (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) :
    R.Sop hX (sliceRestr hX f hcont) = sliceRestr hX (R.S hX f) fun j =>
      (R.continuousOn_S hX hcont j).mono (F.coreSlice_subset_target X j) := by
  funext j
  ext z
  rw [sliceRestr_apply, R.S_eq_PB hX hcont]
  rfl

end FiniteRankCorrectionDel

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_bound_Q
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.equicontinuousAt_Q
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.isCompactOperator_Qop
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.isCompactOperator_Sop
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.Sop_sliceRestr
