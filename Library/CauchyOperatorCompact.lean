import CauchyOperatorInverse
import CauchyOperatorCompactBasic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compactness of the right inverse `S` of `∂̄` on continuous data (Lemma "Global inverses", 1)

Let `D : F.ParametrixData X`, `R : D.FiniteRankCorrection`, `S = (P - B)(I + H)⁻¹` as in
`CauchyOperatorInverse`.

* `HolChartFamily.equicontinuousAt_push` : pushes of an equicontinuous, uniformly bounded family
  supported in a fixed compact subset of the target of chart `i` are equicontinuous at every point
  of the target of chart `j`.
* `FiniteRankCorrection.PB u = (P - B)(sliceExt u)` for `u` in the slice space; `Qop` is the
  continuous linear operator `u ↦ (P - B)(sliceExt u)` restricted to the core slices, and
  `isCompactOperator_Qop` : it is **compact** (Arzelà–Ascoli: uniform bounds from
  `norm_cauchyTransform_le`, equicontinuity from the log-Lipschitz modulus).
* `Sop = Qop ∘ (I + H)⁻¹ : SliceSpace F X →L[ℂ] SliceSpace F X`, `isCompactOperator_Sop`, and
  `Sop_sliceRestr` : `Sop (f|_C) = (S f)|_C` for `f` continuous on the core slices
  (`S_eq_PB` : `S f = (P - B)(sliceExt ((I + H)⁻¹ f|_C))` globally).
-/

open Set Filter Function TauCeti Complex MeasureTheory Metric
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal BoundedContinuousFunction Uniformity

noncomputable section

namespace PLaplaceGenus

theorem cauchyFamily_mono {f : ℂ → ℂ} {c : ℂ} {R K K' : ℝ} (hf : f ∈ cauchyFamily c R K)
    (hK : K ≤ K') : f ∈ cauchyFamily c R K' :=
  ⟨hf.1, fun w => (hf.2.1 w).trans hK, hf.2.2⟩

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

/-- **Equicontinuity of pushes** of an equicontinuous family, uniformly bounded and supported in a
fixed compact subset of the target of chart `i`. -/
theorem equicontinuousAt_push [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y] (p q : ℕ) {i j : ι}
    {κ : Type*} {g : κ → ℂ → ℂ} {T : Set ℂ} (hT : IsCompact T) (hTi : T ⊆ (F.chart i).target)
    (hgT : ∀ k, ∀ w ∉ T, g k w = 0) (hg : Equicontinuous g) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k w, ‖g k w‖ ≤ C) {z₀ : ℂ} (hz₀ : z₀ ∈ (F.chart j).target) :
    EquicontinuousAt (fun k => F.push p q i (g k) j) z₀ := by
  by_cases hzi : z₀ ∈ F.overlap j i
  · set m : ℂ → ℂ := fun w =>
      deriv (F.transition j i) w ^ p * conj (deriv (F.transition j i) w) ^ q with hmdef
    have hτ' : ContinuousAt (deriv (F.transition j i)) z₀ :=
      (F.contDiffAt_deriv_transition hzi (n := 0)).continuousAt
    have hm : ContinuousAt m z₀ :=
      (hτ'.pow p).mul ((Complex.continuous_conj.continuousAt.comp hτ').pow q)
    have hτ : ContinuousAt (F.transition j i) z₀ :=
      (F.contDiffAt_transition hzi (n := 0)).continuousAt
    have h1 := equicontinuousAt_mul hC hm (equicontinuousAt_comp_of_tendsto (hg _) hτ)
      (fun k => hb k _)
    refine equicontinuousAt_congr h1 ?_
    filter_upwards [(F.isOpen_overlap j i).mem_nhds hzi] with w hw k
    rw [F.push_of_mem p q _ hw, hmdef]
    ring
  · refine equicontinuousAt_congr equicontinuousAt_zero ?_
    filter_upwards [F.eventually_transition_notMem hT hTi hz₀ hzi] with w hw k
    by_cases hwi : w ∈ F.overlap j i
    · rw [F.push_of_mem p q _ hwi, hgT k _ (hw hwi)]
      simp
    · exact F.push_of_notMem p q _ hwi

namespace ParametrixData

variable {X : Set Y} (D : F.ParametrixData X)

section Bounds

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

theorem exists_bound_loc (i : ι) : ∃ K, 0 ≤ K ∧ ∀ w, ‖D.loc i w‖ ≤ K := by
  obtain ⟨K, hK⟩ := (D.contDiff_loc i).continuous.bounded_above_of_compact_support
    (hasCompactSupport_localPartition D.subordinate i)
  exact ⟨max K 0, le_max_right _ _, fun w => (hK w).trans (le_max_left _ _)⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem exists_bound_χ (i : ι) : ∃ K, 0 ≤ K ∧ ∀ w, ‖D.χ i w‖ ≤ K := by
  obtain ⟨K, hK⟩ := (D.contDiff_χ i).continuous.bounded_above_of_compact_support
    (D.hasCompactSupport_χ i)
  exact ⟨max K 0, le_max_right _ _, fun w => (hK w).trans (le_max_left _ _)⟩

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem exists_radius_coreSlice (hX : IsCompact X) (i : ι) :
    ∃ R, 0 < R ∧ F.coreSlice X i ⊆ closedBall 0 R := by
  obtain ⟨r, hr⟩ := (F.isCompact_coreSlice hX i).isBounded.subset_closedBall 0
  exact ⟨max r 1, lt_max_of_lt_right one_pos,
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem exists_radius_χ (i : ι) : ∃ M, 0 ≤ M ∧ tsupport (D.χ i) ⊆ closedBall 0 M := by
  obtain ⟨r, hr⟩ := (D.hasCompactSupport_χ i).isBounded.subset_closedBall 0
  exact ⟨max r 0, le_max_right _ _, hr.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

/-- The chart data of a family continuous on the core slices are bounded, measurable, and
supported in a fixed ball. -/
theorem data_mem_cauchyFamily (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) :
    ∃ R, 0 < R ∧ ∃ K, D.data f i ∈ cauchyFamily 0 R K := by
  obtain ⟨R, hR, hRs⟩ := exists_radius_coreSlice hX i
  obtain ⟨K, hK⟩ := D.bdd_data hX hcont
  exact ⟨R, hR, K, (D.integrable_data hX hcont).1, hK, support_indicator_subset.trans hRs⟩

theorem continuous_cauchyTransform_data (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) :
    Continuous (cauchyTransform (D.data f i)) := by
  obtain ⟨R, hR, K, h⟩ := D.data_mem_cauchyFamily hX hcont
  exact continuous_cauchyTransform_of_mem hR h

variable [Fintype ι]

/-- **`P f` is continuous on every chart target** for data continuous on the core slices. -/
theorem continuousOn_P (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) (j : ι) :
    ContinuousOn (D.P f j) (F.chart j).target := by
  have h : D.P f j = fun z => ∑ i, F.push 0 0 i
      (fun w => D.χ i w * cauchyTransform (D.data f i) w) j z :=
    funext fun z => D.P_apply f j z
  rw [h]
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hc : Continuous fun w => D.χ i w * cauchyTransform (D.data f i) w :=
    (D.contDiff_χ i).continuous.mul (D.continuous_cauchyTransform_data hX (hcont i))
  exact (F.contDiffOn_push 0 0 (D.hasCompactSupport_χ i).mul_right
    ((tsupport_mul_subset_left).trans (D.tsupport_χ_subset_target i)) (n := 0)
    (contDiffOn_zero.2 hc.continuousOn) j).continuousOn

theorem data_sliceExt_mem (hX : IsCompact X) (u : F.SliceSpace X) (i : ι) {K R : ℝ}
    (hK : ∀ w, ‖D.loc i w‖ ≤ K) (hR : F.coreSlice X i ⊆ closedBall 0 R) :
    D.data (sliceExt u) i ∈ cauchyFamily 0 R (K * ‖u‖) := by
  refine ⟨(D.integrable_data hX (continuousOn_sliceExt u i)).1, fun w => ?_,
    support_indicator_subset.trans hR⟩
  by_cases hw : w ∈ F.coreSlice X i
  · rw [data, indicator_of_mem hw, norm_mul]
    exact mul_le_mul (hK w) (norm_sliceExt_le u i w) (norm_nonneg _) ((norm_nonneg _).trans (hK w))
  · rw [data, indicator_of_notMem hw, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hK w)) (norm_nonneg _)

/-- Uniform data for the chart pieces `χ_i · L(data (sliceExt u) i)`. -/
theorem exists_piece_bounds (hX : IsCompact X) (i : ι) :
    ∃ R, 0 < R ∧ ∃ K, 0 ≤ K ∧ ∃ C, 0 ≤ C ∧
      (∀ u : F.SliceSpace X, D.data (sliceExt u) i ∈ cauchyFamily 0 R (K * ‖u‖)) ∧
      (∀ (u : F.SliceSpace X) w, ‖cauchyTransform (D.data (sliceExt u) i) w‖ ≤
        2 * (K * ‖u‖) * (‖w‖ + R + 1)) ∧
      ∀ (u : F.SliceSpace X) w,
        ‖D.χ i w * cauchyTransform (D.data (sliceExt u) i) w‖ ≤ C * ‖u‖ := by
  obtain ⟨R, hR, hRs⟩ := exists_radius_coreSlice hX i
  obtain ⟨K, hK0, hK⟩ := D.exists_bound_loc i
  obtain ⟨Kc, hKc0, hKc⟩ := D.exists_bound_χ i
  obtain ⟨M, hM0, hM⟩ := D.exists_radius_χ i
  have hmem := fun u => D.data_sliceExt_mem hX u i hK hRs
  have hL : ∀ (u : F.SliceSpace X) w, ‖cauchyTransform (D.data (sliceExt u) i) w‖ ≤
      2 * (K * ‖u‖) * (‖w‖ + R + 1) := fun u w =>
    norm_cauchyTransform_le (hmem u).2.1 (hmem u).2.2 hR.le (by simp)
  refine ⟨R, hR, K, hK0, Kc * (2 * K * (M + R + 1)), by positivity, hmem, hL, fun u w => ?_⟩
  by_cases hw : w ∈ tsupport (D.χ i)
  · have hwM : ‖w‖ ≤ M := by simpa using hM hw
    rw [norm_mul]
    calc ‖D.χ i w‖ * ‖cauchyTransform (D.data (sliceExt u) i) w‖
        ≤ Kc * (2 * (K * ‖u‖) * (‖w‖ + R + 1)) :=
          mul_le_mul (hKc w) (hL u w) (norm_nonneg _) hKc0
      _ ≤ Kc * (2 * (K * ‖u‖) * (M + R + 1)) := by gcongr
      _ = Kc * (2 * K * (M + R + 1)) * ‖u‖ := by ring
  · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, norm_zero]
    positivity

/-- **Bound for `P` on the slice space.** -/
theorem exists_bound_P (hX : IsCompact X) :
    ∃ C, 0 ≤ C ∧ ∀ (u : F.SliceSpace X) j z, ‖D.P (sliceExt u) j z‖ ≤ C * ‖u‖ := by
  have h := fun i => D.exists_piece_bounds hX i
  choose R hR K hK C hC hmem hL hb using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun u j z => ?_⟩
  rw [P_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hzi : z ∈ F.overlap j i
  · rw [F.push_zero_zero_of_mem _ hzi]
    exact hb i u _
  · rw [F.push_of_notMem 0 0 _ hzi, norm_zero]
    exact mul_nonneg (hC i) (norm_nonneg _)

/-- **Equicontinuity of `P` on the unit ball** of the slice space, at every point of a chart
target. -/
theorem equicontinuousAt_P (hX : IsCompact X) (j : ι) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (F.chart j).target) :
    EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 => D.P (sliceExt k.1) j) z₀ := by
  have h := fun i => D.exists_piece_bounds hX i
  choose R hR K hK C hC hmem hL hb using h
  have hk1 : ∀ k : closedBall (0 : F.SliceSpace X) 1, ‖k.1‖ ≤ 1 := fun k =>
    mem_closedBall_zero_iff.1 k.2
  have hpush : ∀ i, EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 => F.push 0 0 i
      (fun w => D.χ i w * cauchyTransform (D.data (sliceExt k.1) i) w) j) z₀ := by
    intro i
    have hLe : Equicontinuous fun k : closedBall (0 : F.SliceSpace X) 1 =>
        cauchyTransform (D.data (sliceExt k.1) i) :=
      equicontinuous_cauchyTransform (hR i) fun k =>
        cauchyFamily_mono (hmem i k.1) (mul_le_of_le_one_right (hK i) (hk1 k))
    have hpe : Equicontinuous fun k : closedBall (0 : F.SliceSpace X) 1 =>
        fun w => D.χ i w * cauchyTransform (D.data (sliceExt k.1) i) w := by
      intro x
      refine equicontinuousAt_mul (C := 2 * K i * (‖x‖ + R i + 1)) (by
        have := hR i; have := hK i; positivity) (D.contDiff_χ i).continuous.continuousAt (hLe x)
        fun k => (hL i k.1 x).trans ?_
      have := hk1 k
      have : 0 ≤ ‖x‖ + R i + 1 := by have := hR i; positivity
      have := hK i
      calc 2 * (K i * ‖k.1‖) * (‖x‖ + R i + 1) ≤ 2 * (K i * 1) * (‖x‖ + R i + 1) := by gcongr
        _ = _ := by ring
    exact equicontinuousAt_push 0 0 (D.hasCompactSupport_χ i) (D.tsupport_χ_subset_target i)
      (fun k w hw => by rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]) hpe (hC i)
      (fun k w => (hb i k.1 w).trans (mul_le_of_le_one_right (hC i) (hk1 k))) hz₀
  have hsum := equicontinuousAt_finsetSum Finset.univ fun i _ => hpush i
  refine equicontinuousAt_congr hsum (Eventually.of_forall fun z k => ?_)
  exact D.P_apply _ j z

end Bounds

namespace FiniteRankCorrection

variable [Fintype ι] [IsManifold 𝓘(ℂ, ℂ) 1 Y] {D} (R : D.FiniteRankCorrection)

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
    ((R.B (f + g) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) =
      ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) + ((R.B g : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) := by
  funext j z
  simp only [Pi.add_apply, coe_B_apply, R.coeff_add hX hf hg, add_mul, Finset.sum_add_distrib]

theorem coe_B_smul (c : ℂ) (f : ι → ℂ → ℂ) :
    ((R.B (c • f) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) =
      c • ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) := by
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
      ‖((R.B (sliceExt u) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j z‖ ≤ C * ‖u‖ := by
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
  calc ‖R.coeff (sliceExt u) i t‖ * ‖((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j z‖
      ≤ (Cc i t * ‖u‖) * max (Mv i t) 0 :=
        mul_le_mul (hCc i t u) ((hMv i t z hz).trans (le_max_left _ _)) (norm_nonneg _)
          (mul_nonneg (hCc0 i t) (norm_nonneg _))
    _ = Cc i t * max (Mv i t) 0 * ‖u‖ := by ring

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **Equicontinuity of `B` on the unit ball** at every point of a chart target. -/
theorem equicontinuousAt_B (hX : IsCompact X) (j : ι) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (F.chart j).target) :
    EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 =>
      ((R.B (sliceExt k.1) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j) z₀ := by
  have hc := fun i (t : R.T i) => R.exists_bound_coeff hX i t
  choose Cc hCc0 hCc using hc
  have hk1 : ∀ k : closedBall (0 : F.SliceSpace X) 1, ‖k.1‖ ≤ 1 := fun k =>
    mem_closedBall_zero_iff.1 k.2
  refine equicontinuousAt_congr (F := fun k z => ∑ i ∈ Finset.univ, ∑ t ∈ Finset.univ,
      ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j z * R.coeff (sliceExt k.1) i t) ?_
    (Eventually.of_forall fun z k => by
      rw [coe_B_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => mul_comm _ _)
  refine equicontinuousAt_finsetSum _ fun i _ => equicontinuousAt_finsetSum _ fun t _ => ?_
  exact equicontinuousAt_mul (hCc0 i t)
    ((((R.v i t).2.2 j).continuousOn.continuousAt ((F.chart j).open_target.mem_nhds hz₀)))
    equicontinuousAt_const_fun
    fun k => (hCc i t k.1).trans (mul_le_of_le_one_right (hCc0 i t) (hk1 k))

/-! ### The operator `u ↦ (P - B)(sliceExt u)` -/

/-- `(P - B)` applied to the extension by zero of a slice-space element. -/
def PB (u : F.SliceSpace X) : ι → ℂ → ℂ :=
  D.P (sliceExt u) - ((R.B (sliceExt u) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ)

theorem continuousOn_PB (hX : IsCompact X) (u : F.SliceSpace X) (j : ι) :
    ContinuousOn (R.PB u j) (F.chart j).target :=
  (D.continuousOn_P hX (continuousOn_sliceExt u) j).sub ((R.B (sliceExt u)).2.2 j).continuousOn

theorem PB_add (hX : IsCompact X) (u v : F.SliceSpace X) : R.PB (u + v) = R.PB u + R.PB v := by
  simp only [PB, sliceExt_add, D.P_add hX (continuousOn_sliceExt u) (continuousOn_sliceExt v),
    R.coe_B_add hX (continuousOn_sliceExt u) (continuousOn_sliceExt v)]
  abel

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem PB_smul (c : ℂ) (u : F.SliceSpace X) : R.PB (c • u) = c • R.PB u := by
  simp only [PB, sliceExt_smul, D.P_smul, R.coe_B_smul, smul_sub]

theorem exists_bound_PB (hX : IsCompact X) :
    ∃ C, 0 ≤ C ∧ ∀ (u : F.SliceSpace X) j, ∀ z ∈ F.coreSlice X j, ‖R.PB u j z‖ ≤ C * ‖u‖ := by
  obtain ⟨CP, hCP0, hCP⟩ := D.exists_bound_P hX
  have h := fun j => R.exists_bound_B hX j
  choose CB hCB0 hCB using h
  refine ⟨CP + ∑ j, CB j, add_nonneg hCP0 (Finset.sum_nonneg fun j _ => hCB0 j),
    fun u j z hz => ?_⟩
  have hj : CB j ≤ ∑ j, CB j := Finset.single_le_sum (fun j _ => hCB0 j) (Finset.mem_univ j)
  calc ‖R.PB u j z‖ ≤ ‖D.P (sliceExt u) j z‖ +
        ‖((R.B (sliceExt u) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j z‖ := norm_sub_le _ _
    _ ≤ CP * ‖u‖ + CB j * ‖u‖ := add_le_add (hCP u j z) (hCB j u z hz)
    _ ≤ (CP + ∑ j, CB j) * ‖u‖ := by
        rw [add_mul]; gcongr

theorem equicontinuousAt_PB (hX : IsCompact X) (j : ι) {z₀ : ℂ}
    (hz₀ : z₀ ∈ (F.chart j).target) :
    EquicontinuousAt (fun k : closedBall (0 : F.SliceSpace X) 1 => R.PB k.1 j) z₀ :=
  equicontinuousAt_sub (D.equicontinuousAt_P hX j hz₀) (R.equicontinuousAt_B hX j hz₀)

/-- `u ↦ (P - B)(sliceExt u)` on the slice space, as a linear map. -/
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

/-- **`(P - B)` as a continuous linear operator** on the slice space. -/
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

/-! ### The operator `S` on continuous data -/

/-- **The right inverse on continuous data**: `S_C = (P - B) ∘ (I + H)⁻¹` on the slice space. -/
def Sop (hX : IsCompact X) : F.SliceSpace X →L[ℂ] F.SliceSpace X :=
  (R.Qop hX).comp (R.resolvent hX)

/-- **`S` is a compact operator on continuous data.** -/
theorem isCompactOperator_Sop (hX : IsCompact X) : IsCompactOperator (R.Sop hX) :=
  (R.isCompactOperator_Qop hX).comp_clm (R.resolvent hX)

/-- `S f = (P - B)(sliceExt ((I + H)⁻¹ f|_C))` as coefficient families, for `f` continuous on the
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
  have hP : D.P (R.G hX f) = D.P (R.solve hX f) := by
    simp only [P, hd]
  have hB : R.B (R.G hX f) = R.B (R.solve hX f) := by
    simp only [B, hc]
  simp only [S, PB, hP, hB, solve, sliceRestr'_eq hX hcont]

theorem continuousOn_S (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) (j : ι) :
    ContinuousOn (R.S hX f j) (F.chart j).target := by
  rw [R.S_eq_PB hX hcont]
  exact R.continuousOn_PB hX _ j

/-- **`S_C` extends `S`**: on data continuous on the core slices,
`S_C (f|_C) = (S f)|_C`. -/
theorem Sop_sliceRestr (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) :
    R.Sop hX (sliceRestr hX f hcont) = sliceRestr hX (R.S hX f) fun j =>
      (R.continuousOn_S hX hcont j).mono (F.coreSlice_subset_target X j) := by
  funext j
  ext z
  rw [sliceRestr_apply, R.S_eq_PB hX hcont]
  rfl

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.equicontinuousAt_push
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.isCompactOperator_Qop
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.isCompactOperator_Sop
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.Sop_sliceRestr
