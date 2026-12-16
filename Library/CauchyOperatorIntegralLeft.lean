import CauchyOperatorIntegralNorm
import CauchyParametrixKernelOp

/-!
# The left estimate for the main term `Q ∂ b` (Lemma 3, part 3, main term)

For a coefficient family `b` of `(0,1)`-forms which is smooth on the chart targets and vanishes
near every chart point lying over the complement of `X` (e.g. a smooth form compactly supported in
`interior X`), write `ρ̃_i ∂ b_i = ∂ (ρ̃_i b_i) - (∂ ρ̃_i) b_i` on the core slices
(`ParametrixData.data_dz_eq`). The conjugate Pompeiu formula `L̄ (∂ u) = u`
(`HasCompactSupport.cauchyTransformConj_dz`) turns the first term into `ρ̃_i b_i`, and the second
term is handled by the `L¹ → L^{3/2}` bound for `L̄`. Hence

* `ParametrixData.cauchyTransformConj_data_dz` : `L̄ (data (∂ b) i) = ρ̃_i b_i - L̄ ((∂ ρ̃_i) b_i)`;
* `ParametrixData.exists_lpNormOn_Q_dz_le` : `‖Q ∂ b‖_{3/2} ≤ C (‖b‖_{3/2} + ‖b‖_1)`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

theorem contDiff_mul_of_tsupport_subset {g b : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : ContDiff ℝ ∞ g) (hgV : tsupport g ⊆ V) (hb : ContDiffOn ℝ ∞ b V) :
    ContDiff ℝ ∞ fun w => g w * b w := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z ∈ V
  · exact hg.contDiffAt.mul (hb.contDiffAt (hV.mem_nhds hz))
  · have h0 : (fun w => g w * b w) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun h => hz (hgV h))] with w hw
      simp [hw]
    exact contDiffAt_const.congr_of_eventuallyEq h0

theorem continuous_mul_of_tsupport_subset {g b : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : Continuous g) (hgV : tsupport g ⊆ V) (hb : ContinuousOn b V) :
    Continuous fun w => g w * b w := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ V
  · exact hg.continuousAt.mul (hb.continuousAt (hV.mem_nhds hz))
  · have h0 : (fun w => g w * b w) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun h => hz (hgV h))] with w hw
      simp [hw]
    exact continuousAt_const.congr h0.symm

theorem tsupport_dz_subset (u : ℂ → ℂ) : tsupport (dz u) ⊆ tsupport u :=
  closure_minimal (fun _ hw => by_contra fun h => hw
    (dz_eq_zero_of_eventuallyEq_const (c := 0) (notMem_tsupport_iff_eventuallyEq.1 h)))
    (isClosed_tsupport _)

theorem hasCompactSupport_dz {u : ℂ → ℂ} (hu : HasCompactSupport u) : HasCompactSupport (dz u) :=
  IsCompact.of_isClosed_subset hu (isClosed_tsupport _) (tsupport_dz_subset u)

theorem exists_bound_of_continuous_hasCompactSupport {g : ℂ → ℂ} (hg : Continuous g)
    (hc : HasCompactSupport g) : ∃ C, ∀ z, ‖g z‖ ≤ C :=
  hg.bounded_above_of_compact_support hc

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι} {X : Set Y}

namespace ParametrixData

variable (D : F.ParametrixData X)

/-- `ρ̃_i b_i`. -/
def locMul (b : ι → ℂ → ℂ) (i : ι) : ℂ → ℂ := fun w => D.loc i w * b i w

/-- `(∂ ρ̃_i) b_i`. -/
def locDer (b : ι → ℂ → ℂ) (i : ι) : ℂ → ℂ := fun w => dz (D.loc i) w * b i w

variable [T2Space Y]

theorem tsupport_loc_subset_interior (i : ι) : tsupport (D.loc i) ⊆ interior (F.core i) :=
  fun _ h => partitionChartSupport_subset D.subordinate i
    (tsupport_localPartition_subset D.subordinate i h)

theorem tsupport_loc_subset_target (i : ι) : tsupport (D.loc i) ⊆ (F.chart i).target :=
  (D.tsupport_loc_subset_interior i).trans (interior_subset.trans (F.core_subset_target i))

/-- Off the core slice, `b` vanishes on the support of `ρ̃_i`. -/
theorem eq_zero_of_mem_tsupport_loc {b : ι → ℂ → ℂ}
    (hbX : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0)
    {i : ι} {w : ℂ} (hl : w ∈ tsupport (D.loc i)) (hs : w ∉ F.coreSlice X i) :
    b i =ᶠ[𝓝 w] 0 := by
  have hwc : w ∈ F.core i := interior_subset (D.tsupport_loc_subset_interior i hl)
  exact hbX i w (F.core_subset_target i hwc) fun h => hs ⟨hwc, h⟩

/-- **Leibniz on the core slices**: `1_{slice} ρ̃_i ∂ b_i = ∂ (ρ̃_i b_i) - (∂ ρ̃_i) b_i`. -/
theorem data_dz_eq [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {b : ι → ℂ → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target)
    (hbX : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0)
    (i : ι) : D.data (fun i => dz (b i)) i = fun w => dz (D.locMul b i) w - D.locDer b i w := by
  funext w
  by_cases hs : w ∈ F.coreSlice X i
  · have hwt : w ∈ (F.chart i).target := F.core_subset_target i hs.1
    have hbd : DifferentiableAt ℝ (b i) w :=
      ((hb i).contDiffAt ((F.chart i).open_target.mem_nhds hwt)).differentiableAt (by simp)
    have hld : DifferentiableAt ℝ (D.loc i) w := (D.contDiff_loc i).differentiable (by simp) w
    rw [data, indicator_of_mem hs, show D.locMul b i = fun w => D.loc i w * b i w from rfl,
      dz_mul hld hbd, locDer]
    ring
  · rw [data, indicator_of_notMem hs]
    by_cases hl : w ∈ tsupport (D.loc i)
    · have hev := D.eq_zero_of_mem_tsupport_loc hbX hl hs
      have h1 : dz (D.locMul b i) w = 0 := dz_eq_zero_of_eventuallyEq_const (c := 0) (by
        filter_upwards [hev] with v hv
        simp [locMul, hv])
      have h2 : b i w = 0 := hev.self_of_nhds
      simp [h1, locDer, h2]
    · have hev := notMem_tsupport_iff_eventuallyEq.1 hl
      have h1 : dz (D.locMul b i) w = 0 := dz_eq_zero_of_eventuallyEq_const (c := 0) (by
        filter_upwards [hev] with v hv
        simp [locMul, hv])
      have h2 : dz (D.loc i) w = 0 := dz_eq_zero_of_eventuallyEq_const (c := 0) hev
      simp [h1, locDer, h2]

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

theorem contDiff_locMul {b : ι → ℂ → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target)
    (i : ι) : ContDiff ℝ ∞ (D.locMul b i) :=
  contDiff_mul_of_tsupport_subset (F.chart i).open_target (D.contDiff_loc i)
    (D.tsupport_loc_subset_target i) (hb i)

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem hasCompactSupport_locMul (b : ι → ℂ → ℂ) (i : ι) : HasCompactSupport (D.locMul b i) :=
  (hasCompactSupport_localPartition D.subordinate i).mul_right

theorem continuous_locDer {b : ι → ℂ → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target)
    (i : ι) : Continuous (D.locDer b i) :=
  continuous_mul_of_tsupport_subset (F.chart i).open_target (contDiff_dz (D.contDiff_loc i)).continuous
    ((tsupport_dz_subset _).trans (D.tsupport_loc_subset_target i)) (hb i).continuousOn

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem hasCompactSupport_locDer (b : ι → ℂ → ℂ) (i : ι) : HasCompactSupport (D.locDer b i) := by
  have h : HasCompactSupport (dz (D.loc i)) :=
    hasCompactSupport_dz (u := D.loc i) (hasCompactSupport_localPartition D.subordinate i)
  exact HasCompactSupport.mul_right (f' := b i) h

/-- **Conjugate Pompeiu on the chart data**: `L̄ (1_{slice} ρ̃_i ∂ b_i) = ρ̃_i b_i - L̄ ((∂ ρ̃_i) b_i)`. -/
theorem cauchyTransformConj_data_dz {b : ι → ℂ → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target)
    (hbX : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) (i : ι) :
    cauchyTransformConj (D.data (fun i => dz (b i)) i) =
      D.locMul b i - cauchyTransformConj (D.locDer b i) := by
  have hu := D.contDiff_locMul hb i
  have huc := D.hasCompactSupport_locMul b i
  have hdu : Continuous (dz (D.locMul b i)) := (contDiff_dz hu).continuous
  have hh := D.continuous_locDer hb i
  have hhc := D.hasCompactSupport_locDer b i
  have hdata := D.data_dz_eq hb hbX i
  have hdc : Continuous (D.data (fun i => dz (b i)) i) := by
    rw [hdata]
    exact hdu.sub hh
  have hdcs : HasCompactSupport (D.data (fun i => dz (b i)) i) := by
    rw [hdata]
    exact (hasCompactSupport_dz huc).sub hhc
  have hsum : D.data (fun i => dz (b i)) i + D.locDer b i = dz (D.locMul b i) := by
    rw [hdata]
    funext w
    simp
  have hadd := cauchyTransformConj_add_of_bdd hdc.aestronglyMeasurable
    (exists_bound_of_continuous_hasCompactSupport hdc hdcs) hdcs hh.aestronglyMeasurable
    (exists_bound_of_continuous_hasCompactSupport hh hhc) hhc
  rw [hsum] at hadd
  have hP : cauchyTransformConj (dz (D.locMul b i)) = D.locMul b i :=
    funext (huc.cauchyTransformConj_dz (hu.of_le (by simp)))
  rw [hP] at hadd
  rw [hadd, add_sub_cancel_right]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- A pointwise domination by `L |1_{slice} b_i|` gives an `L^r` bound by `‖b_i‖_{L^r(slice)}`. -/
theorem eLpNorm_le_of_le_indicator (hX : IsCompact X) {g : ℂ → ℂ} (hg : Continuous g)
    {b : ι → ℂ → ℂ} {i : ι} {L : ℝ}
    (h : ∀ w, ‖g w‖ ≤ L * ‖(F.coreSlice X i).indicator (b i) w‖) (r : ℝ≥0∞) :
    eLpNorm g r volume ≤ ENNReal.ofReal L * eLpNorm (b i) r (volume.restrict (F.coreSlice X i)) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict (F.isCompact_coreSlice hX i).measurableSet.nullMeasurableSet]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg.aestronglyMeasurable (Eventually.of_forall h) r

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- The domination for `g b_i` with `tsupport g ⊆ tsupport ρ̃_i`. -/
theorem norm_mul_le_indicator {b : ι → ℂ → ℂ}
    (hbX : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0)
    {i : ι} {g : ℂ → ℂ} (hg : tsupport g ⊆ tsupport (D.loc i)) {L : ℝ} (hL : ∀ w, ‖g w‖ ≤ L)
    (w : ℂ) : ‖g w * b i w‖ ≤ L * ‖(F.coreSlice X i).indicator (b i) w‖ := by
  by_cases hs : w ∈ F.coreSlice X i
  · rw [indicator_of_mem hs, norm_mul]
    exact mul_le_mul_of_nonneg_right (hL w) (norm_nonneg _)
  · by_cases hl : w ∈ tsupport (D.loc i)
    · rw [(D.eq_zero_of_mem_tsupport_loc hbX hl hs).self_of_nhds]
      have : 0 ≤ L := (norm_nonneg _).trans (hL w)
      simp
      positivity
    · have hgw : g w = 0 := image_eq_zero_of_notMem_tsupport fun h => hl (hg h)
      have : 0 ≤ L := (norm_nonneg _).trans (hL w)
      simp [hgw]
      positivity

variable [Fintype ι] [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- **The left estimate for the main term**: `‖Q ∂ b‖_{3/2} ≤ C (‖b‖_{3/2} + ‖b‖_1)` for families
smooth on the chart targets and vanishing near chart points over the complement of `X`. -/
theorem exists_lpNormOn_Q_dz_le (hX : IsCompact X) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b : ι → ℂ → ℂ, (∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target) →
      (∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) →
        F.lpNormOn X (3 / 2) (D.Q fun i => dz (b i)) ≤
          C * (F.lpNormOn X (3 / 2) b + F.lpNormOn X 1 b) := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_core (F := F)
  obtain ⟨L, hL0, hL⟩ := D.exists_loc_bound
  have hL' : ∀ i, ∃ L' : ℝ, ∀ w, ‖dz (D.loc i) w‖ ≤ L' := fun i =>
    exists_bound_of_continuous_hasCompactSupport (contDiff_dz (D.contDiff_loc i)).continuous
      (hasCompactSupport_dz (u := D.loc i) (hasCompactSupport_localPartition D.subordinate i))
  choose L' hL' using hL'
  obtain ⟨A, hA, hAb⟩ := planarL1Compact_cauchyTransformConj.bound R hR0
  obtain ⟨C, hC, hCb⟩ := D.exists_push_consts hX 0 1
  refine ⟨∑ j, ∑ i, C i j * (ENNReal.ofReal L + A * ENNReal.ofReal (L' i)), ?_,
    fun b hb hbX => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.mul_ne_top (hC i j) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
        ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top⟩)
  rw [lpNormOn, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Q_eq_patchOp, D.patchOp_apply, Finset.sum_mul]
  refine (eLpNorm_sum_le one_le_three_halves).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [D.cauchyTransformConj_data_dz hb hbX i]
  have hu := (D.contDiff_locMul hb i).continuous
  have hh := D.continuous_locDer hb i
  have hm : Measurable (D.locMul b i - cauchyTransformConj (D.locDer b i)) :=
    hu.measurable.sub (planarL1Compact_cauchyTransformConj.measurable _ hh.measurable)
  have hb1 : ∫⁻ w, ‖D.locDer b i w‖ₑ ≤
      ENNReal.ofReal (L' i) * eLpNorm (b i) 1 (volume.restrict (F.coreSlice X i)) := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
    exact eLpNorm_le_of_le_indicator hX hh
      (D.norm_mul_le_indicator hbX (tsupport_dz_subset _) (hL' i)) 1
  have hb2 : eLpNorm (D.locMul b i) (3 / 2) volume ≤
      ENNReal.ofReal L * eLpNorm (b i) (3 / 2) (volume.restrict (F.coreSlice X i)) :=
    eLpNorm_le_of_le_indicator hX hu (D.norm_mul_le_indicator hbX subset_rfl (hL i)) _
  calc eLpNorm (F.push 0 1 i (fun w => D.χ i w *
        (D.locMul b i - cauchyTransformConj (D.locDer b i)) w) j) (3 / 2)
        (volume.restrict (F.coreSlice X j))
      ≤ C i j * eLpNorm (D.locMul b i - cauchyTransformConj (D.locDer b i)) (3 / 2)
          (volume.restrict (tsupport (D.χ i))) := hCb i j _ hm
    _ ≤ C i j * (eLpNorm (D.locMul b i) (3 / 2) volume +
          eLpNorm (cauchyTransformConj (D.locDer b i)) (3 / 2)
            (volume.restrict (closedBall 0 R))) := by
        gcongr
        refine (eLpNorm_sub_le one_le_three_halves).trans (add_le_add ?_ ?_)
        · exact eLpNorm_mono_measure _ Measure.restrict_le_self
        · exact eLpNorm_mono_measure _ (Measure.restrict_mono (D.tsupport_χ_subset_ball hR i) le_rfl)
    _ ≤ C i j * (ENNReal.ofReal L * F.lpNormOn X (3 / 2) b +
          A * (ENNReal.ofReal (L' i) * F.lpNormOn X 1 b)) := by
        gcongr
        · exact hb2.trans (by gcongr; exact eLpNorm_le_lpNormOn X _ b i)
        · refine (hAb _ hh.measurable).trans ?_
          gcongr
          exact hb1.trans (by gcongr; exact eLpNorm_le_lpNormOn X _ b i)
    _ ≤ C i j * (ENNReal.ofReal L + A * ENNReal.ofReal (L' i)) *
          (F.lpNormOn X (3 / 2) b + F.lpNormOn X 1 b) := by
        rw [mul_assoc]
        gcongr
        rw [add_mul, ← mul_assoc]
        gcongr
        · exact le_self_add
        · exact le_add_self

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.data_dz_eq
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.cauchyTransformConj_data_dz
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_lpNormOn_Q_dz_le
