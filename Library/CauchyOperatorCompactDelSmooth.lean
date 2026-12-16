import CauchyOperatorCompactSmooth
import CauchyOperatorCompactDel

/-!
# Local smoothness of the right inverse `T` of `∂` (Lemma "Global inverses", part 1)

The `∂` analogue of `CauchyOperatorCompactSmooth`:
* `ParametrixData.contDiffOn_J_of_le` : `J` has `C^n` outputs on the chart targets;
* `ParametrixData.contDiffOn_Q_openSlice` : `Q` preserves `C^n` regularity on the slices of an
  open `V ⊆ interior X`;
* `FiniteRankCorrectionDel.contDiffOn_S` : **if `f` is `C^n` on the slices of `V`, so is `T f`**.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

namespace ParametrixData

variable {X : Set Y} (D : F.ParametrixData X)

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- The chart-`i` integrand `(∂ χ_i) · L̄(data)` of `J` is `C^n` on the whole plane. -/
theorem contDiff_dz_χ_mul_cauchyTransformConj_of_le (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) (n : ℕ∞) :
    ContDiff ℝ n (fun w => dz (D.χ i) w * cauchyTransformConj (D.data f i) w) := by
  set V : Set ℂ := (tsupport (D.loc i))ᶜ with hVdef
  have hV : IsOpen V := (isClosed_tsupport _).isOpen_compl
  have hdata : ContDiffOn ℝ (n : WithTop ℕ∞) (D.data f i) V := by
    refine (contDiffOn_const (c := (0 : ℂ))).congr fun w hw => ?_
    have h0 : D.loc i w = 0 := image_eq_zero_of_notMem_tsupport hw
    by_cases hws : w ∈ F.coreSlice X i
    · simp [data, indicator_of_mem hws, h0]
    · simp [data, indicator_of_notMem hws]
  have hL : ContDiffOn ℝ (n : WithTop ℕ∞) (cauchyTransformConj (D.data f i)) V :=
    contDiffOn_cauchyTransformConj (D.integrable_data hX hcont) (D.bdd_data hX hcont)
      (D.hasCompactSupport_data hX f i) hV hdata
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ V
  · exact ((contDiff_dz (D.contDiff_χ i)).of_le (by exact_mod_cast le_top)).contDiffAt.mul
      (hL.contDiffAt (hV.mem_nhds hw))
  · have hwU : w ∈ D.U i := D.partitionChartSupport_subset_U i
      (tsupport_localPartition_subset D.subordinate i (not_not.1 hw))
    refine (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(D.isOpen_U i).mem_nhds hwU] with x hx
    simp [D.dz_χ_eq_zero_of_mem_U hx]

variable [Fintype ι]

/-- **`J f` is `C^n` on every chart target** for data continuous on the core slices. -/
theorem contDiffOn_J_of_le (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) (n : ℕ∞) (j : ι) :
    ContDiffOn ℝ n (D.J f j) (F.chart j).target := by
  have h : D.J f j = fun z => ∑ i, F.push 1 1 i
      (fun w => dz (D.χ i) w * cauchyTransformConj (D.data f i) w) j z :=
    funext fun z => D.J_apply f j z
  rw [h]
  exact ContDiffOn.sum fun i _ => F.contDiffOn_push 1 1 ((D.hasCompactSupport_dz_χ i).mul_right)
    ((tsupport_mul_subset_left).trans (D.tsupport_dz_χ_subset_target i))
    (D.contDiff_dz_χ_mul_cauchyTransformConj_of_le hX (hcont i) n).contDiffOn j

/-- **`Q` preserves local smoothness**: for data continuous on the core slices and `C^n` on the
slices of an open `V ⊆ interior X`, `Q f` is `C^n` on the slices of `V`. -/
theorem contDiffOn_Q_openSlice (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {V : Set Y} (hV : IsOpen V)
    (hVX : V ⊆ interior X) {n : ℕ∞} (hsmooth : ∀ i, ContDiffOn ℝ n (f i) (F.openSlice V i))
    (j : ι) : ContDiffOn ℝ n (D.Q f j) (F.openSlice V j) := by
  have hdata : ∀ i, ContDiffOn ℝ n (D.data f i) (F.openSlice V i) := fun i =>
    (((D.contDiff_loc i).of_le (by exact_mod_cast le_top)).contDiffOn.mul (hsmooth i)).congr
      fun _ hw => D.data_eq_of_mem_interiorSlice f (openSlice_subset_interiorSlice hVX i hw)
  have hL : ∀ i, ContDiffOn ℝ n (cauchyTransformConj (D.data f i)) (F.openSlice V i) := fun i =>
    contDiffOn_cauchyTransformConj (D.integrable_data hX (hcont i)) (D.bdd_data hX (hcont i))
      (D.hasCompactSupport_data hX f i) (isOpen_openSlice hV i) (hdata i)
  have hP : D.Q f j = fun z => ∑ i, F.push 0 1 i
      (fun w => D.χ i w * cauchyTransformConj (D.data f i) w) j z :=
    funext fun z => D.Q_apply f j z
  rw [hP]
  refine ContDiffOn.sum fun i _ => ?_
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hzi : z ∈ F.overlap j i
  · have hw := transition_mem_openSlice hzi hz.2
    exact F.contDiffAt_push_of_mem 0 1 hzi
      ((((D.contDiff_χ i).of_le (by exact_mod_cast le_top)).contDiffAt).mul
        ((hL i).contDiffAt ((isOpen_openSlice hV i).mem_nhds hw)))
  · exact (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
      (F.push_eventuallyEq_zero 0 1 (D.hasCompactSupport_χ i).mul_right
        ((tsupport_mul_subset_left).trans (D.tsupport_χ_subset_target i)) hz.1 hzi)

namespace FiniteRankCorrectionDel

variable {D} (R : D.FiniteRankCorrectionDel)

/-- **Local smoothness of `T`**: if `f` is continuous on the core slices and `C^n` on the slices of
an open `V ⊆ interior X`, then `T f` is `C^n` on the slices of `V`. -/
theorem contDiffOn_S (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {V : Set Y} (hV : IsOpen V)
    (hVX : V ⊆ interior X) {n : ℕ∞} (hsmooth : ∀ i, ContDiffOn ℝ n (f i) (F.openSlice V i))
    (j : ι) : ContDiffOn ℝ n (R.S hX f j) (F.openSlice V j) := by
  have hH : ∀ i, ContDiffOn ℝ n (R.H (R.solve hX f) i) (F.chart i).target := fun i =>
    (D.contDiffOn_J_of_le hX (continuousOn_sliceExt _) n i).sub
      (((F.del (R.B (R.solve hX f))).2.2 i).of_le (by exact_mod_cast le_top))
  have hG : ∀ i, ContDiffOn ℝ n (R.G hX f i) (F.openSlice V i) := fun i =>
    (hsmooth i).sub ((hH i).mono inter_subset_left)
  have hS : R.S hX f j = D.Q (R.G hX f) j -
      ((R.B (R.G hX f) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j := rfl
  rw [hS]
  exact (D.contDiffOn_Q_openSlice hX (R.continuousOn_G hX hcont) hV hVX hG j).sub
    ((((R.B (R.G hX f)).2.2 j).of_le (by exact_mod_cast le_top)).mono inter_subset_left)

/-- Local smoothness of `T` over `interior X`. -/
theorem contDiffOn_S_interiorSlice (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {n : ℕ∞}
    (hsmooth : ∀ i, ContDiffOn ℝ n (f i) (F.interiorSlice X i)) (j : ι) :
    ContDiffOn ℝ n (R.S hX f j) (F.interiorSlice X j) :=
  R.contDiffOn_S hX hcont isOpen_interior subset_rfl hsmooth j

end FiniteRankCorrectionDel

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.contDiffOn_J_of_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.contDiffOn_Q_openSlice
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.contDiffOn_S
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.contDiffOn_S_interiorSlice
