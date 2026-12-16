import CauchyOperatorCompact

/-!
# Local smoothness of the right inverse `S` of `∂̄` (Lemma "Global inverses", part 1)

For an open `V ⊆ interior X`, write `openSlice V i = target i ∩ (chart i).symm ⁻¹' V`.

* `ParametrixData.contDiff_dzbar_χ_mul_cauchyTransform_of_le`, `ParametrixData.contDiffOn_K_of_le` :
  the error operator `K` has `C^n` outputs on the chart targets for every `n : ℕ∞` (its kernel is
  smooth: the support of `∂̄ χ_i` is separated from the data).
* `ParametrixData.contDiffOn_P_openSlice` : `P` maps data `C^n` on the slices of `V` to outputs
  `C^n` there.
* `FiniteRankCorrection.contDiffOn_S` : **if `f` is `C^n` on the slices of `V`, so is `S f`**,
  for every `n : ℕ∞` (in particular `n = ∞`).
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-- The part of the target of chart `i` lying over a set `V ⊆ Y`. -/
def openSlice (V : Set Y) (i : ι) : Set ℂ :=
  (F.chart i).target ∩ (F.chart i).symm ⁻¹' V

variable {F}

theorem isOpen_openSlice {V : Set Y} (hV : IsOpen V) (i : ι) : IsOpen (F.openSlice V i) :=
  (F.chart i).continuousOn_symm.isOpen_inter_preimage (F.chart i).open_target hV

theorem openSlice_subset_interiorSlice {X V : Set Y} (hVX : V ⊆ interior X) (i : ι) :
    F.openSlice V i ⊆ F.interiorSlice X i :=
  fun _ hz => ⟨hz.1, hVX hz.2⟩

theorem transition_mem_openSlice {V : Set Y} {i j : ι} {z : ℂ} (hz : z ∈ F.overlap j i)
    (hzV : (F.chart j).symm z ∈ V) : F.transition j i z ∈ F.openSlice V i := by
  refine ⟨F.transition_mem_target hz, ?_⟩
  rw [Set.mem_preimage, F.symm_transition hz]
  exact hzV

namespace ParametrixData

variable {X : Set Y} (D : F.ParametrixData X)

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- The chart-`i` integrand `(∂̄ χ_i) · L(data)` of `K` is `C^n` on the whole plane. -/
theorem contDiff_dzbar_χ_mul_cauchyTransform_of_le (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) (n : ℕ∞) :
    ContDiff ℝ n (fun w => dzbar (D.χ i) w * cauchyTransform (D.data f i) w) := by
  set V : Set ℂ := (tsupport (D.loc i))ᶜ with hVdef
  have hV : IsOpen V := (isClosed_tsupport _).isOpen_compl
  have hdata : ContDiffOn ℝ (n : WithTop ℕ∞) (D.data f i) V := by
    refine (contDiffOn_const (c := (0 : ℂ))).congr fun w hw => ?_
    have h0 : D.loc i w = 0 := image_eq_zero_of_notMem_tsupport hw
    by_cases hws : w ∈ F.coreSlice X i
    · simp [data, indicator_of_mem hws, h0]
    · simp [data, indicator_of_notMem hws]
  have hL : ContDiffOn ℝ (n : WithTop ℕ∞) (cauchyTransform (D.data f i)) V :=
    contDiffOn_cauchyTransform (D.integrable_data hX hcont) (D.bdd_data hX hcont)
      (D.hasCompactSupport_data hX f i) hV hdata
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ V
  · exact ((contDiff_dzbar (D.contDiff_χ i)).of_le (by exact_mod_cast le_top)).contDiffAt.mul
      (hL.contDiffAt (hV.mem_nhds hw))
  · have hwU : w ∈ D.U i := D.partitionChartSupport_subset_U i
      (tsupport_localPartition_subset D.subordinate i (not_not.1 hw))
    refine (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(D.isOpen_U i).mem_nhds hwU] with x hx
    simp [D.dzbar_χ_eq_zero_of_mem_U hx]

variable [Fintype ι]

/-- **`K f` is `C^n` on every chart target** for data continuous on the core slices. -/
theorem contDiffOn_K_of_le (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) (n : ℕ∞) (j : ι) :
    ContDiffOn ℝ n (D.K f j) (F.chart j).target := by
  have h : D.K f j = fun z => ∑ i, F.push 0 1 i
      (fun w => dzbar (D.χ i) w * cauchyTransform (D.data f i) w) j z :=
    funext fun z => D.K_apply f j z
  rw [h]
  exact ContDiffOn.sum fun i _ => F.contDiffOn_push 0 1 ((D.hasCompactSupport_dzbar_χ i).mul_right)
    ((tsupport_mul_subset_left).trans (D.tsupport_dzbar_χ_subset_target i))
    (D.contDiff_dzbar_χ_mul_cauchyTransform_of_le hX (hcont i) n).contDiffOn j

/-- **`P` preserves local smoothness**: for data continuous on the core slices and `C^n` on the
slices of an open `V ⊆ interior X`, `P f` is `C^n` on the slices of `V`. -/
theorem contDiffOn_P_openSlice (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {V : Set Y} (hV : IsOpen V)
    (hVX : V ⊆ interior X) {n : ℕ∞} (hsmooth : ∀ i, ContDiffOn ℝ n (f i) (F.openSlice V i))
    (j : ι) : ContDiffOn ℝ n (D.P f j) (F.openSlice V j) := by
  have hdata : ∀ i, ContDiffOn ℝ n (D.data f i) (F.openSlice V i) := fun i =>
    (((D.contDiff_loc i).of_le (by exact_mod_cast le_top)).contDiffOn.mul (hsmooth i)).congr
      fun _ hw => D.data_eq_of_mem_interiorSlice f (openSlice_subset_interiorSlice hVX i hw)
  have hL : ∀ i, ContDiffOn ℝ n (cauchyTransform (D.data f i)) (F.openSlice V i) := fun i =>
    contDiffOn_cauchyTransform (D.integrable_data hX (hcont i)) (D.bdd_data hX (hcont i))
      (D.hasCompactSupport_data hX f i) (isOpen_openSlice hV i) (hdata i)
  have hP : D.P f j = fun z => ∑ i, F.push 0 0 i
      (fun w => D.χ i w * cauchyTransform (D.data f i) w) j z :=
    funext fun z => D.P_apply f j z
  rw [hP]
  refine ContDiffOn.sum fun i _ => ?_
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hzi : z ∈ F.overlap j i
  · have hw := transition_mem_openSlice hzi hz.2
    exact F.contDiffAt_push_of_mem 0 0 hzi
      ((((D.contDiff_χ i).of_le (by exact_mod_cast le_top)).contDiffAt).mul
        ((hL i).contDiffAt ((isOpen_openSlice hV i).mem_nhds hw)))
  · exact (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq
      (F.push_eventuallyEq_zero 0 0 (D.hasCompactSupport_χ i).mul_right
        ((tsupport_mul_subset_left).trans (D.tsupport_χ_subset_target i)) hz.1 hzi)

namespace FiniteRankCorrection

variable {D} (R : D.FiniteRankCorrection)

/-- **Local smoothness of `S`**: if `f` is continuous on the core slices and `C^n` on the slices of
an open `V ⊆ interior X`, then `S f` is `C^n` on the slices of `V`. -/
theorem contDiffOn_S (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {V : Set Y} (hV : IsOpen V)
    (hVX : V ⊆ interior X) {n : ℕ∞} (hsmooth : ∀ i, ContDiffOn ℝ n (f i) (F.openSlice V i))
    (j : ι) : ContDiffOn ℝ n (R.S hX f j) (F.openSlice V j) := by
  have hH : ∀ i, ContDiffOn ℝ n (R.H (R.solve hX f) i) (F.chart i).target := fun i =>
    (D.contDiffOn_K_of_le hX (continuousOn_sliceExt _) n i).sub
      (((F.dbar (R.B (R.solve hX f))).2.2 i).of_le (by exact_mod_cast le_top))
  have hG : ∀ i, ContDiffOn ℝ n (R.G hX f i) (F.openSlice V i) := fun i =>
    (hsmooth i).sub ((hH i).mono inter_subset_left)
  have hS : R.S hX f j = D.P (R.G hX f) j -
      ((R.B (R.G hX f) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j := rfl
  rw [hS]
  exact (D.contDiffOn_P_openSlice hX (R.continuousOn_G hX hcont) hV hVX hG j).sub
    ((((R.B (R.G hX f)).2.2 j).of_le (by exact_mod_cast le_top)).mono inter_subset_left)

/-- Local smoothness of `S` over `interior X`. -/
theorem contDiffOn_S_interiorSlice (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {n : ℕ∞}
    (hsmooth : ∀ i, ContDiffOn ℝ n (f i) (F.interiorSlice X i)) (j : ι) :
    ContDiffOn ℝ n (R.S hX f j) (F.interiorSlice X j) :=
  R.contDiffOn_S hX hcont isOpen_interior subset_rfl hsmooth j

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.contDiffOn_K_of_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.contDiffOn_P_openSlice
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.contDiffOn_S
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.contDiffOn_S_interiorSlice
