import CauchyParametrixData
import CauchyTransformSmoothConj

/-!
# The patched Cauchy operator for `∂̄` and its smoothing error

Let `D : F.ParametrixData X` (partition `ρ`, cutoffs `χ`). For a `(0,1)`-form coefficient family
`f`, with chart-`i` data `h_i = 1_{coreSlice X i} · ρ̃_i · f_i` (`ρ̃_i = D.loc i`, the chart
coefficient of `ρ i`):

* `ParametrixData.P f = ∑ i, push₀₀ i (χ_i · L h_i)` (a function, `L = cauchyTransform`);
* `ParametrixData.K f = ∑ i, push₀₁ i ((∂̄ χ_i) · L h_i)` (a `(0,1)`-form).

Main results:
* `ParametrixData.dzbar_P_apply` : `∂̄ (P f) = f + K f` in chart `j` over `interior X`, for `f`
  in `formSpace 0 1` continuous on the core slices and `C^1` over `interior X`.
* `ParametrixData.continuousOn_kernel`, `ParametrixData.K_apply_eq_integral` : `K` is an integral
  operator `(K f)_j z = ∑ i, ∫ k_{ij}(z, ζ) 1_{coreSlice X i}(ζ) f_i(ζ) dζ` whose kernel is
  continuous on `target j × ℂ` (the support of `∂̄ χ_i` is separated from that of `ρ̃_i`).
* `ParametrixData.exists_supNormOn_K_le` : `supNormOn X (K f) ≤ c · supNormOn X f`.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

theorem dzbar_sum {ι : Type*} {s : Finset ι} {g : ι → ℂ → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    dzbar (fun w => ∑ i ∈ s, g i w) z = ∑ i ∈ s, dzbar (g i) z := by
  simp only [dzbar, conjWirtingerDeriv_fun_sum h, _root_.sum_apply]

theorem contDiff_dzbar {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dzbar f) :=
  contDiffOn_univ.1 (contDiffOn_dzbar hf.contDiffOn isOpen_univ)

theorem dzbar_eq_zero_of_eventuallyEq_const {f : ℂ → ℂ} {z c : ℂ}
    (h : f =ᶠ[𝓝 z] fun _ => c) : dzbar f z = 0 := by
  rw [dzbar_congr h]
  simp [dzbar]

namespace HolChartFamily

namespace ParametrixData

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι} {X : Set Y} (D : F.ParametrixData X)

/-! ### The cutoffs -/

/-- The chart-`i` coefficient of `ρ i`, extended by zero. -/
abbrev loc (i : ι) : ℂ → ℂ := F.localPartition D.ρ i

theorem tsupport_χ_subset_target (i : ι) : tsupport (D.χ i) ⊆ (F.chart i).target :=
  (D.tsupport_χ i).trans (interior_subset.trans (F.core_subset_target i))

theorem dzbar_χ_eq_zero_of_mem_U {i : ι} {w : ℂ} (hw : w ∈ D.U i) : dzbar (D.χ i) w = 0 :=
  dzbar_eq_zero_of_eventuallyEq_const (c := 1)
    (Filter.eventually_of_mem ((D.isOpen_U i).mem_nhds hw) (D.χ_eq_one i))

theorem dzbar_χ_eq_zero_of_notMem {i : ι} {w : ℂ} (hw : w ∉ tsupport (D.χ i)) :
    dzbar (D.χ i) w = 0 :=
  dzbar_eq_zero_of_eventuallyEq_const (c := 0) (notMem_tsupport_iff_eventuallyEq.1 hw)

/-- `∂̄ χ_i` vanishes on the open set where `χ_i = 1`. -/
theorem tsupport_dzbar_χ_subset_compl (i : ι) : tsupport (dzbar (D.χ i)) ⊆ (D.U i)ᶜ :=
  closure_minimal (fun _ hw hU => hw (D.dzbar_χ_eq_zero_of_mem_U hU)) (D.isOpen_U i).isClosed_compl

theorem tsupport_dzbar_χ_subset (i : ι) : tsupport (dzbar (D.χ i)) ⊆ tsupport (D.χ i) :=
  closure_minimal (fun _ hw => by_contra fun h => hw (D.dzbar_χ_eq_zero_of_notMem h))
    (isClosed_tsupport _)

theorem hasCompactSupport_dzbar_χ (i : ι) : HasCompactSupport (dzbar (D.χ i)) :=
  IsCompact.of_isClosed_subset (D.hasCompactSupport_χ i) (isClosed_tsupport _)
    (D.tsupport_dzbar_χ_subset i)

theorem tsupport_dzbar_χ_subset_target (i : ι) :
    tsupport (dzbar (D.χ i)) ⊆ (F.chart i).target :=
  (D.tsupport_dzbar_χ_subset i).trans (D.tsupport_χ_subset_target i)

theorem χ_mul_loc (i : ι) (w : ℂ) : D.χ i w * D.loc i w = D.loc i w := by
  by_cases h : D.loc i w = 0
  · rw [h, mul_zero]
  · rw [D.χ_eq_one i (D.partitionChartSupport_subset_U i (support_localPartition_subset i h)),
      Pi.one_apply, one_mul]

/-! ### Chart data and the operators -/

/-- The chart-`i` data `1_{coreSlice X i} · ρ̃_i · f_i` fed to the planar Cauchy transform. -/
def data (f : ι → ℂ → ℂ) (i : ι) : ℂ → ℂ :=
  (F.coreSlice X i).indicator fun w => D.loc i w * f i w

theorem data_eq_mul_indicator (f : ι → ℂ → ℂ) (i : ι) (w : ℂ) :
    D.data f i w = D.loc i w * (F.coreSlice X i).indicator (f i) w :=
  indicator_mul_right _ _ _

theorem χ_mul_data (f : ι → ℂ → ℂ) (i : ι) (w : ℂ) :
    D.χ i w * D.data f i w = D.data f i w := by
  rw [data_eq_mul_indicator, ← mul_assoc, χ_mul_loc]

variable [Fintype ι]

/-- **The patched Cauchy operator** `P f = ∑ i, χ_i · L (ρ_i f_i 1_X)`, as a coefficient family of
functions. -/
def P (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  ∑ i, F.push 0 0 i fun w => D.χ i w * cauchyTransform (D.data f i) w

/-- **The error operator** `K f = ∑ i, (∂̄ χ_i) · L (ρ_i f_i 1_X)`, as a coefficient family of
`(0,1)`-forms. -/
def K (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  ∑ i, F.push 0 1 i fun w => dzbar (D.χ i) w * cauchyTransform (D.data f i) w

theorem P_apply (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    D.P f j z = ∑ i, F.push 0 0 i (fun w => D.χ i w * cauchyTransform (D.data f i) w) j z := by
  simp [P, Finset.sum_apply]

theorem K_apply (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    D.K f j z = ∑ i, F.push 0 1 i (fun w => dzbar (D.χ i) w *
      cauchyTransform (D.data f i) w) j z := by
  simp [K, Finset.sum_apply]

theorem P_mem [IsManifold 𝓘(ℂ, ℂ) 1 Y] (f : ι → ℂ → ℂ) : D.P f ∈ F.formSpace 0 0 :=
  Submodule.sum_mem _ fun i _ => F.push_mem 0 0 i _

theorem K_mem [IsManifold 𝓘(ℂ, ℂ) 1 Y] (f : ι → ℂ → ℂ) : D.K f ∈ F.formSpace 0 1 :=
  Submodule.sum_mem _ fun i _ => F.push_mem 0 1 i _

/-! ### Regularity of the chart data -/

variable [T2Space Y]

omit [Fintype ι] [T2Space Y] in
theorem data_eq_of_mem_interiorSlice (f : ι → ℂ → ℂ) {i : ι} {w : ℂ}
    (hw : w ∈ F.interiorSlice X i) : D.data f i w = D.loc i w * f i w := by
  by_cases hwc : w ∈ F.core i
  · exact indicator_of_mem (s := F.coreSlice X i) ⟨hwc, interior_subset (s := X) hw.2⟩ _
  · have h0 : D.loc i w = 0 := notMem_support.1 fun h => hwc (interior_subset
      (partitionChartSupport_subset D.subordinate i (support_localPartition_subset i h)))
    rw [h0, zero_mul]
    exact indicator_of_notMem (s := F.coreSlice X i) (fun h => hwc h.1) _

omit [Fintype ι] in
theorem hasCompactSupport_data (hX : IsCompact X) (f : ι → ℂ → ℂ) (i : ι) :
    HasCompactSupport (D.data f i) :=
  HasCompactSupport.intro (F.isCompact_coreSlice hX i) fun _ hw => indicator_of_notMem hw _

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

omit [Fintype ι] in
theorem contDiff_loc (i : ι) : ContDiff ℝ ∞ (D.loc i) :=
  contDiff_localPartition D.subordinate i

omit [Fintype ι] in
theorem continuousOn_loc_mul {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) :
    ContinuousOn (fun w => D.loc i w * f i w) (F.coreSlice X i) :=
  (D.contDiff_loc i).continuous.continuousOn.mul hcont

omit [Fintype ι] in
theorem integrable_data (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) : Integrable (D.data f i) :=
  (integrable_indicator_iff (F.isCompact_coreSlice hX i).measurableSet).2
    ((D.continuousOn_loc_mul hcont).integrableOn_compact (F.isCompact_coreSlice hX i))

omit [Fintype ι] in
theorem bdd_data (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) : ∃ C, ∀ w, ‖D.data f i w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (F.isCompact_coreSlice hX i).exists_bound_of_continuousOn
    (D.continuousOn_loc_mul hcont)
  refine ⟨max C 0, fun w => ?_⟩
  by_cases hw : w ∈ F.coreSlice X i
  · rw [data, indicator_of_mem hw]
    exact (hC w hw).trans (le_max_left _ _)
  · rw [data, indicator_of_notMem hw, norm_zero]
    exact le_max_right _ _

omit [Fintype ι] in
theorem contDiffOn_data {f : ι → ℂ → ℂ} {i : ι}
    (hsmooth : ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) :
    ContDiffOn ℝ 1 (D.data f i) (F.interiorSlice X i) :=
  (((D.contDiff_loc i).of_le (by simp)).contDiffOn.mul hsmooth).congr fun _ hw =>
    D.data_eq_of_mem_interiorSlice f hw

/-! ### The identity `∂̄ P = I + K` over `interior X` -/

/-- **The local formula corrected**: `∂̄ (P f) = f + K f` in chart `j` at every point over
`interior X`, for `(0,1)`-forms `f` continuous on the core slices and `C^1` over `interior X`. -/
theorem dzbar_P_apply [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hf : f ∈ F.formSpace 0 1) (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hsmooth : ∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) (hzX : (F.chart j).symm z ∈ interior X) :
    dzbar (D.P f j) z = f j z + D.K f j z := by
  set g : ι → ℂ → ℂ := fun i w => D.χ i w * cauchyTransform (D.data f i) w with hg
  have hL : ∀ i, ContDiffOn ℝ 1 (cauchyTransform (D.data f i)) (F.interiorSlice X i) := fun i =>
    contDiffOn_cauchyTransform (D.integrable_data hX (hcont i)) (D.bdd_data hX (hcont i))
      (D.hasCompactSupport_data hX f i) (F.isOpen_interiorSlice X i) (D.contDiffOn_data (hsmooth i))
  have hgc : ∀ i, HasCompactSupport (g i) := fun i => (D.hasCompactSupport_χ i).mul_right
  have hgt : ∀ i, tsupport (g i) ⊆ (F.chart i).target := fun i =>
    (tsupport_mul_subset_left).trans (D.tsupport_χ_subset_target i)
  have hχd : ∀ i w, DifferentiableAt ℝ (D.χ i) w := fun i w =>
    (D.contDiff_χ i).differentiable (by simp) w
  have hLd : ∀ i, ∀ w ∈ F.interiorSlice X i,
      DifferentiableAt ℝ (cauchyTransform (D.data f i)) w := fun i w hw =>
    ((hL i).contDiffAt ((F.isOpen_interiorSlice X i).mem_nhds hw)).differentiableAt (by simp)
  have hgd : ∀ i, z ∈ F.overlap j i → DifferentiableAt ℝ (g i) (F.transition j i z) :=
    fun i hzi => (hχd i _).mul (hLd i _ (F.transition_mem_interiorSlice hzi hzX))
  have hP : D.P f j = fun w => ∑ i, F.push 0 0 i (g i) j w := by
    funext w; rw [P_apply]
  rw [hP, dzbar_sum fun i _ => F.differentiableAt_push 0 0 (hgc i) (hgt i) hz (hgd i)]
  have hterm : ∀ i, dzbar (F.push 0 0 i (g i) j) z =
      F.partitionCoeff D.ρ i j z * f j z +
        F.push 0 1 i (fun w => dzbar (D.χ i) w * cauchyTransform (D.data f i) w) j z := by
    intro i
    rw [F.dzbar_push (hgc i) (hgt i) hz (hgd i)]
    by_cases hzi : z ∈ F.overlap j i
    · have hw := F.transition_mem_interiorSlice hzi hzX
      have hd : dzbar (g i) (F.transition j i z) = D.data f i (F.transition j i z) +
          dzbar (D.χ i) (F.transition j i z) *
            cauchyTransform (D.data f i) (F.transition j i z) := by
        rw [hg, dzbar_mul (hχd i _) (hLd i _ hw)]
        have h1 : dzbar (cauchyTransform (D.data f i)) (F.transition j i z) =
            D.data f i (F.transition j i z) :=
          conjWirtingerDeriv_cauchyTransform_apply_one (D.integrable_data hX (hcont i))
            (D.bdd_data hX (hcont i)) (D.hasCompactSupport_data hX f i)
            (F.isOpen_interiorSlice X i) (D.contDiffOn_data (hsmooth i)) hw
        rw [h1, χ_mul_data]
      rw [F.push_of_mem 0 1 _ hzi, F.push_of_mem 0 1 _ hzi, hd,
        D.data_eq_of_mem_interiorSlice f hw, loc, localPartition_of_mem (F.transition_mem_target hzi),
        F.symm_transition hzi, hf j i z hzi]
      simp only [partitionCoeff, ofFun]
      ring
    · rw [F.push_of_notMem 0 1 _ hzi, F.push_of_notMem 0 1 _ hzi]
      simp only [partitionCoeff, ofFun, partition_eq_zero_of_notMem_overlap D.subordinate hzi hz]
      simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul,
    F.partitionCoeff_sum D.ρ (interior_subset (D.subset_interior_nbhd (interior_subset hzX))),
    one_mul, K_apply]

/-- `∂̄ (P f) = f + K f` over `interior X` for smooth `(0,1)`-forms. -/
theorem dzbar_P_apply_of_smooth [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X)
    {f : ι → ℂ → ℂ} (hf : f ∈ F.smoothFormSpace 0 1) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) (hzX : (F.chart j).symm z ∈ interior X) :
    dzbar (D.P f j) z = f j z + D.K f j z :=
  D.dzbar_P_apply hX hf.1
    (fun i => (hf.2 i).continuousOn.mono (F.coreSlice_subset_target X i))
    (fun i => ((hf.2 i).of_le (by simp)).mono inter_subset_left) hz hzX

/-! ### The kernel of `K` -/

/-- The separated kernel `(∂̄ χ_i)(w) (w - ζ)⁻¹ ρ̃_i(ζ)` in chart `i`. -/
def sepKernel (i : ι) (p : ℂ × ℂ) : ℂ := dzbar (D.χ i) p.1 * (p.1 - p.2)⁻¹ * D.loc i p.2

omit [Fintype ι] in
/-- The separated kernel is continuous on `ℂ × ℂ`: near the diagonal one of the two cutoff factors
vanishes. -/
theorem continuous_sepKernel (i : ι) : Continuous (D.sepKernel i) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, ζ⟩
  have hdχ : Continuous (dzbar (D.χ i)) := (contDiff_dzbar (D.contDiff_χ i)).continuous
  have hloc : Continuous (D.loc i) := (D.contDiff_loc i).continuous
  by_cases hwζ : w = ζ
  · subst hwζ
    by_cases hw : w ∈ tsupport (dzbar (D.χ i))
    · have hζ : w ∉ tsupport (D.loc i) := fun h => D.tsupport_dzbar_χ_subset_compl i hw
        (D.partitionChartSupport_subset_U i (tsupport_localPartition_subset D.subordinate i h))
      have hev : (fun _ : ℂ × ℂ => (0 : ℂ)) =ᶠ[𝓝 (w, w)] D.sepKernel i := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hζ).prod_inr_nhds w] with p hp
        simp [sepKernel, hp]
      exact continuousAt_const.congr hev
    · have hev : (fun _ : ℂ × ℂ => (0 : ℂ)) =ᶠ[𝓝 (w, w)] D.sepKernel i := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hw).prod_inl_nhds w] with p hp
        simp [sepKernel, hp]
      exact continuousAt_const.congr hev
  · unfold sepKernel
    exact ((hdχ.continuousAt.comp continuous_fst.continuousAt).mul
      ((continuous_fst.continuousAt.sub continuous_snd.continuousAt).inv₀
        (sub_ne_zero.2 hwζ))).mul (hloc.continuousAt.comp continuous_snd.continuousAt)

/-- **The kernel of `K`** from chart `i` (source point `ζ`) to chart `j` (target point `z`). -/
def kernel (i j : ι) (z ζ : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * F.push 0 1 i (fun w => D.sepKernel i (w, ζ)) j z

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y]

omit [Fintype ι] in
/-- **Continuity of the kernel** on `target j × ℂ`. -/
theorem continuousOn_kernel (i j : ι) :
    ContinuousOn (fun p : ℂ × ℂ => D.kernel i j p.1 p.2) ((F.chart j).target ×ˢ univ) := by
  rintro ⟨z, ζ⟩ ⟨hz, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hzi : z ∈ F.overlap j i
  · have hev : (fun p : ℂ × ℂ => (Real.pi : ℂ)⁻¹ * (D.sepKernel i (F.transition j i p.1, p.2) *
        deriv (F.transition j i) p.1 ^ 0 * conj (deriv (F.transition j i) p.1) ^ 1)) =ᶠ[𝓝 (z, ζ)]
        fun p => D.kernel i j p.1 p.2 := by
      filter_upwards [Filter.Eventually.prod_inl_nhds (p := (· ∈ F.overlap j i))
        ((F.isOpen_overlap j i).mem_nhds hzi) ζ] with p hp
      rw [kernel, F.push_of_mem 0 1 _ hp]
    refine ContinuousAt.congr ?_ hev
    have hτ : ContinuousAt (F.transition j i ∘ Prod.fst) (z, ζ) :=
      ContinuousAt.comp (g := F.transition j i) (f := Prod.fst)
        (F.contDiffAt_transition hzi (n := 0)).continuousAt continuous_fst.continuousAt
    have hτ' : ContinuousAt (deriv (F.transition j i) ∘ Prod.fst) (z, ζ) :=
      ContinuousAt.comp (g := deriv (F.transition j i)) (f := Prod.fst)
        (F.contDiffAt_deriv_transition hzi (n := 0)).continuousAt continuous_fst.continuousAt
    exact continuousAt_const.mul ((((D.continuous_sepKernel i).continuousAt.comp
      (hτ.prodMk continuous_snd.continuousAt)).mul (hτ'.pow 0)).mul
        ((continuous_conj.continuousAt.comp hτ').pow 1))
  · have hT := F.eventually_transition_notMem (D.hasCompactSupport_dzbar_χ i)
      (D.tsupport_dzbar_χ_subset_target i) hz hzi
    have hev : (fun _ : ℂ × ℂ => (0 : ℂ)) =ᶠ[𝓝 (z, ζ)] fun p => D.kernel i j p.1 p.2 := by
      filter_upwards [hT.prod_inl_nhds ζ] with p hp
      by_cases hpi : p.1 ∈ F.overlap j i
      · rw [kernel, F.push_of_mem 0 1 _ hpi, sepKernel,
          image_eq_zero_of_notMem_tsupport (hp hpi)]
        simp
      · rw [kernel, F.push_of_notMem 0 1 _ hpi]
        simp
    exact continuousAt_const.congr hev

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y] in
/-- **`K` is an integral operator** with kernel `kernel i j`. -/
theorem K_apply_eq_integral (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    D.K f j z = ∑ i, ∫ ζ, D.kernel i j z ζ * (F.coreSlice X i).indicator (f i) ζ := by
  rw [K_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hzi : z ∈ F.overlap j i
  · rw [F.push_of_mem 0 1 _ hzi]
    have h : ∀ ζ, D.kernel i j z ζ * (F.coreSlice X i).indicator (f i) ζ =
        ((Real.pi : ℂ)⁻¹ * dzbar (D.χ i) (F.transition j i z) *
          deriv (F.transition j i) z ^ 0 * conj (deriv (F.transition j i) z) ^ 1) *
          ((F.transition j i z - ζ)⁻¹ * D.data f i ζ) := by
      intro ζ
      rw [kernel, F.push_of_mem 0 1 _ hzi, sepKernel, data_eq_mul_indicator]
      ring
    simp_rw [h, integral_const_mul, cauchyTransform_apply, smul_eq_mul]
    ring
  · rw [F.push_of_notMem 0 1 _ hzi]
    simp [kernel, F.push_of_notMem 0 1 _ hzi]

/-- **Sup-norm bound for `K`**: there is a finite constant `c` with
`supNormOn X (K f) ≤ c · supNormOn X f` for every coefficient family `f`. -/
theorem exists_supNormOn_K_le :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, F.supNormOn X (D.K f) ≤ c * F.supNormOn X f := by
  have hM : ∀ i j, ∃ M, ∀ p ∈ F.core j ×ˢ F.core i, ‖D.kernel i j p.1 p.2‖ ≤ M := fun i j =>
    ((F.isCompact_core j).prod (F.isCompact_core i)).exists_bound_of_continuousOn
      ((D.continuousOn_kernel i j).mono (prod_mono (F.core_subset_target j) (subset_univ _)))
  choose M hM using hM
  refine ⟨∑ j, ∑ i, ENNReal.ofReal (M i j) * volume (F.core i), ?_, fun f => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (F.isCompact_core i).measure_ne_top
  refine supNormOn_le_iff.2 fun j z hz => ?_
  have hpt : ∀ i ζ, ‖D.kernel i j z ζ * (F.coreSlice X i).indicator (f i) ζ‖ₑ ≤
      (F.core i).indicator (fun _ => ENNReal.ofReal (M i j) * F.supNormOn X f) ζ := by
    intro i ζ
    by_cases hζ : ζ ∈ F.coreSlice X i
    · rw [indicator_of_mem hζ (f i), indicator_of_mem hζ.1, eNorm_mul]
      refine mul_le_mul' ?_ (enorm_le_supNormOn f hζ)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM i j (z, ζ) ⟨hz.1, hζ.1⟩)
    · rw [indicator_of_notMem hζ, mul_zero, eNorm_zero]
      exact zero_le
  calc ‖D.K f j z‖ₑ
      = ‖∑ i, ∫ ζ, D.kernel i j z ζ * (F.coreSlice X i).indicator (f i) ζ‖ₑ := by
        rw [K_apply_eq_integral]
    _ ≤ ∑ i, ‖∫ ζ, D.kernel i j z ζ * (F.coreSlice X i).indicator (f i) ζ‖ₑ :=
        eNorm_sum_le _ _
    _ ≤ ∑ i, ENNReal.ofReal (M i j) * volume (F.core i) * F.supNormOn X f := by
        refine Finset.sum_le_sum fun i _ => (eNorm_integral_le_lintegral_eNorm _).trans ?_
        refine (lintegral_mono (hpt i)).trans (le_of_eq ?_)
        rw [lintegral_indicator_const (F.isCompact_core i).isClosed.measurableSet]
        ring
    _ = (∑ i, ENNReal.ofReal (M i j) * volume (F.core i)) * F.supNormOn X f := by
        rw [Finset.sum_mul]
    _ ≤ (∑ j, ∑ i, ENNReal.ofReal (M i j) * volume (F.core i)) * F.supNormOn X f := by
        gcongr ?_ * _
        exact Finset.single_le_sum (f := fun j => ∑ i, ENNReal.ofReal (M i j) * volume (F.core i))
          (fun _ _ => zero_le) (Finset.mem_univ j)

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.P_mem
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.K_mem
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dzbar_P_apply
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dzbar_P_apply_of_smooth
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.continuous_sepKernel
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.continuousOn_kernel
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.K_apply_eq_integral
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_supNormOn_K_le
