import CauchyOperatorDensityBasic

/-!
# Global density of `∂̄`: chart extensions, cutoffs and localized functionals

* `HolChartFamily.chartExt` : extension by zero of a coordinate function of chart `i`.
* `HolChartFamily.Cutoffs` : continuous cutoffs `χ i`, compactly supported in the chart targets
  and equal to `1` on open neighbourhoods `U i` of the cores; `Cutoffs.pushL` is the continuous
  linear map `f ↦ (push_i (χ_i f))|_X` from `ℂ →ᵇ ℂ` to the slice space.
* `HolChartFamily.push_push` : the pushforward of a pushed coefficient is the original
  pushforward (cocycle identity).
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### Extension by zero from a chart -/

/-- Extension by zero of a coordinate function `w` of chart `i`. -/
def chartExt (i : ι) (w : ℂ → ℂ) : Y → ℂ :=
  (F.chart i).source.indicator (w ∘ F.chart i)

theorem support_chartExt_subset (i : ι) (w : ℂ → ℂ) :
    support (F.chartExt i w) ⊆ (F.chart i).symm '' tsupport w := by
  intro y hy
  have hys : y ∈ (F.chart i).source := by
    by_contra h; exact hy (indicator_of_notMem h _)
  refine ⟨F.chart i y, subset_tsupport _ ?_, (F.chart i).left_inv hys⟩
  intro h0; apply hy
  simp [chartExt, indicator_of_mem hys, h0]

theorem isCompact_symm_image {i : ι} {K : Set ℂ} (hK : IsCompact K)
    (hKi : K ⊆ (F.chart i).target) : IsCompact ((F.chart i).symm '' K) :=
  hK.image_of_continuousOn ((F.chart i).continuousOn_symm.mono hKi)

theorem symm_image_subset_source {i : ι} {K : Set ℂ} (hKi : K ⊆ (F.chart i).target) :
    (F.chart i).symm '' K ⊆ (F.chart i).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (F.chart i).map_target (hKi hz)

theorem tsupport_chartExt_subset [T2Space Y] {i : ι} {w : ℂ → ℂ} (hw : HasCompactSupport w)
    (hwi : tsupport w ⊆ (F.chart i).target) :
    tsupport (F.chartExt i w) ⊆ (F.chart i).symm '' tsupport w :=
  closure_minimal (F.support_chartExt_subset i w) (F.isCompact_symm_image hw hwi).isClosed

theorem hasCompactSupport_chartExt [T2Space Y] {i : ι} {w : ℂ → ℂ} (hw : HasCompactSupport w)
    (hwi : tsupport w ⊆ (F.chart i).target) : HasCompactSupport (F.chartExt i w) :=
  IsCompact.of_isClosed_subset (F.isCompact_symm_image hw hwi) (isClosed_tsupport _)
    (F.tsupport_chartExt_subset hw hwi)

theorem contMDiff_chartExt [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {i : ι} {w : ℂ → ℂ}
    (hws : ContDiff ℝ ∞ w) (hw : HasCompactSupport w) (hwi : tsupport w ⊆ (F.chart i).target) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F.chartExt i w) := by
  have := isManifold_real_of_complex Y
  refine contMDiff_of_tsupport fun x hx => ?_
  have hxs : x ∈ (F.chart i).source :=
    F.symm_image_subset_source hwi (F.tsupport_chartExt_subset hw hwi hx)
  have hev : F.chartExt i w =ᶠ[𝓝 x] w ∘ F.chart i :=
    Filter.eventually_of_mem ((F.chart i).open_source.mem_nhds hxs) fun y hy =>
      indicator_of_mem hy _
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F.chart i) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (F.chart_mem_atlas i)) hxs
  exact (hws.contMDiff.contMDiffAt.comp x hc).congr_of_eventuallyEq hev

/-- The chart coefficients of the extension by zero are the pushforward. -/
theorem ofFun_chartExt {i j : ι} (w : ℂ → ℂ) {z : ℂ} (hz : z ∈ (F.chart j).target) :
    F.ofFun (F.chartExt i w) j z = F.push 0 0 i w j z := by
  by_cases hzi : z ∈ F.overlap j i
  · rw [F.push_zero_zero_of_mem w hzi]
    simp only [ofFun, chartExt]
    rw [indicator_of_mem (s := (F.chart i).source) (f := w ∘ F.chart i) hzi.2]
    rfl
  · rw [F.push_of_notMem 0 0 w hzi]
    simp only [ofFun, chartExt]
    exact indicator_of_notMem
      (fun h => hzi ⟨hz, h⟩ : (F.chart j).symm z ∉ (F.chart i).source) _

/-! ### Cocycle identity for pushforwards -/

theorem transition_transition_self [IsManifold 𝓘(ℂ, ℂ) 1 Y] {i k : ι} {z : ℂ}
    (hz : z ∈ F.overlap k i) : F.transition i k (F.transition k i z) = z := by
  show F.chart k ((F.chart i).symm (F.transition k i z)) = z
  rw [F.symm_transition hz]
  exact (F.chart k).right_inv hz.1

/-- **Cocycle identity.** If `f` vanishes off `overlap i k`, pushing `f` from chart `i` to
chart `k` and then pushing the result from chart `k` gives the pushforward of `f`. -/
theorem push_push [IsManifold 𝓘(ℂ, ℂ) 1 Y] (p q : ℕ) {i k : ι} {f : ℂ → ℂ}
    (hf : ∀ x, x ∉ F.overlap i k → f x = 0) (j : ι) (z : ℂ) :
    F.push p q k (F.push p q i f k) j z = F.push p q i f j z := by
  by_cases hjk : z ∈ F.overlap j k
  · rw [F.push_of_mem p q _ hjk]
    by_cases hki : F.transition j k z ∈ F.overlap k i
    · have hji := F.mem_overlap_of_transition_mem hjk hki
      rw [F.push_of_mem p q _ hki, F.push_of_mem p q _ hji, F.transition_transition hjk,
        F.deriv_transition_transition hjk hji, map_mul, mul_pow, mul_pow]
      ring
    · have hji : z ∉ F.overlap j i := fun h => hki (F.transition_mem_overlap hjk h)
      rw [F.push_of_notMem p q _ hki, F.push_of_notMem p q _ hji]
      ring
  · rw [F.push_of_notMem p q _ hjk]
    by_cases hji : z ∈ F.overlap j i
    · rw [F.push_of_mem p q _ hji, hf]
      · ring
      · intro h
        apply hjk
        refine ⟨hji.1, ?_⟩
        have h2 := h.2
        rw [mem_preimage, F.symm_transition hji] at h2
        exact h2
    · rw [F.push_of_notMem p q _ hji]

theorem push_mul_eq (p q : ℕ) {i j : ι} (f g : ℂ → ℂ) (z : ℂ) :
    F.push p q i (fun z => g z * f z) j z = f (F.transition j i z) * F.push p q i g j z := by
  by_cases hz : z ∈ F.overlap j i
  · rw [F.push_of_mem p q _ hz, F.push_of_mem p q _ hz]
    ring
  · rw [F.push_of_notMem p q _ hz, F.push_of_notMem p q _ hz, mul_zero]

/-! ### Cutoffs -/

/-- Continuous cutoffs `χ i`, compactly supported in the chart targets, equal to `1` on open
neighbourhoods `U i` of the cores. -/
structure Cutoffs where
  /-- The cutoff functions. -/
  χ : ι → ℂ → ℂ
  /-- The open sets on which the cutoffs are `1`. -/
  U : ι → Set ℂ
  continuous_χ : ∀ i, Continuous (χ i)
  hasCompactSupport_χ : ∀ i, HasCompactSupport (χ i)
  tsupport_χ_subset : ∀ i, tsupport (χ i) ⊆ (F.chart i).target
  isOpen_U : ∀ i, IsOpen (U i)
  core_subset_U : ∀ i, F.core i ⊆ U i
  U_subset_target : ∀ i, U i ⊆ (F.chart i).target
  χ_eq_one : ∀ i, EqOn (χ i) 1 (U i)

theorem exists_cutoff (i : ι) : ∃ (χ : ℂ → ℂ) (U : Set ℂ), Continuous χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ (F.chart i).target ∧ IsOpen U ∧ F.core i ⊆ U ∧ U ⊆ (F.chart i).target ∧
    EqOn χ 1 U := by
  obtain ⟨L, hL, hcL, hLt⟩ := exists_compact_between (F.isCompact_core i) (F.chart i).open_target
    (F.core_subset_target i)
  obtain ⟨L₂, hL₂, hLL₂, hL₂t⟩ := exists_compact_between hL (F.chart i).open_target hLt
  obtain ⟨f, hf1, hf0, hfc, -⟩ := exists_continuous_one_zero_of_isCompact hL
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hLL₂)
  have hfs : tsupport f ⊆ L₂ := by
    refine closure_minimal (fun z hz => ?_) hL₂.isClosed
    by_contra h
    exact hz (hf0 fun h' => h (interior_subset h'))
  refine ⟨ofReal ∘ f, interior L, continuous_ofReal.comp f.continuous,
    hfc.comp_left ofReal_zero, ((tsupport_comp_subset ofReal_zero f).trans hfs).trans hL₂t,
    isOpen_interior, hcL, interior_subset.trans hLt, fun z hz => ?_⟩
  simp [hf1 (interior_subset hz)]

theorem nonempty_cutoffs : Nonempty F.Cutoffs := by
  choose χ U h1 h2 h3 h4 h5 h6 h7 using F.exists_cutoff
  exact ⟨⟨χ, U, h1, h2, h3, h4, h5, h6, h7⟩⟩

variable {F}

namespace Cutoffs

variable (C : F.Cutoffs)

theorem continuous_mul {i : ι} {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous fun z => C.χ i z * f z :=
  (C.continuous_χ i).mul hf

theorem hasCompactSupport_mul (i : ι) (f : ℂ → ℂ) :
    HasCompactSupport fun z => C.χ i z * f z :=
  (C.hasCompactSupport_χ i).mul_right

theorem tsupport_mul_subset (i : ι) (f : ℂ → ℂ) :
    tsupport (fun z => C.χ i z * f z) ⊆ (F.chart i).target :=
  (tsupport_mul_subset_left).trans (C.tsupport_χ_subset i)

theorem mul_eq_of_tsupport {i : ι} {f : ℂ → ℂ} (hf : tsupport f ⊆ C.U i) :
    (fun z => C.χ i z * f z) = f := by
  funext z
  by_cases hz : z ∈ C.U i
  · rw [C.χ_eq_one i hz, Pi.one_apply, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hf h)), mul_zero]

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y]

theorem continuousOn_push_mul (p q : ℕ) (i : ι) {f : ℂ → ℂ} (hf : Continuous f) (j : ι) :
    ContinuousOn (F.push p q i (fun z => C.χ i z * f z) j) (F.chart j).target :=
  (F.contDiffOn_push p q (C.hasCompactSupport_mul i f) (C.tsupport_mul_subset i f) (n := 0)
    (contDiffOn_zero.2 (C.continuous_mul hf).continuousOn) j).continuousOn

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y] in
theorem norm_push_mul_le (p q : ℕ) {i j : ι} (f : ℂ →ᵇ ℂ) (z : ℂ) :
    ‖F.push p q i (fun z => C.χ i z * f z) j z‖ ≤ ‖f‖ * ‖F.push p q i (C.χ i) j z‖ := by
  rw [F.push_mul_eq, norm_mul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

theorem exists_bound_push_χ [Fintype ι] (p q : ℕ) (i : ι) :
    ∃ M, 0 ≤ M ∧ ∀ j, ∀ z ∈ F.core j, ‖F.push p q i (C.χ i) j z‖ ≤ M := by
  have h : ∀ j, ∃ M, ∀ z ∈ F.core j, ‖F.push p q i (C.χ i) j z‖ ≤ M := fun j =>
    (F.isCompact_core j).exists_bound_of_continuousOn
      ((F.contDiffOn_push p q (C.hasCompactSupport_χ i) (C.tsupport_χ_subset i) (n := 0)
        (contDiffOn_zero.2 (C.continuous_χ i).continuousOn) j).continuousOn.mono
        (F.core_subset_target j))
  choose M hM using h
  refine ⟨∑ j, |M j|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun j z hz => ?_⟩
  exact (hM j z hz).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |M j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))

variable [Fintype ι]

/-- The linear map `f ↦ (push_i (χ_i f))|_X`. -/
def pushLin (X : Set Y) (p q : ℕ) (i : ι) : (ℂ →ᵇ ℂ) →ₗ[ℂ] F.DensitySliceSpace X where
  toFun f := F.toSlice X (F.push p q i (fun z => C.χ i z * f z)) fun j =>
    (C.continuousOn_push_mul p q i f.continuous j).mono (F.core_subset_target j)
  map_add' f g := by
    funext j
    ext z
    show F.push p q i (fun w => C.χ i w * (f + g) w) j z =
      F.push p q i (fun w => C.χ i w * f w) j z + F.push p q i (fun w => C.χ i w * g w) j z
    rcases em ((z : ℂ) ∈ F.overlap j i) with hz | hz
    · simp only [F.push_of_mem p q _ hz, FunLike.coe_add, Pi.add_apply]
      ring
    · simp [F.push_of_notMem p q _ hz]
  map_smul' c f := by
    funext j
    ext z
    show F.push p q i (fun w => C.χ i w * (c • f) w) j z =
      c * F.push p q i (fun w => C.χ i w * f w) j z
    rcases em ((z : ℂ) ∈ F.overlap j i) with hz | hz
    · simp only [F.push_of_mem p q _ hz, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      ring
    · simp [F.push_of_notMem p q _ hz]

/-- The continuous linear map `f ↦ (push_i (χ_i f))|_X`. -/
def pushL (X : Set Y) (p q : ℕ) (i : ι) : (ℂ →ᵇ ℂ) →L[ℂ] F.DensitySliceSpace X :=
  (C.pushLin X p q i).mkContinuous (C.exists_bound_push_χ p q i).choose fun f => by
    obtain ⟨hM0, hM⟩ := (C.exists_bound_push_χ p q i).choose_spec
    refine F.norm_toSlice_le X (F.push p q i (fun z => C.χ i z * f z))
      (fun j => (C.continuousOn_push_mul p q i f.continuous j).mono (F.core_subset_target j))
      (mul_nonneg hM0 (norm_nonneg f)) fun j z hz => ?_
    refine (C.norm_push_mul_le p q f z).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM j z hz.1) (norm_nonneg f)

theorem pushL_apply (X : Set Y) (p q : ℕ) (i : ι) (f : ℂ →ᵇ ℂ) (j : ι)
    (z : F.coreSlice X j) :
    C.pushL X p q i f j z = F.push p q i (fun z => C.χ i z * f z) j z :=
  rfl

theorem pushL_apply_of_tsupport (X : Set Y) (p q : ℕ) {i : ι} {f : ℂ →ᵇ ℂ}
    (hf : tsupport f ⊆ C.U i) (j : ι) (z : F.coreSlice X j) : C.pushL X p q i f j z = F.push p q i f j z := by
  rw [pushL_apply, C.mul_eq_of_tsupport hf]

/-- If the pushforward of `f` vanishes on the core slices then so does `pushL i f`. -/
theorem pushL_eq_zero (X : Set Y) (p q : ℕ) {i : ι} {f : ℂ →ᵇ ℂ} (hf : tsupport f ⊆ C.U i)
    (h : ∀ j, ∀ z ∈ F.coreSlice X j, F.push p q i f j z = 0) : C.pushL X p q i f = 0 := by
  funext j
  ext z
  rw [C.pushL_apply_of_tsupport X p q hf]
  exact h j z z.2

end Cutoffs

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.contMDiff_chartExt
#print axioms PLaplaceGenus.HolChartFamily.ofFun_chartExt
#print axioms PLaplaceGenus.HolChartFamily.push_push
#print axioms PLaplaceGenus.HolChartFamily.nonempty_cutoffs
#print axioms PLaplaceGenus.HolChartFamily.Cutoffs.pushL
