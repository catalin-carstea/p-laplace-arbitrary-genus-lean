import CauchyParametrixKernelOp
import Mathlib.Topology.PartitionOfUnity

/-!
# Finite-rank correction of the Cauchy parametrix (Lemma "Global inverses", `∂̄` case)

Let `D : F.ParametrixData X` with `P`, `K` as in `CauchyParametrix` (`∂̄ P = I + K` over
`interior X`).

* `HolChartFamily.DbarDenseOn F X` : the density statement — restrictions of `∂̄ v`, `v` smooth
  functions, are dense (in `supNormOn X`) among `(0,1)`-forms continuous on the core slices. It is
  an explicit hypothesis here.
* `ParametrixData.contDiffOn_K` : `K f` is `C^1` on every chart target (its kernel only sees the
  separated region where the Cauchy transform of the chart data is smooth).
* `ParametrixData.differentiableAt_P` : `P f` is real differentiable over `interior X`.
* `ParametrixData.FiniteRankCorrection` : continuous source weights `φ i t`, smooth functions
  `v i t` and a bound `M` with
  `‖kernel i j z ζ - ∑ t, φ i t ζ · (∂̄ v i t) j z‖ ≤ M` on the core slices and
  `M · ∑ i |coreSlice X i| ≤ 1/2`.
* `FiniteRankCorrection.B f = ∑ i, ∑ t, (∫ φ i t · 1_{coreSlice X i} f_i) • v i t`,
  `FiniteRankCorrection.H f = K f - ∂̄ (B f)`, and `H_eq_kernelOp` : `H` is the integral operator
  with kernel `corrKernel` (for data continuous on the core slices), so
  `supNormOn_H_le : supNormOn X (H f) ≤ (1/2) supNormOn X f`.
* `ParametrixData.exists_finiteRankCorrection` : under `DbarDenseOn F X`, such a correction exists
  (partition of the source variable by uniform continuity, frozen kernel columns approximated by
  `∂̄ v`).
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-- **Density hypothesis** (proved separately): for every `(0,1)`-form `g` continuous on the core
slices of `X` and every `ε > 0` there is a smooth function `v` with `supNormOn X (∂̄ v - g) < ε`. -/
def DbarDenseOn [IsManifold 𝓘(ℂ, ℂ) 1 Y] (X : Set Y) : Prop :=
  ∀ g ∈ F.formSpace 0 1, (∀ i, ContinuousOn (g i) (F.coreSlice X i)) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ v : F.smoothFormSpace 0 0,
      F.supNormOn X (((F.dbar v : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) - g) < ε

namespace ParametrixData

variable {F} {X : Set Y} (D : F.ParametrixData X)

/-! ### Regularity of `K f` and `P f` -/

section Regularity

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- The chart-`i` integrand `(∂̄ χ_i) · L(data)` of `K` is `C^1` on the whole plane. -/
theorem contDiff_dzbar_χ_mul_cauchyTransform (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hcont : ContinuousOn (f i) (F.coreSlice X i)) :
    ContDiff ℝ 1 (fun w => dzbar (D.χ i) w * cauchyTransform (D.data f i) w) := by
  set V : Set ℂ := (tsupport (D.loc i))ᶜ with hVdef
  have hV : IsOpen V := (isClosed_tsupport _).isOpen_compl
  have hdata : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞) (D.data f i) V := by
    refine (contDiffOn_const (c := (0 : ℂ))).congr fun w hw => ?_
    have h0 : D.loc i w = 0 := image_eq_zero_of_notMem_tsupport hw
    by_cases hws : w ∈ F.coreSlice X i
    · simp [data, indicator_of_mem hws, h0]
    · simp [data, indicator_of_notMem hws]
  have hL : ContDiffOn ℝ ((1 : ℕ∞) : WithTop ℕ∞) (cauchyTransform (D.data f i)) V :=
    contDiffOn_cauchyTransform (D.integrable_data hX hcont) (D.bdd_data hX hcont)
      (D.hasCompactSupport_data hX f i) hV hdata
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ V
  · exact ((contDiff_dzbar (D.contDiff_χ i)).of_le (by simp)).contDiffAt.mul
      (hL.contDiffAt (hV.mem_nhds hw))
  · have hwU : w ∈ D.U i := D.partitionChartSupport_subset_U i
      (tsupport_localPartition_subset D.subordinate i (not_not.1 hw))
    refine (contDiff_const (c := (0 : ℂ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(D.isOpen_U i).mem_nhds hwU] with x hx
    simp [D.dzbar_χ_eq_zero_of_mem_U hx]

variable [Fintype ι]

/-- **`K f` is `C^1` on every chart target** for data continuous on the core slices. -/
theorem contDiffOn_K (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) (j : ι) :
    ContDiffOn ℝ 1 (D.K f j) (F.chart j).target := by
  have h : D.K f j = fun z => ∑ i, F.push 0 1 i
      (fun w => dzbar (D.χ i) w * cauchyTransform (D.data f i) w) j z :=
    funext fun z => D.K_apply f j z
  rw [h]
  exact ContDiffOn.sum fun i _ => F.contDiffOn_push 0 1 ((D.hasCompactSupport_dzbar_χ i).mul_right)
    ((tsupport_mul_subset_left).trans (D.tsupport_dzbar_χ_subset_target i))
    (D.contDiff_dzbar_χ_mul_cauchyTransform hX (hcont i)).contDiffOn j

/-- **`P f` is real differentiable** at every point over `interior X`, for data continuous on the
core slices and `C^1` over `interior X`. -/
theorem differentiableAt_P (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hsmooth : ∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) (hzX : (F.chart j).symm z ∈ interior X) :
    DifferentiableAt ℝ (D.P f j) z := by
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
  rw [hP]
  exact DifferentiableAt.fun_sum fun i _ => F.differentiableAt_push 0 0 (hgc i) (hgt i) hz (hgd i)

end Regularity

/-! ### The finite-rank correction -/

variable [Fintype ι] [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- **Finite-rank correction data.** For each chart `i`, finitely many source points `T i`,
continuous nonnegative source weights `φ i t` and smooth functions `v i t`, such that the corrected
kernel `kernel i j z ζ - ∑ t, φ i t ζ · (∂̄ v i t) j z` is bounded by `M` on the core slices, with
`M · ∑ i |coreSlice X i| ≤ 1/2`. -/
structure FiniteRankCorrection where
  /-- Source points (one frozen kernel column per point). -/
  T : ι → Finset ℂ
  /-- Continuous source weights. -/
  φ : (i : ι) → T i → ℂ → ℝ
  continuous_φ : ∀ i t, Continuous (φ i t)
  /-- Smooth functions whose `∂̄` approximates the frozen kernel columns. -/
  v : (i : ι) → T i → F.smoothFormSpace 0 0
  /-- The bound for the corrected kernel. -/
  M : ℝ
  bound : ∀ i j, ∀ z ∈ F.coreSlice X j, ∀ ζ ∈ F.coreSlice X i,
    ‖D.kernel i j z ζ - ∑ t, (φ i t ζ : ℂ) *
      ((F.dbar (v i t) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z‖ ≤ M
  small : ENNReal.ofReal M * ∑ i, volume (F.coreSlice X i) ≤ 1 / 2

namespace FiniteRankCorrection

variable {D} (R : D.FiniteRankCorrection)

/-- The corrected kernel `kernel i j z ζ - ∑ t, φ i t ζ · (∂̄ v i t) j z`. -/
def corrKernel (i j : ι) (z ζ : ℂ) : ℂ :=
  D.kernel i j z ζ - ∑ t, (R.φ i t ζ : ℂ) *
    ((F.dbar (R.v i t) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z

/-- The coefficient functionals `f ↦ ∫ φ i t · 1_{coreSlice X i} f_i`. -/
def coeff (f : ι → ℂ → ℂ) (i : ι) (t : R.T i) : ℂ :=
  ∫ ζ, (R.φ i t ζ : ℂ) * (F.coreSlice X i).indicator (f i) ζ

/-- **The finite-rank operator** `B f = ∑ i, ∑ t, coeff f i t • v i t` (a smooth function). -/
def B (f : ι → ℂ → ℂ) : F.smoothFormSpace 0 0 :=
  ∑ i, ∑ t, R.coeff f i t • R.v i t

/-- **The corrected error** `H f = K f - ∂̄ (B f)`. -/
def H (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  D.K f - ((F.dbar (R.B f) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ)

theorem coe_B_apply (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j z =
      ∑ i, ∑ t, R.coeff f i t * ((R.v i t : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j z := by
  simp [B, Finset.sum_apply]

theorem dbar_B_apply (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    ((F.dbar (R.B f) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z =
      ∑ i, ∑ t, R.coeff f i t *
        ((F.dbar (R.v i t) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z := by
  simp [B, map_sum, map_smul, Finset.sum_apply]

theorem B_mem (f : ι → ℂ → ℂ) :
    ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) ∈ F.smoothFormSpace 0 0 :=
  (R.B f).2

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- **`H` is the integral operator with the corrected kernel**, on data continuous on the core
slices. -/
theorem H_eq_kernelOp (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) :
    R.H f = F.kernelOp X R.corrKernel f := by
  funext j z
  simp only [H, Pi.sub_apply, K_apply_eq_integral, dbar_B_apply, kernelOp, corrKernel,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set d : R.T i → ℂ := fun t => ((F.dbar (R.v i t) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z
  have hk : Integrable fun ζ => D.kernel i j z ζ * (F.coreSlice X i).indicator (f i) ζ :=
    integrable_mul_indicator hX (D.continuous_kernel_right i j z).continuousOn (hf i)
  have hφ : ∀ t, Integrable fun ζ => (R.φ i t ζ : ℂ) * (F.coreSlice X i).indicator (f i) ζ :=
    fun t => integrable_mul_indicator hX
      (continuous_ofReal.comp (R.continuous_φ i t)).continuousOn (hf i)
  have hpt : (fun ζ => (D.kernel i j z ζ - ∑ t, (R.φ i t ζ : ℂ) * d t) *
      (F.coreSlice X i).indicator (f i) ζ) = fun ζ =>
      D.kernel i j z ζ * (F.coreSlice X i).indicator (f i) ζ -
        ∑ t, (R.φ i t ζ : ℂ) * (F.coreSlice X i).indicator (f i) ζ * d t := by
    funext ζ
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [hpt, integral_sub hk (integrable_finsetSum _ fun t _ => (hφ t).mul_const _),
    integral_finsetSum _ fun t _ => (hφ t).mul_const _]
  simp only [integral_mul_const, coeff, d]

/-- **The corrected error has norm at most `1/2`** on data continuous on the core slices. -/
theorem supNormOn_H_le (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) :
    F.supNormOn X (R.H f) ≤ 1 / 2 * F.supNormOn X f := by
  rw [R.H_eq_kernelOp hX hf]
  exact (supNormOn_kernelOp_le (fun i j z hz ζ hζ => R.bound i j z hz ζ hζ) f).trans
    (by gcongr; exact R.small)

/-- The corrected kernel is continuous on `target j × ℂ`. -/
theorem continuousOn_corrKernel (i j : ι) :
    ContinuousOn (fun p : ℂ × ℂ => R.corrKernel i j p.1 p.2) ((F.chart j).target ×ˢ univ) := by
  refine (D.continuousOn_kernel i j).sub ?_
  refine continuousOn_finsetSum _ fun t _ => ?_
  refine ((continuous_ofReal.comp (R.continuous_φ i t)).comp continuous_snd).continuousOn.mul ?_
  exact ((((F.dbar (R.v i t)).2.2 j).continuousOn).comp continuous_fst.continuousOn
    fun p hp => hp.1)

end FiniteRankCorrection

/-! ### Existence of the correction from density -/

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- Uniform continuity of the kernels in the source variable, uniformly over all charts. -/
theorem exists_radius_kernel {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ i j, ∀ z ∈ F.core j, ∀ ζ ∈ F.core i, ∀ ζ' ∈ F.core i, dist ζ ζ' < r →
      ‖D.kernel i j z ζ - D.kernel i j z ζ'‖ < δ := by
  have hev : ∀ p : ι × ι, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ F.core p.2, ∀ ζ ∈ F.core p.1,
      ∀ ζ' ∈ F.core p.1, dist ζ ζ' < r →
        ‖D.kernel p.1 p.2 z ζ - D.kernel p.1 p.2 z ζ'‖ < δ := by
    rintro ⟨i, j⟩
    have huc := ((F.isCompact_core j).prod (F.isCompact_core i)).uniformContinuousOn_of_continuous
      ((D.continuousOn_kernel i j).mono (prod_mono (F.core_subset_target j) (subset_univ _)))
    obtain ⟨r0, hr0, hr⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
    filter_upwards [Ioo_mem_nhdsGT hr0] with r hr' z hz ζ hζ ζ' hζ' hd
    have h := hr (z, ζ) ⟨hz, hζ⟩ (z, ζ') ⟨hz, hζ'⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hd.trans hr'.2)
    rwa [dist_eq_norm] at h
  obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, fun i j => hr (i, j)⟩

/-- **Existence of the finite-rank correction** from the density hypothesis. -/
theorem exists_finiteRankCorrection (hX : IsCompact X) (hdense : F.DbarDenseOn X) :
    Nonempty D.FiniteRankCorrection := by
  set A : ℝ≥0∞ := ∑ i, volume (F.coreSlice X i) with hAdef
  have hA : A ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (F.isCompact_coreSlice hX i).measure_ne_top
  set δ : ℝ := 1 / (4 * (A.toReal + 1)) with hδdef
  have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
  have hδ : 0 < δ := by positivity
  have hsmall : ENNReal.ofReal (2 * δ) * A ≤ 1 / 2 := by
    rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_mul (by positivity)]
    have h : 2 * δ * A.toReal ≤ 1 / 2 := by
      have h4 : δ * (4 * (A.toReal + 1)) = 1 := by rw [hδdef]; field_simp
      nlinarith
    calc ENNReal.ofReal (2 * δ * A.toReal) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h
      _ = 1 / 2 := by rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  obtain ⟨r, hr, hk⟩ := D.exists_radius_kernel hδ
  have hcov : ∀ i, ∃ T : Finset ℂ, (↑T : Set ℂ) ⊆ F.coreSlice X i ∧
      F.coreSlice X i ⊆ ⋃ t ∈ T, Metric.ball t r := by
    intro i
    obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (F.isCompact_coreSlice hX i) hr
    exact ⟨htf.toFinset, by simpa using hts, by simpa using hcov⟩
  choose T hTs hTcov using hcov
  have hpart : ∀ i, ∃ φ : PartitionOfUnity (T i) ℂ (F.coreSlice X i),
      φ.IsSubordinate fun t => Metric.ball (t : ℂ) r := by
    intro i
    refine PartitionOfUnity.exists_isSubordinate (F.isCompact_coreSlice hX i).isClosed _
      (fun _ => Metric.isOpen_ball) ?_
    intro ζ hζ
    obtain ⟨t, ht, hζt⟩ := mem_iUnion₂.1 (hTcov i hζ)
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hζt⟩
  choose φ hφ using hpart
  have hcol : ∀ i (t : T i), ∃ v : F.smoothFormSpace 0 0,
      F.supNormOn X (((F.dbar v : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) -
        fun j z => D.kernel i j z t) < ENNReal.ofReal δ := by
    intro i t
    refine hdense _ ?_ ?_ _ (ENNReal.ofReal_pos.2 hδ)
    · have h : (fun j z => D.kernel i j z t) =
          (Real.pi : ℂ)⁻¹ • F.push 0 1 i (fun w => D.sepKernel i (w, t)) := by
        funext j z; simp [kernel]
      rw [h]
      exact (F.formSpace 0 1).smul_mem _ (F.push_mem 0 1 i _)
    · intro j
      exact (D.continuousOn_kernel i j).comp (f := fun z : ℂ => (z, (t : ℂ)))
        (continuous_id.prodMk continuous_const).continuousOn
        (fun z hz => ⟨F.coreSlice_subset_target X j hz, mem_univ _⟩)
  choose v hv using hcol
  refine ⟨{
    T := T
    φ := fun i t => φ i t
    continuous_φ := fun i t => (φ i t).continuous
    v := v
    M := 2 * δ
    bound := ?_
    small := hsmall }⟩
  intro i j z hz ζ hζ
  set d : T i → ℂ := fun t => ((F.dbar (v i t) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z
    with hd
  have hsumR : ∑ t, φ i t ζ = 1 := by
    rw [← finsum_eq_sum_of_fintype, (φ i).sum_eq_one hζ]
  have hsum : ∑ t, (φ i t ζ : ℂ) = 1 := by
    rw [← ofReal_sum, hsumR, ofReal_one]
  have hrw : D.kernel i j z ζ - ∑ t, (φ i t ζ : ℂ) * d t =
      ∑ t, (φ i t ζ : ℂ) * (D.kernel i j z ζ - d t) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  show ‖D.kernel i j z ζ - ∑ t, (φ i t ζ : ℂ) * d t‖ ≤ 2 * δ
  rw [hrw]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ t, ‖(φ i t ζ : ℂ) * (D.kernel i j z ζ - d t)‖ ≤ ∑ t, φ i t ζ * (2 * δ) :=
        Finset.sum_le_sum fun t _ => ?_
    _ = 2 * δ := by rw [← Finset.sum_mul, hsumR, one_mul]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((φ i).nonneg t ζ)]
  by_cases h0 : φ i t ζ = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_left (le_of_lt ?_) ((φ i).nonneg t ζ)
    have hball : ζ ∈ Metric.ball (t : ℂ) r := hφ i t (subset_tsupport _ h0)
    have ht := hTs i t.2
    have h1 := hk i j z hz.1 ζ hζ.1 t ht.1 (Metric.mem_ball.1 hball)
    have h2 : ‖d t - D.kernel i j z t‖ < δ := by
      have h := (enorm_le_supNormOn _ hz).trans_lt (hv i t)
      simp only [Pi.sub_apply] at h
      rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hδ] at h
    calc ‖D.kernel i j z ζ - d t‖
        ≤ ‖D.kernel i j z ζ - D.kernel i j z t‖ + ‖D.kernel i j z t - d t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ + δ := add_lt_add h1 (by rwa [norm_sub_rev])
      _ = 2 * δ := by ring

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.contDiffOn_K
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.differentiableAt_P
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.H_eq_kernelOp
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.supNormOn_H_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_finiteRankCorrection
