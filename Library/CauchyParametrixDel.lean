import CauchyParametrix

/-!
# The patched conjugate Cauchy operator for `∂` and its smoothing error

The `∂` analogue of `CauchyParametrix`. For a `(1,1)`-form coefficient family `f`, with the same
chart data `h_i = 1_{coreSlice X i} · ρ̃_i · f_i` (`ParametrixData.data`) and the conjugate Cauchy
transform `L̄ = cauchyTransformConj` (`∂ L̄ h = h`):

* `ParametrixData.Q f = ∑ i, push₀₁ i (χ_i · L̄ h_i)` (a `(0,1)`-form);
* `ParametrixData.J f = ∑ i, push₁₁ i ((∂ χ_i) · L̄ h_i)` (a `(1,1)`-form).

Main results: `dz_Q_apply` (`∂ (Q f) = f + J f` over `interior X`), `continuousOn_kernelConj`,
`J_apply_eq_integral`, `exists_supNormOn_J_le`.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

theorem dz_eq_fderiv_sub_dzbar (f : ℂ → ℂ) (z : ℂ) : dz f z = fderiv ℝ f z 1 - dzbar f z := by
  simp only [dz, dzbar]
  rw [← wirtingerDeriv_add_conjWirtingerDeriv f z 1]
  ring

theorem dz_sum {ι : Type*} {s : Finset ι} {g : ι → ℂ → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    dz (fun w => ∑ i ∈ s, g i w) z = ∑ i ∈ s, dz (g i) z := by
  rw [dz_eq_fderiv_sub_dzbar, dzbar_sum h, fderiv_fun_sum h, _root_.sum_apply,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (dz_eq_fderiv_sub_dzbar _ _).symm

theorem contDiff_dz {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dz f) :=
  contDiffOn_univ.1 (contDiffOn_dz hf.contDiffOn isOpen_univ)

theorem dz_eq_zero_of_eventuallyEq_const {f : ℂ → ℂ} {z c : ℂ}
    (h : f =ᶠ[𝓝 z] fun _ => c) : dz f z = 0 := by
  rw [dz_congr h]
  simp [dz]

namespace HolChartFamily

namespace ParametrixData

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι} {X : Set Y} (D : F.ParametrixData X)

/-! ### The cutoffs -/

theorem dz_χ_eq_zero_of_mem_U {i : ι} {w : ℂ} (hw : w ∈ D.U i) : dz (D.χ i) w = 0 :=
  dz_eq_zero_of_eventuallyEq_const (c := 1)
    (Filter.eventually_of_mem ((D.isOpen_U i).mem_nhds hw) (D.χ_eq_one i))

theorem dz_χ_eq_zero_of_notMem {i : ι} {w : ℂ} (hw : w ∉ tsupport (D.χ i)) :
    dz (D.χ i) w = 0 :=
  dz_eq_zero_of_eventuallyEq_const (c := 0) (notMem_tsupport_iff_eventuallyEq.1 hw)

theorem tsupport_dz_χ_subset_compl (i : ι) : tsupport (dz (D.χ i)) ⊆ (D.U i)ᶜ :=
  closure_minimal (fun _ hw hU => hw (D.dz_χ_eq_zero_of_mem_U hU)) (D.isOpen_U i).isClosed_compl

theorem tsupport_dz_χ_subset (i : ι) : tsupport (dz (D.χ i)) ⊆ tsupport (D.χ i) :=
  closure_minimal (fun _ hw => by_contra fun h => hw (D.dz_χ_eq_zero_of_notMem h))
    (isClosed_tsupport _)

theorem hasCompactSupport_dz_χ (i : ι) : HasCompactSupport (dz (D.χ i)) :=
  IsCompact.of_isClosed_subset (D.hasCompactSupport_χ i) (isClosed_tsupport _)
    (D.tsupport_dz_χ_subset i)

theorem tsupport_dz_χ_subset_target (i : ι) : tsupport (dz (D.χ i)) ⊆ (F.chart i).target :=
  (D.tsupport_dz_χ_subset i).trans (D.tsupport_χ_subset_target i)

/-! ### The operators -/

variable [Fintype ι]

/-- **The patched conjugate Cauchy operator** `Q f = ∑ i, χ_i · L̄ (ρ_i f_i 1_X)`, from `(1,1)`-form
coefficient families to `(0,1)`-form coefficient families. -/
def Q (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  ∑ i, F.push 0 1 i fun w => D.χ i w * cauchyTransformConj (D.data f i) w

/-- **The error operator** `J f = ∑ i, (∂ χ_i) · L̄ (ρ_i f_i 1_X)`, a `(1,1)`-form. -/
def J (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  ∑ i, F.push 1 1 i fun w => dz (D.χ i) w * cauchyTransformConj (D.data f i) w

theorem Q_apply (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    D.Q f j z = ∑ i, F.push 0 1 i (fun w => D.χ i w * cauchyTransformConj (D.data f i) w) j z := by
  simp [Q, Finset.sum_apply]

theorem J_apply (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    D.J f j z = ∑ i, F.push 1 1 i (fun w => dz (D.χ i) w *
      cauchyTransformConj (D.data f i) w) j z := by
  simp [J, Finset.sum_apply]

theorem Q_mem [IsManifold 𝓘(ℂ, ℂ) 1 Y] (f : ι → ℂ → ℂ) : D.Q f ∈ F.formSpace 0 1 :=
  Submodule.sum_mem _ fun i _ => F.push_mem 0 1 i _

theorem J_mem [IsManifold 𝓘(ℂ, ℂ) 1 Y] (f : ι → ℂ → ℂ) : D.J f ∈ F.formSpace 1 1 :=
  Submodule.sum_mem _ fun i _ => F.push_mem 1 1 i _

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-! ### The identity `∂ Q = I + J` over `interior X` -/

/-- **The local formula corrected, `∂` case**: `∂ (Q f) = f + J f` in chart `j` at every point
over `interior X`, for `(1,1)`-forms `f` continuous on the core slices and `C^1` over
`interior X`. -/
theorem dz_Q_apply [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hf : f ∈ F.formSpace 1 1) (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hsmooth : ∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) (hzX : (F.chart j).symm z ∈ interior X) :
    dz (D.Q f j) z = f j z + D.J f j z := by
  set g : ι → ℂ → ℂ := fun i w => D.χ i w * cauchyTransformConj (D.data f i) w with hg
  have hL : ∀ i, ContDiffOn ℝ 1 (cauchyTransformConj (D.data f i)) (F.interiorSlice X i) :=
    fun i => contDiffOn_cauchyTransformConj (D.integrable_data hX (hcont i))
      (D.bdd_data hX (hcont i)) (D.hasCompactSupport_data hX f i) (F.isOpen_interiorSlice X i)
      (D.contDiffOn_data (hsmooth i))
  have hgc : ∀ i, HasCompactSupport (g i) := fun i => (D.hasCompactSupport_χ i).mul_right
  have hgt : ∀ i, tsupport (g i) ⊆ (F.chart i).target := fun i =>
    (tsupport_mul_subset_left).trans (D.tsupport_χ_subset_target i)
  have hχd : ∀ i w, DifferentiableAt ℝ (D.χ i) w := fun i w =>
    (D.contDiff_χ i).differentiable (by simp) w
  have hLd : ∀ i, ∀ w ∈ F.interiorSlice X i,
      DifferentiableAt ℝ (cauchyTransformConj (D.data f i)) w := fun i w hw =>
    ((hL i).contDiffAt ((F.isOpen_interiorSlice X i).mem_nhds hw)).differentiableAt (by simp)
  have hgd : ∀ i, z ∈ F.overlap j i → DifferentiableAt ℝ (g i) (F.transition j i z) :=
    fun i hzi => (hχd i _).mul (hLd i _ (F.transition_mem_interiorSlice hzi hzX))
  have hQ : D.Q f j = fun w => ∑ i, F.push 0 1 i (g i) j w := by
    funext w; rw [Q_apply]
  rw [hQ, dz_sum fun i _ => F.differentiableAt_push 0 1 (hgc i) (hgt i) hz (hgd i)]
  have hterm : ∀ i, dz (F.push 0 1 i (g i) j) z =
      F.partitionCoeff D.ρ i j z * f j z +
        F.push 1 1 i (fun w => dz (D.χ i) w * cauchyTransformConj (D.data f i) w) j z := by
    intro i
    rw [F.dz_push (hgc i) (hgt i) hz (hgd i)]
    by_cases hzi : z ∈ F.overlap j i
    · have hw := F.transition_mem_interiorSlice hzi hzX
      have hd : dz (g i) (F.transition j i z) = D.data f i (F.transition j i z) +
          dz (D.χ i) (F.transition j i z) *
            cauchyTransformConj (D.data f i) (F.transition j i z) := by
        rw [hg, dz_mul (hχd i _) (hLd i _ hw)]
        have h1 : dz (cauchyTransformConj (D.data f i)) (F.transition j i z) =
            D.data f i (F.transition j i z) :=
          wirtingerDeriv_cauchyTransformConj_apply_one (D.integrable_data hX (hcont i))
            (D.bdd_data hX (hcont i)) (D.hasCompactSupport_data hX f i)
            (F.isOpen_interiorSlice X i) (D.contDiffOn_data (hsmooth i)) hw
        rw [h1, χ_mul_data]
      rw [F.push_of_mem 1 1 _ hzi, F.push_of_mem 1 1 _ hzi, hd,
        D.data_eq_of_mem_interiorSlice f hw, loc,
        localPartition_of_mem (F.transition_mem_target hzi), F.symm_transition hzi, hf j i z hzi]
      simp only [partitionCoeff, ofFun]
      ring
    · rw [F.push_of_notMem 1 1 _ hzi, F.push_of_notMem 1 1 _ hzi]
      simp only [partitionCoeff, ofFun, partition_eq_zero_of_notMem_overlap D.subordinate hzi hz]
      simp
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul,
    F.partitionCoeff_sum D.ρ (interior_subset (D.subset_interior_nbhd (interior_subset hzX))),
    one_mul, J_apply]

/-- `∂ (Q f) = f + J f` over `interior X` for smooth `(1,1)`-forms. -/
theorem dz_Q_apply_of_smooth [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X)
    {f : ι → ℂ → ℂ} (hf : f ∈ F.smoothFormSpace 1 1) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) (hzX : (F.chart j).symm z ∈ interior X) :
    dz (D.Q f j) z = f j z + D.J f j z :=
  D.dz_Q_apply hX hf.1
    (fun i => (hf.2 i).continuousOn.mono (F.coreSlice_subset_target X i))
    (fun i => ((hf.2 i).of_le (by simp)).mono inter_subset_left) hz hzX

/-! ### The kernel of `J` -/

/-- The separated kernel `(∂ χ_i)(w) conj (w - ζ)⁻¹ ρ̃_i(ζ)` in chart `i`. -/
def sepKernelConj (i : ι) (p : ℂ × ℂ) : ℂ :=
  dz (D.χ i) p.1 * conj (p.1 - p.2)⁻¹ * D.loc i p.2

omit [Fintype ι] in
/-- The separated conjugate kernel is continuous on `ℂ × ℂ`. -/
theorem continuous_sepKernelConj (i : ι) : Continuous (D.sepKernelConj i) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, ζ⟩
  have hdχ : Continuous (dz (D.χ i)) := (contDiff_dz (D.contDiff_χ i)).continuous
  have hloc : Continuous (D.loc i) := (D.contDiff_loc i).continuous
  by_cases hwζ : w = ζ
  · subst hwζ
    by_cases hw : w ∈ tsupport (dz (D.χ i))
    · have hζ : w ∉ tsupport (D.loc i) := fun h => D.tsupport_dz_χ_subset_compl i hw
        (D.partitionChartSupport_subset_U i (tsupport_localPartition_subset D.subordinate i h))
      have hev : (fun _ : ℂ × ℂ => (0 : ℂ)) =ᶠ[𝓝 (w, w)] D.sepKernelConj i := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hζ).prod_inr_nhds w] with p hp
        simp [sepKernelConj, hp]
      exact continuousAt_const.congr hev
    · have hev : (fun _ : ℂ × ℂ => (0 : ℂ)) =ᶠ[𝓝 (w, w)] D.sepKernelConj i := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hw).prod_inl_nhds w] with p hp
        simp [sepKernelConj, hp]
      exact continuousAt_const.congr hev
  · unfold sepKernelConj
    exact ((hdχ.continuousAt.comp continuous_fst.continuousAt).mul
      (continuous_conj.continuousAt.comp
        ((continuous_fst.continuousAt.sub continuous_snd.continuousAt).inv₀
          (sub_ne_zero.2 hwζ)))).mul (hloc.continuousAt.comp continuous_snd.continuousAt)

/-- **The kernel of `J`** from chart `i` (source point `ζ`) to chart `j` (target point `z`). -/
def kernelConj (i j : ι) (z ζ : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * F.push 1 1 i (fun w => D.sepKernelConj i (w, ζ)) j z

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y]

omit [Fintype ι] in
/-- **Continuity of the kernel of `J`** on `target j × ℂ`. -/
theorem continuousOn_kernelConj (i j : ι) :
    ContinuousOn (fun p : ℂ × ℂ => D.kernelConj i j p.1 p.2) ((F.chart j).target ×ˢ univ) := by
  rintro ⟨z, ζ⟩ ⟨hz, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hzi : z ∈ F.overlap j i
  · have hev : (fun p : ℂ × ℂ => (Real.pi : ℂ)⁻¹ *
        (D.sepKernelConj i (F.transition j i p.1, p.2) * deriv (F.transition j i) p.1 ^ 1 *
          conj (deriv (F.transition j i) p.1) ^ 1)) =ᶠ[𝓝 (z, ζ)]
        fun p => D.kernelConj i j p.1 p.2 := by
      filter_upwards [Filter.Eventually.prod_inl_nhds (p := (· ∈ F.overlap j i))
        ((F.isOpen_overlap j i).mem_nhds hzi) ζ] with p hp
      rw [kernelConj, F.push_of_mem 1 1 _ hp]
    refine ContinuousAt.congr ?_ hev
    have hτ : ContinuousAt (F.transition j i ∘ Prod.fst) (z, ζ) :=
      ContinuousAt.comp (g := F.transition j i) (f := Prod.fst)
        (F.contDiffAt_transition hzi (n := 0)).continuousAt continuous_fst.continuousAt
    have hτ' : ContinuousAt (deriv (F.transition j i) ∘ Prod.fst) (z, ζ) :=
      ContinuousAt.comp (g := deriv (F.transition j i)) (f := Prod.fst)
        (F.contDiffAt_deriv_transition hzi (n := 0)).continuousAt continuous_fst.continuousAt
    exact continuousAt_const.mul ((((D.continuous_sepKernelConj i).continuousAt.comp
      (hτ.prodMk continuous_snd.continuousAt)).mul (hτ'.pow 1)).mul
        ((continuous_conj.continuousAt.comp hτ').pow 1))
  · have hT := F.eventually_transition_notMem (D.hasCompactSupport_dz_χ i)
      (D.tsupport_dz_χ_subset_target i) hz hzi
    have hev : (fun _ : ℂ × ℂ => (0 : ℂ)) =ᶠ[𝓝 (z, ζ)] fun p => D.kernelConj i j p.1 p.2 := by
      filter_upwards [hT.prod_inl_nhds ζ] with p hp
      by_cases hpi : p.1 ∈ F.overlap j i
      · rw [kernelConj, F.push_of_mem 1 1 _ hpi, sepKernelConj,
          image_eq_zero_of_notMem_tsupport (hp hpi)]
        simp
      · rw [kernelConj, F.push_of_notMem 1 1 _ hpi]
        simp
    exact continuousAt_const.congr hev

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y] in
/-- **`J` is an integral operator** with kernel `kernelConj i j`. -/
theorem J_apply_eq_integral (f : ι → ℂ → ℂ) (j : ι) (z : ℂ) :
    D.J f j z = ∑ i, ∫ ζ, D.kernelConj i j z ζ * (F.coreSlice X i).indicator (f i) ζ := by
  rw [J_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hzi : z ∈ F.overlap j i
  · rw [F.push_of_mem 1 1 _ hzi]
    have h : ∀ ζ, D.kernelConj i j z ζ * (F.coreSlice X i).indicator (f i) ζ =
        ((Real.pi : ℂ)⁻¹ * dz (D.χ i) (F.transition j i z) *
          deriv (F.transition j i) z ^ 1 * conj (deriv (F.transition j i) z) ^ 1) *
          (conj (F.transition j i z - ζ)⁻¹ * D.data f i ζ) := by
      intro ζ
      rw [kernelConj, F.push_of_mem 1 1 _ hzi, sepKernelConj, data_eq_mul_indicator]
      ring
    simp_rw [h, integral_const_mul, cauchyTransformConj_eq, smul_eq_mul]
    ring
  · rw [F.push_of_notMem 1 1 _ hzi]
    simp [kernelConj, F.push_of_notMem 1 1 _ hzi]

/-- **Sup-norm bound for `J`**: `supNormOn X (J f) ≤ c · supNormOn X f` with a finite `c`. -/
theorem exists_supNormOn_J_le :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, F.supNormOn X (D.J f) ≤ c * F.supNormOn X f := by
  have hM : ∀ i j, ∃ M, ∀ p ∈ F.core j ×ˢ F.core i, ‖D.kernelConj i j p.1 p.2‖ ≤ M :=
    fun i j => ((F.isCompact_core j).prod (F.isCompact_core i)).exists_bound_of_continuousOn
      ((D.continuousOn_kernelConj i j).mono (prod_mono (F.core_subset_target j) (subset_univ _)))
  choose M hM using hM
  refine ⟨∑ j, ∑ i, ENNReal.ofReal (M i j) * volume (F.core i), ?_, fun f => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (F.isCompact_core i).measure_ne_top
  refine supNormOn_le_iff.2 fun j z hz => ?_
  have hpt : ∀ i ζ, ‖D.kernelConj i j z ζ * (F.coreSlice X i).indicator (f i) ζ‖ₑ ≤
      (F.core i).indicator (fun _ => ENNReal.ofReal (M i j) * F.supNormOn X f) ζ := by
    intro i ζ
    by_cases hζ : ζ ∈ F.coreSlice X i
    · rw [indicator_of_mem hζ (f i), indicator_of_mem hζ.1, eNorm_mul]
      refine mul_le_mul' ?_ (enorm_le_supNormOn f hζ)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM i j (z, ζ) ⟨hz.1, hζ.1⟩)
    · rw [indicator_of_notMem hζ, mul_zero, eNorm_zero]
      exact zero_le
  calc ‖D.J f j z‖ₑ
      = ‖∑ i, ∫ ζ, D.kernelConj i j z ζ * (F.coreSlice X i).indicator (f i) ζ‖ₑ := by
        rw [J_apply_eq_integral]
    _ ≤ ∑ i, ‖∫ ζ, D.kernelConj i j z ζ * (F.coreSlice X i).indicator (f i) ζ‖ₑ :=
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

#print axioms PLaplaceGenus.dz_sum
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.Q_mem
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.J_mem
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dz_Q_apply
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dz_Q_apply_of_smooth
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.continuousOn_kernelConj
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.J_apply_eq_integral
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_supNormOn_J_le
