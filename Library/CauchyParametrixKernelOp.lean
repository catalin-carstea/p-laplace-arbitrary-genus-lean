import CauchyParametrixDel

/-!
# Integral operators with chart kernels; linearity and continuity of the parametrix operators

* `HolChartFamily.kernelOp X k f` : the coefficient family
  `j z ↦ ∑ i, ∫ ζ, k i j z ζ * 1_{coreSlice X i}(ζ) f_i(ζ)`.
* `supNormOn_kernelOp_le` : a uniform kernel bound `M` on the core slices gives
  `supNormOn X (kernelOp k f) ≤ M · (∑ i, |coreSlice X i|) · supNormOn X f` (uniform kernel error
  times area bounds the operator error).
* `kernelOp_add`, `kernelOp_smul`, `continuousOn_kernelOp` (continuity of outputs for integrable
  data and kernels continuous on `V × ℂ`).
* `ParametrixData.K_eq_kernelOp`, `J_eq_kernelOp`; linearity `K_add`, `K_smul`, `J_add`,
  `J_smul`, `P_add`, `P_smul`, `Q_add`, `Q_smul` for data continuous on the core slices;
  continuity `continuousOn_K`, `continuousOn_J` on chart targets.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

/-! ### Additivity of the planar Cauchy transforms for bounded compactly supported data -/

theorem cauchyTransform_add_of_bdd {f g : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hfb : ∃ C, ∀ z, ‖f z‖ ≤ C) (hfc : HasCompactSupport f) (hg : AEStronglyMeasurable g volume)
    (hgb : ∃ C, ∀ z, ‖g z‖ ≤ C) (hgc : HasCompactSupport g) :
    cauchyTransform (f + g) = cauchyTransform f + cauchyTransform g := by
  funext w
  simp only [cauchyTransform_apply, Pi.add_apply, smul_add]
  rw [integral_add (integrable_sub_inv_smul_of_bdd hf hfb hfc w)
    (integrable_sub_inv_smul_of_bdd hg hgb hgc w), smul_add]

theorem cauchyTransformConj_add_of_bdd {f g : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hfb : ∃ C, ∀ z, ‖f z‖ ≤ C) (hfc : HasCompactSupport f) (hg : AEStronglyMeasurable g volume)
    (hgb : ∃ C, ∀ z, ‖g z‖ ≤ C) (hgc : HasCompactSupport g) :
    cauchyTransformConj (f + g) = cauchyTransformConj f + cauchyTransformConj g := by
  have hconj : ∀ {u : ℂ → ℂ}, AEStronglyMeasurable u volume → (∃ C, ∀ z, ‖u z‖ ≤ C) →
      HasCompactSupport u → AEStronglyMeasurable (fun z => conj (u z)) volume ∧
        (∃ C, ∀ z, ‖conj (u z)‖ ≤ C) ∧ HasCompactSupport (fun z => conj (u z)) :=
    fun hu ⟨C, hC⟩ huc => ⟨Complex.continuous_conj.comp_aestronglyMeasurable hu,
      ⟨C, fun z => by simpa using hC z⟩, huc.comp_left (g := conj) (map_zero _)⟩
  obtain ⟨hf1, hf2, hf3⟩ := hconj hf hfb hfc
  obtain ⟨hg1, hg2, hg3⟩ := hconj hg hgb hgc
  funext w
  have h := congrFun (cauchyTransform_add_of_bdd hf1 hf2 hf3 hg1 hg2 hg3) w
  simp only [cauchyTransformConj, Pi.add_apply, map_add] at h ⊢
  rw [show (fun z => conj (f z) + conj (g z)) = (fun z => conj (f z)) + fun z => conj (g z)
    from rfl, h, map_add]

theorem cauchyTransformConj_smul (c : ℂ) (f : ℂ → ℂ) :
    cauchyTransformConj (c • f) = c • cauchyTransformConj f := by
  funext w
  simp only [cauchyTransformConj, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [show (fun z => conj c * conj (f z)) = conj c • fun z => conj (f z) from rfl,
    cauchyTransform_smul]
  simp

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### Integral operators with chart kernels -/

/-- The integral operator with chart kernels `k i j` (from chart `i`, variable `ζ`, to chart `j`,
variable `z`), acting on the data over `X`. -/
def kernelOp [Fintype ι] (X : Set Y) (k : ι → ι → ℂ → ℂ → ℂ) (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  fun j z => ∑ i, ∫ ζ, k i j z ζ * (F.coreSlice X i).indicator (f i) ζ

variable {F} [Fintype ι] {X : Set Y}

/-- **Operator bound from a uniform kernel bound**. -/
theorem supNormOn_kernelOp_le {k : ι → ι → ℂ → ℂ → ℂ} {M : ℝ}
    (hk : ∀ i j, ∀ z ∈ F.coreSlice X j, ∀ ζ ∈ F.coreSlice X i, ‖k i j z ζ‖ ≤ M)
    (f : ι → ℂ → ℂ) :
    F.supNormOn X (F.kernelOp X k f) ≤
      ENNReal.ofReal M * (∑ i, volume (F.coreSlice X i)) * F.supNormOn X f := by
  refine supNormOn_le_iff.2 fun j z hz => ?_
  have hpt : ∀ i ζ, ‖k i j z ζ * (F.coreSlice X i).indicator (f i) ζ‖ₑ ≤
      (F.coreSlice X i).indicator (fun _ => ENNReal.ofReal M * F.supNormOn X f) ζ := by
    intro i ζ
    by_cases hζ : ζ ∈ F.coreSlice X i
    · rw [indicator_of_mem hζ (f i), indicator_of_mem hζ, eNorm_mul]
      refine mul_le_mul' ?_ (enorm_le_supNormOn f hζ)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hk i j z hz ζ hζ)
    · rw [indicator_of_notMem hζ, mul_zero, eNorm_zero]
      exact zero_le
  calc ‖F.kernelOp X k f j z‖ₑ
      ≤ ∑ i, ‖∫ ζ, k i j z ζ * (F.coreSlice X i).indicator (f i) ζ‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ i, ENNReal.ofReal M * F.supNormOn X f * volume (F.coreSlice X i) :=
        Finset.sum_le_sum fun i _ => (eNorm_integral_le_lintegral_eNorm _).trans
          ((lintegral_mono (hpt i)).trans (lintegral_indicator_const_le _ _))
    _ = ENNReal.ofReal M * (∑ i, volume (F.coreSlice X i)) * F.supNormOn X f := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem kernelOp_smul (k : ι → ι → ℂ → ℂ → ℂ) (c : ℂ) (f : ι → ℂ → ℂ) :
    F.kernelOp X k (c • f) = c • F.kernelOp X k f := by
  funext j z
  simp only [kernelOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext ζ
  by_cases hζ : ζ ∈ F.coreSlice X i
  · rw [indicator_of_mem hζ, indicator_of_mem hζ, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [indicator_of_notMem hζ, indicator_of_notMem hζ]
    ring

/-- Additivity of `kernelOp` for data with integrable kernel products. -/
theorem kernelOp_add {k : ι → ι → ℂ → ℂ → ℂ} {f g : ι → ℂ → ℂ}
    (hf : ∀ i j z, Integrable fun ζ => k i j z ζ * (F.coreSlice X i).indicator (f i) ζ)
    (hg : ∀ i j z, Integrable fun ζ => k i j z ζ * (F.coreSlice X i).indicator (g i) ζ) :
    F.kernelOp X k (f + g) = F.kernelOp X k f + F.kernelOp X k g := by
  funext j z
  simp only [kernelOp, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_add (hf i j z) (hg i j z)]
  congr 1
  funext ζ
  by_cases hζ : ζ ∈ F.coreSlice X i
  · rw [indicator_of_mem hζ, indicator_of_mem hζ, indicator_of_mem hζ, Pi.add_apply]
    ring
  · rw [indicator_of_notMem hζ, indicator_of_notMem hζ, indicator_of_notMem hζ]
    ring

omit [Fintype ι] in
/-- Integrability of a kernel column against continuous data. -/
theorem integrable_mul_indicator [T2Space Y] (hX : IsCompact X) {i : ι} {u v : ℂ → ℂ}
    (hu : ContinuousOn u (F.coreSlice X i)) (hv : ContinuousOn v (F.coreSlice X i)) :
    Integrable fun ζ => u ζ * (F.coreSlice X i).indicator v ζ := by
  have h : (fun ζ => u ζ * (F.coreSlice X i).indicator v ζ) =
      (F.coreSlice X i).indicator fun ζ => u ζ * v ζ :=
    funext fun ζ => (indicator_mul_right _ _ _).symm
  rw [h, integrable_indicator_iff (F.isCompact_coreSlice hX i).measurableSet]
  exact (hu.mul hv).integrableOn_compact (F.isCompact_coreSlice hX i)

omit [Fintype ι] in
theorem integrable_indicator_coreSlice [T2Space Y] (hX : IsCompact X) {i : ι} {v : ℂ → ℂ}
    (hv : ContinuousOn v (F.coreSlice X i)) : Integrable ((F.coreSlice X i).indicator v) :=
  (integrable_indicator_iff (F.isCompact_coreSlice hX i).measurableSet).2
    (hv.integrableOn_compact (F.isCompact_coreSlice hX i))

/-- **Continuity of outputs.** If the kernels `k i j` are continuous on `V × ℂ` (`V` open) and
the data are integrable, then `kernelOp k f` is continuous on `V` in chart `j`. -/
theorem continuousOn_kernelOp {k : ι → ι → ℂ → ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) {j : ι}
    (hk : ∀ i, ContinuousOn (fun p : ℂ × ℂ => k i j p.1 p.2) (V ×ˢ univ)) {f : ι → ℂ → ℂ}
    (hf : ∀ i, Integrable ((F.coreSlice X i).indicator (f i))) :
    ContinuousOn (F.kernelOp X k f j) V := by
  intro z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  have hsum : F.kernelOp X k f j =
      fun z => ∑ i, ∫ ζ, k i j z ζ * (F.coreSlice X i).indicator (f i) ζ := rfl
  rw [hsum]
  refine tendsto_finsetSum (f := fun i z => ∫ ζ, k i j z ζ * (F.coreSlice X i).indicator (f i) ζ)
    _ fun i _ => ?_
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV z₀ hz₀
  have hcb : Metric.closedBall z₀ (r / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrV
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ (r / 2)).prod (F.isCompact_core i)).exists_bound_of_continuousOn
    ((hk i).mono (prod_mono hcb (subset_univ _)))
  have hkcol : ∀ z ∈ V, Continuous (k i j z) := fun z hz =>
    continuous_iff_continuousAt.2 fun ζ =>
      ((hk i).continuousAt ((hV.prod isOpen_univ).mem_nhds ⟨hz, mem_univ ζ⟩)).comp
        (f := fun ζ : ℂ => (z, ζ)) (continuous_const.prodMk continuous_id).continuousAt
  have hball : Metric.ball z₀ (r / 2) ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by linarith)
  refine continuousAt_of_dominated (bound := fun ζ => M * ‖(F.coreSlice X i).indicator (f i) ζ‖)
    ?_ ?_ ((hf i).norm.const_mul M) ?_
  · filter_upwards [hball] with z hz
    exact (hkcol z (hcb (Metric.ball_subset_closedBall hz))).aestronglyMeasurable.mul
      (hf i).aestronglyMeasurable
  · filter_upwards [hball] with z hz
    refine ae_of_all _ fun ζ => ?_
    by_cases hζ : ζ ∈ F.coreSlice X i
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hM (z, ζ) ⟨Metric.ball_subset_closedBall hz, hζ.1⟩) (norm_nonneg _)
    · rw [indicator_of_notMem hζ]
      simp
  · refine ae_of_all _ fun ζ => ?_
    exact (((hk i).continuousAt ((hV.prod isOpen_univ).mem_nhds ⟨hz₀, mem_univ ζ⟩)).comp
      (f := fun z : ℂ => (z, ζ)) (continuous_id.prodMk continuous_const).continuousAt).mul
        continuousAt_const

/-! ### The parametrix operators -/

namespace ParametrixData

variable (D : F.ParametrixData X)

omit [Fintype ι] in
theorem data_add (f g : ι → ℂ → ℂ) (i : ι) : D.data (f + g) i = D.data f i + D.data g i := by
  funext w
  by_cases hw : w ∈ F.coreSlice X i
  · simp only [data, Pi.add_apply, indicator_of_mem hw]
    ring
  · simp only [data, Pi.add_apply, indicator_of_notMem hw, add_zero]

omit [Fintype ι] in
theorem data_smul (c : ℂ) (f : ι → ℂ → ℂ) (i : ι) : D.data (c • f) i = c • D.data f i := by
  funext w
  by_cases hw : w ∈ F.coreSlice X i
  · simp only [data, Pi.smul_apply, smul_eq_mul, indicator_of_mem hw]
    ring
  · simp only [data, Pi.smul_apply, smul_eq_mul, indicator_of_notMem hw, mul_zero]

theorem K_eq_kernelOp (f : ι → ℂ → ℂ) : D.K f = F.kernelOp X D.kernel f :=
  funext fun j => funext fun z => D.K_apply_eq_integral f j z

theorem J_eq_kernelOp (f : ι → ℂ → ℂ) : D.J f = F.kernelOp X D.kernelConj f :=
  funext fun j => funext fun z => D.J_apply_eq_integral f j z

theorem K_smul (c : ℂ) (f : ι → ℂ → ℂ) : D.K (c • f) = c • D.K f := by
  rw [K_eq_kernelOp, K_eq_kernelOp, kernelOp_smul]

theorem J_smul (c : ℂ) (f : ι → ℂ → ℂ) : D.J (c • f) = c • D.J f := by
  rw [J_eq_kernelOp, J_eq_kernelOp, kernelOp_smul]

theorem P_smul (c : ℂ) (f : ι → ℂ → ℂ) : D.P (c • f) = c • D.P f := by
  simp only [P, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← F.push_smul]
  congr 1
  funext w
  rw [D.data_smul, cauchyTransform_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem Q_smul (c : ℂ) (f : ι → ℂ → ℂ) : D.Q (c • f) = c • D.Q f := by
  simp only [Q, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← F.push_smul]
  congr 1
  funext w
  rw [D.data_smul, cauchyTransformConj_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

omit [Fintype ι] in
/-- The kernel columns `ζ ↦ kernel i j z ζ` are continuous for every `z`. -/
theorem continuous_kernel_right [IsManifold 𝓘(ℂ, ℂ) 1 Y]
    (i j : ι) (z : ℂ) : Continuous (D.kernel i j z) := by
  by_cases hz : z ∈ (F.chart j).target
  · have h : ContinuousOn ((fun p : ℂ × ℂ => D.kernel i j p.1 p.2) ∘ fun ζ : ℂ => (z, ζ)) univ :=
      (D.continuousOn_kernel i j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun ζ _ => ⟨hz, mem_univ ζ⟩
    exact continuousOn_univ.1 h
  · have h0 : D.kernel i j z = fun _ => 0 := funext fun ζ => by
      rw [kernel, F.push_of_notMem 0 1 _ fun h => hz h.1, mul_zero]
    rw [h0]
    exact continuous_const

omit [Fintype ι] in
theorem continuous_kernelConj_right [IsManifold 𝓘(ℂ, ℂ) 1 Y]
    (i j : ι) (z : ℂ) : Continuous (D.kernelConj i j z) := by
  by_cases hz : z ∈ (F.chart j).target
  · have h : ContinuousOn ((fun p : ℂ × ℂ => D.kernelConj i j p.1 p.2) ∘
        fun ζ : ℂ => (z, ζ)) univ :=
      (D.continuousOn_kernelConj i j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun ζ _ => ⟨hz, mem_univ ζ⟩
    exact continuousOn_univ.1 h
  · have h0 : D.kernelConj i j z = fun _ => 0 := funext fun ζ => by
      rw [kernelConj, F.push_of_notMem 1 1 _ fun h => hz h.1, mul_zero]
    rw [h0]
    exact continuous_const

/-- Additivity of `K` on data continuous on the core slices. -/
theorem K_add [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) : D.K (f + g) = D.K f + D.K g := by
  simp only [K_eq_kernelOp]
  exact kernelOp_add
    (fun i j z => integrable_mul_indicator hX (D.continuous_kernel_right i j z).continuousOn (hf i))
    (fun i j z => integrable_mul_indicator hX (D.continuous_kernel_right i j z).continuousOn (hg i))

/-- Additivity of `J` on data continuous on the core slices. -/
theorem J_add [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) : D.J (f + g) = D.J f + D.J g := by
  simp only [J_eq_kernelOp]
  exact kernelOp_add
    (fun i j z => integrable_mul_indicator hX
      (D.continuous_kernelConj_right i j z).continuousOn (hf i))
    (fun i j z => integrable_mul_indicator hX
      (D.continuous_kernelConj_right i j z).continuousOn (hg i))

/-- Additivity of `P` on data continuous on the core slices. -/
theorem P_add (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) : D.P (f + g) = D.P f + D.P g := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← F.push_add]
  congr 1
  funext w
  rw [D.data_add, cauchyTransform_add_of_bdd (D.integrable_data hX (hf i)).1
    (D.bdd_data hX (hf i)) (D.hasCompactSupport_data hX f i) (D.integrable_data hX (hg i)).1
    (D.bdd_data hX (hg i)) (D.hasCompactSupport_data hX g i)]
  simp only [Pi.add_apply]
  ring

/-- Additivity of `Q` on data continuous on the core slices. -/
theorem Q_add (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) : D.Q (f + g) = D.Q f + D.Q g := by
  simp only [Q, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← F.push_add]
  congr 1
  funext w
  rw [D.data_add, cauchyTransformConj_add_of_bdd (D.integrable_data hX (hf i)).1
    (D.bdd_data hX (hf i)) (D.hasCompactSupport_data hX f i) (D.integrable_data hX (hg i)).1
    (D.bdd_data hX (hg i)) (D.hasCompactSupport_data hX g i)]
  simp only [Pi.add_apply]
  ring

/-- `K f` is continuous on every chart target, for integrable data. -/
theorem continuousOn_K [IsManifold 𝓘(ℂ, ℂ) 1 Y] {f : ι → ℂ → ℂ}
    (hf : ∀ i, Integrable ((F.coreSlice X i).indicator (f i))) (j : ι) :
    ContinuousOn (D.K f j) (F.chart j).target := by
  rw [K_eq_kernelOp]
  exact continuousOn_kernelOp (F.chart j).open_target (fun i => D.continuousOn_kernel i j) hf

/-- `J f` is continuous on every chart target, for integrable data. -/
theorem continuousOn_J [IsManifold 𝓘(ℂ, ℂ) 1 Y] {f : ι → ℂ → ℂ}
    (hf : ∀ i, Integrable ((F.coreSlice X i).indicator (f i))) (j : ι) :
    ContinuousOn (D.J f j) (F.chart j).target := by
  rw [J_eq_kernelOp]
  exact continuousOn_kernelOp (F.chart j).open_target (fun i => D.continuousOn_kernelConj i j) hf

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.cauchyTransform_add_of_bdd
#print axioms PLaplaceGenus.cauchyTransformConj_add_of_bdd
#print axioms PLaplaceGenus.cauchyTransformConj_smul
#print axioms PLaplaceGenus.HolChartFamily.supNormOn_kernelOp_le
#print axioms PLaplaceGenus.HolChartFamily.kernelOp_add
#print axioms PLaplaceGenus.HolChartFamily.kernelOp_smul
#print axioms PLaplaceGenus.HolChartFamily.continuousOn_kernelOp
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.K_add
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.K_smul
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.J_add
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.J_smul
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.P_add
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.P_smul
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.Q_add
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.Q_smul
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.continuousOn_K
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.continuousOn_J
