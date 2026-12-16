import SurfaceOscillationS
import CauchyOperatorCompactDel

/-!
# Oscillation and compactness for the right inverse `T` of `∂` on continuous data

The analogue of `SurfaceOscillationS` for `R : D.FiniteRankCorrectionDel`, with
`T = Sop = Qop ∘ (I + H)⁻¹` on the slice space (`Qop u = (Q - B)(sliceExt u)`, `Q` built from the
conjugate Cauchy transform, kernel `conj (w - ζ)⁻¹`).

* **Part 2** `FiniteRankCorrectionDel.tendsto_Sop_mulPhase` (and `_neg`) : `T (E_k^{±1} u) → 0`.
* **Part 3** `FiniteRankCorrectionDel.eventually_uniform_Sop_mulPhase` (and `_neg`) : uniformly
  on compact subsets of the slice space.
* **Part 4** `tendsto_opNorm_exponentialKernel` : with `S`, `T` the two right inverses on
  continuous data and any bounded `M` on the slice space (e.g. multiplication by the coefficient of
  `Q = q dV_g / (2i)`, `tendsto_opNorm_exponentialKernel_mul`),
  `‖K_k‖ = ‖S ∘ E_k⁻¹ ∘ T ∘ E_k ∘ M‖ → 0` as `k → ∞`.
-/

open Set Filter Function Complex MeasureTheory Metric Bornology
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} {F : HolChartFamily Y ι}

namespace ParametrixData

variable [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {X : Set Y} {D : F.ParametrixData X}
  {Φ : Y → ℂ}

/-- **`Q (E_k u) → 0` uniformly on each core slice.** -/
theorem unifNull_Q_mulPhase [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) (u : F.SliceSpace X) (j : ι) :
    UnifNull (cobounded ℂ) (fun k z => D.Q (sliceExt (F.mulPhase hX Φ k u)) j z)
      (F.coreSlice X j) := by
  have hQ : (fun k z => D.Q (sliceExt (F.mulPhase hX Φ k u)) j z) = fun k z => ∑ i,
      F.push 0 1 i (fun w => D.χ i w *
        cauchyTransformConj (D.data (sliceExt (F.mulPhase hX Φ k u)) i) w) j z := by
    funext k z
    exact D.Q_apply _ j z
  rw [hQ]
  refine UnifNull.sum fun i => ?_
  refine unifNull_push hX 0 1 i j (D.hasCompactSupport_χ i) (D.tsupport_χ_subset_target i) ?_
    fun k w hw => by rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
  obtain ⟨Kc, hKc0, hKc⟩ := D.exists_bound_χ i
  have hT := fun (ε : ℝ) (hε : 0 < ε) => eventually_uniform_cauchy_oscillation
    (D.hasCompactSupport_χ i)
    (F.isCompact_coreSlice hX i) (fun k => continuousOn_phaseFactor (hΦ.continuousOn i) k)
    (fun k ζ _ => (norm_phaseFactor Φ k i ζ).le) (hΦ.oscillatesOn hX i)
    (c := fun x => conj x⁻¹) (Complex.continuous_conj.measurable.comp measurable_inv)
    (Complex.continuous_conj.comp_continuousOn continuousOn_inv₀)
    (fun x => by rw [Complex.norm_conj, norm_inv])
    (g := fun ζ => D.loc i ζ * sliceExt u i ζ)
    ((D.contDiff_loc i).continuous.continuousOn.mul (continuousOn_sliceExt u i)) hε
  intro ε hε
  filter_upwards [hT (ε / (Kc + 1)) (by positivity)] with k hk w _
  by_cases hw : w ∈ tsupport (D.χ i)
  · have hL : ‖cauchyTransformConj (D.data (sliceExt (F.mulPhase hX Φ k u)) i) w‖ ≤
        ε / (Kc + 1) := by
      rw [cauchyTransformConj_eq, smul_eq_mul, data_sliceExt_mulPhase hX hΦ]
      refine (norm_pi_inv_mul_le _).trans ?_
      simpa only [smul_eq_mul] using hk w hw
    rw [norm_mul]
    calc ‖D.χ i w‖ * ‖cauchyTransformConj (D.data (sliceExt (F.mulPhase hX Φ k u)) i) w‖
        ≤ Kc * (ε / (Kc + 1)) := mul_le_mul (hKc w) hL (norm_nonneg _) hKc0
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul, norm_zero]
    exact hε.le

namespace FiniteRankCorrectionDel

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] (R : D.FiniteRankCorrectionDel)

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- The coefficient functionals of `B` on `E_k u` tend to zero. -/
theorem tendsto_coeff_mulPhase (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (u : F.SliceSpace X) (i : ι) (t : R.T i) :
    Tendsto (fun k => R.coeff (sliceExt (F.mulPhase hX Φ k u)) i t) (cobounded ℂ) (𝓝 0) := by
  refine ((hΦ.oscillatesOn hX i) (fun ζ => (R.φ i t ζ : ℂ) * sliceExt u i ζ)
    (((continuous_ofReal.comp (R.continuous_φ i t)).continuousOn.mul
      (continuousOn_sliceExt u i)).integrableOn_compact (F.isCompact_coreSlice hX i))).congr
    fun k => ?_
  simp only [coeff]
  rw [indicator_sliceExt_mulPhase hX hΦ.continuousOn]
  congr 1
  funext ζ
  by_cases hζ : ζ ∈ F.coreSlice X i
  · rw [indicator_of_mem hζ, indicator_of_mem hζ]; ring
  · rw [indicator_of_notMem hζ, indicator_of_notMem hζ, mul_zero, mul_zero]

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- **`B (E_k u) → 0` uniformly on each core slice.** -/
theorem unifNull_B_mulPhase (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (u : F.SliceSpace X) (j : ι) :
    UnifNull (cobounded ℂ) (fun k z =>
      ((R.B (sliceExt (F.mulPhase hX Φ k u)) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z)
      (F.coreSlice X j) := by
  have hB : (fun k z =>
      ((R.B (sliceExt (F.mulPhase hX Φ k u)) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z) =
      fun k z => ∑ i, ∑ t, R.coeff (sliceExt (F.mulPhase hX Φ k u)) i t *
        ((R.v i t : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z := by
    funext k z
    exact R.coe_B_apply _ j z
  rw [hB]
  refine UnifNull.sum fun i => UnifNull.sum fun t => ?_
  obtain ⟨Mv, hMv⟩ := (F.isCompact_coreSlice hX j).exists_bound_of_continuousOn
    ((((R.v i t).2.2 j).continuousOn).mono (F.coreSlice_subset_target X j))
  exact UnifNull.const_mul (R.tendsto_coeff_mulPhase hX hΦ u i t) hMv

/-- **`H (E_k u) → 0` uniformly on each core slice** (continuous kernel). -/
theorem unifNull_Hop_mulPhase (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (u : F.SliceSpace X) (j : ι) :
    UnifNull (cobounded ℂ)
      (fun k z => F.kernelOp X R.corrKernel (sliceExt (F.mulPhase hX Φ k u)) j z)
      (F.coreSlice X j) := by
  have hH : (fun k z => F.kernelOp X R.corrKernel (sliceExt (F.mulPhase hX Φ k u)) j z) =
      fun k z => ∑ i, ∫ ζ, R.corrKernel i j z ζ * (F.coreSlice X i).indicator
        (fun ζ => F.phaseFactor Φ k i ζ * sliceExt u i ζ) ζ := by
    funext k z
    simp only [kernelOp, indicator_sliceExt_mulPhase hX hΦ.continuousOn]
  rw [hH]
  refine UnifNull.sum fun i => ?_
  intro ε hε
  exact eventually_uniform_oscillation (Kn := R.corrKernel i j) (F.isCompact_coreSlice hX j)
    (F.isCompact_coreSlice hX i) (fun k => continuousOn_phaseFactor (hΦ.continuousOn i) k)
    (fun k ζ _ => (norm_phaseFactor Φ k i ζ).le) (hΦ.oscillatesOn hX i)
    ((R.continuousOn_corrKernel i j).mono (prod_mono (F.coreSlice_subset_target X j)
      (subset_univ _))) (continuousOn_sliceExt u i) hε

theorem tendsto_Hop_mulPhase (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (u : F.SliceSpace X) :
    Tendsto (fun k => R.Hop hX (F.mulPhase hX Φ k u)) (cobounded ℂ) (𝓝 0) :=
  tendsto_slice_of_unifNull
    (a := fun k j z => F.kernelOp X R.corrKernel (sliceExt (F.mulPhase hX Φ k u)) j z)
    (fun _ _ _ => rfl) (R.unifNull_Hop_mulPhase hX hΦ u)

theorem tendsto_Qop_mulPhase (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (u : F.SliceSpace X) :
    Tendsto (fun k => R.Qop hX (F.mulPhase hX Φ k u)) (cobounded ℂ) (𝓝 0) :=
  tendsto_slice_of_unifNull (a := fun k j z => R.PB (F.mulPhase hX Φ k u) j z)
    (fun _ _ _ => rfl) fun j => (D.unifNull_Q_mulPhase hX hΦ u j).sub
      (R.unifNull_B_mulPhase hX hΦ u j)

/-- **Lemma "Oscillation and compactness", pointwise part for `T`**: for every fixed `u` in the
slice space, `T (E_k u) → 0` in the sup norm over the core slices as `k → ∞`. -/
theorem tendsto_Sop_mulPhase (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (u : F.SliceSpace X) :
    Tendsto (fun k => R.Sop hX (F.mulPhase hX Φ k u)) (cobounded ℂ) (𝓝 0) :=
  tendsto_comp_resolvent (R.Qop hX) (R.resolvent hX) (R.Hop hX) (R.resolvent_spec' hX)
    (v := fun k => F.mulPhase hX Φ k u)
    (R.tendsto_Qop_mulPhase hX hΦ u) (R.tendsto_Hop_mulPhase hX hΦ u)

/-- The same for `E_k⁻¹ = E_{-k}`. -/
theorem tendsto_Sop_mulPhase_neg (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (u : F.SliceSpace X) :
    Tendsto (fun k => R.Sop hX (F.mulPhase hX Φ (-k) u)) (cobounded ℂ) (𝓝 0) :=
  (R.tendsto_Sop_mulPhase hX hΦ u).comp tendsto_neg_cobounded

/-- **Uniformity on compact sets** for `T`. -/
theorem eventually_uniform_Sop_mulPhase (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    {K : Set (F.SliceSpace X)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cobounded ℂ, ∀ u ∈ K, ‖R.Sop hX (F.mulPhase hX Φ k u)‖ ≤ ε :=
  eventually_uniform_comp_of_pointwise (R.Sop hX) (F.mulPhase hX Φ)
    (norm_mulPhase_le hX hΦ.continuousOn) (R.tendsto_Sop_mulPhase hX hΦ) hK hε

theorem eventually_uniform_Sop_mulPhase_neg (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    {K : Set (F.SliceSpace X)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cobounded ℂ, ∀ u ∈ K, ‖R.Sop hX (F.mulPhase hX Φ (-k) u)‖ ≤ ε :=
  tendsto_neg_cobounded.eventually (R.eventually_uniform_Sop_mulPhase hX hΦ hK hε)

end FiniteRankCorrectionDel

/-- **Lemma "Existence and differentiated leading term", operator-norm step**: with `S` the right
inverse of `∂̄` and `T` the right inverse of `∂` on continuous data, and any bounded operator `M`
on the slice space, the operators `K_k = S ∘ E_k⁻¹ ∘ T ∘ E_k ∘ M` satisfy `‖K_k‖ → 0` as `k → ∞`
(in `cobounded ℂ`, i.e. uniformly in the direction of `k`). -/
theorem tendsto_opNorm_exponentialKernel [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) {D' : F.ParametrixData X} (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (M : F.SliceSpace X →L[ℂ] F.SliceSpace X) :
    Tendsto (fun k => ‖((RS.Sop hX).comp (F.mulPhase hX Φ (-k))).comp
      ((RT.Sop hX).comp ((F.mulPhase hX Φ k).comp M))‖) (cobounded ℂ) (𝓝 0) :=
  RS.tendsto_opNorm_Sop_mulPhase_comp_compact hX hΦ (RT.Sop hX) (RT.isCompactOperator_Sop hX) M

/-- The same with `M` the multiplication by a coefficient family `q` on the core slices. -/
theorem tendsto_opNorm_exponentialKernel_mul [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) {D' : F.ParametrixData X} (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (q : F.SliceSpace X) :
    Tendsto (fun k => ‖((RS.Sop hX).comp (F.mulPhase hX Φ (-k))).comp
      ((RT.Sop hX).comp ((F.mulPhase hX Φ k).comp
        (ContinuousLinearMap.mul ℂ (F.SliceSpace X) q)))‖) (cobounded ℂ) (𝓝 0) :=
  tendsto_opNorm_exponentialKernel hX hΦ RS RT _

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.unifNull_Q_mulPhase
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.tendsto_Sop_mulPhase
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.tendsto_Sop_mulPhase_neg
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.eventually_uniform_Sop_mulPhase
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.eventually_uniform_Sop_mulPhase_neg
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_opNorm_exponentialKernel
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_opNorm_exponentialKernel_mul
