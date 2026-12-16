import CauchyOperatorIntegralNorm
import CauchyOperatorInverse

/-!
# The right inverse `S` of `∂̄` on integrable data (Lemma 3, part 2 for `S`)

With `R : D.FiniteRankCorrection`, `H = K - ∂̄ B` and `S = (P - B)(I + H)⁻¹` on continuous data
(`FiniteRankCorrection.S`), the second formula `S = P - B - (P - B)(I + H)⁻¹ H` extends `S` to
integrable data:

* `FiniteRankCorrection.resH f = (I + H)⁻¹ H f` (on the core slices, extended by zero; `H f` is
  the kernel integral `kernelOp corrKernel f`, continuous on the slices for integrable `f`);
* `FiniteRankCorrection.S1 f = P f - B f - (P - B) (resH f)`;
* `FiniteRankCorrection.S_eq_S1` : `S f = S1 f` for data continuous on the core slices.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

/-! ### Elementary properties of the chartwise norms -/

theorem lpNormOn_add_le {r : ℝ≥0∞} (hr : 1 ≤ r) (a b : ι → ℂ → ℂ) :
    F.lpNormOn X r (a + b) ≤ F.lpNormOn X r a + F.lpNormOn X r b := by
  simp only [lpNormOn, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => eLpNorm_add_le hr

theorem lpNormOn_sub_le {r : ℝ≥0∞} (hr : 1 ≤ r) (a b : ι → ℂ → ℂ) :
    F.lpNormOn X r (a - b) ≤ F.lpNormOn X r a + F.lpNormOn X r b := by
  simp only [lpNormOn, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => eLpNorm_sub_le hr

theorem lpNormOn_smul (r : ℝ≥0∞) (c : ℂ) (a : ι → ℂ → ℂ) :
    F.lpNormOn X r (c • a) = ‖c‖ₑ * F.lpNormOn X r a := by
  simp only [lpNormOn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => eLpNorm_const_smul c (a i) r _

theorem lpNormOn_sum_le {κ : Type*} (s : Finset κ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (a : κ → ι → ℂ → ℂ) :
    F.lpNormOn X r (∑ k ∈ s, a k) ≤ ∑ k ∈ s, F.lpNormOn X r (a k) := by
  simp only [lpNormOn]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_apply]
  exact eLpNorm_sum_le hr

/-! ### Measurability of extensions by zero -/

omit [Fintype ι] in
theorem measurable_sliceExt [T2Space Y] (hX : IsCompact X) (u : F.SliceSpace X) (i : ι) :
    Measurable (sliceExt u i) := by
  classical
  have h : sliceExt u i = (F.coreSlice X i).piecewise (sliceExt u i) 0 := by
    funext z
    by_cases hz : z ∈ F.coreSlice X i
    · simp [hz]
    · simp [hz, sliceExt_of_notMem u hz]
  rw [h]
  exact (continuousOn_sliceExt u i).measurable_piecewise continuousOn_const
    (F.isCompact_coreSlice hX i).measurableSet

namespace ParametrixData

/-! ### Dependence on the core slices only, and linearity -/

omit [Fintype ι] in
theorem data_congr (D : F.ParametrixData X) {f f' : ι → ℂ → ℂ}
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, f i z = f' i z) (i : ι) : D.data f i = D.data f' i := by
  funext w
  simp only [data]
  exact congrFun (indicator_congr fun z hz => by simp only [h i z hz]) w

theorem P_congr (D : F.ParametrixData X) {f f' : ι → ℂ → ℂ}
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, f i z = f' i z) : D.P f = D.P f' := by
  simp only [P, D.data_congr h]

theorem P_sub [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] (D : F.ParametrixData X) (hX : IsCompact X)
    {f g : ι → ℂ → ℂ} (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) : D.P (f - g) = D.P f - D.P g := by
  have h := D.P_add hX (f := f - g) (g := g) (fun i => (hf i).sub (hg i)) hg
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

namespace FiniteRankCorrection

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] {D : F.ParametrixData X} (R : D.FiniteRankCorrection)

theorem coeff_congr {f f' : ι → ℂ → ℂ} (h : ∀ i, ∀ z ∈ F.coreSlice X i, f i z = f' i z) :
    R.coeff f = R.coeff f' := by
  funext i t
  simp only [coeff]
  congr 1
  funext ζ
  rw [indicator_congr fun z hz => h i z hz]

theorem B_congr {f f' : ι → ℂ → ℂ} (h : ∀ i, ∀ z ∈ F.coreSlice X i, f i z = f' i z) :
    R.B f = R.B f' := by
  simp only [B, R.coeff_congr h]

variable [T2Space Y]

theorem coeff_sub (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) (i : ι) (t : R.T i) :
    R.coeff (f - g) i t = R.coeff f i t - R.coeff g i t := by
  simp only [coeff, Pi.sub_apply, indicator_sub', mul_sub]
  exact integral_sub
    (integrable_mul_indicator hX (continuous_ofReal.comp (R.continuous_φ i t)).continuousOn (hf i))
    (integrable_mul_indicator hX (continuous_ofReal.comp (R.continuous_φ i t)).continuousOn (hg i))

theorem B_sub (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) : R.B (f - g) = R.B f - R.B g := by
  simp only [B, R.coeff_sub hX hf hg]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ =>
      Subtype.ext (by simp only [SetLike.val_smul, Submodule.coe_sub, sub_smul])

/-! ### The extension to integrable data -/

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

/-- `(I + H)⁻¹ H f` on the core slices, extended by zero. Here `H f` is the kernel integral
`kernelOp corrKernel f`, which is continuous on the core slices for integrable `f`. -/
def resH (hX : IsCompact X) (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  sliceExt (R.resolvent hX (sliceRestr' F hX (F.kernelOp X R.corrKernel f)))

/-- **The extension of `S` to integrable data**: `S₁ = P - B - (P - B)(I + H)⁻¹ H`. -/
def S1 (hX : IsCompact X) (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  D.P f - ((R.B f : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) -
    (D.P (R.resH hX f) - ((R.B (R.resH hX f) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ))

/-- `H` commutes with its resolvent. -/
theorem resolvent_Hop (hX : IsCompact X) (w : F.SliceSpace X) :
    R.resolvent hX (R.Hop hX w) = R.Hop hX (R.resolvent hX w) := by
  set u := Units.oneSub (-R.Hop hX) (R.norm_neg_Hop_lt_one hX)
  have hc : Commute (R.Hop hX) (u : F.SliceSpace X →L[ℂ] F.SliceSpace X) := by
    simp only [u, Units.val_oneSub, sub_neg_eq_add]
    exact (Commute.one_right _).add_right (Commute.refl _)
  have h := hc.units_inv_right.eq
  exact (congrArg (fun T : F.SliceSpace X →L[ℂ] F.SliceSpace X => T w) h).symm

/-- **The two formulas agree on continuous data**: `S f = S₁ f`. -/
theorem S_eq_S1 (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) : R.S hX f = R.S1 hX f := by
  set g := R.resH hX f with hgdef
  have hrestr : sliceRestr' F hX (F.kernelOp X R.corrKernel f) =
      R.Hop hX (sliceRestr' F hX f) := by
    funext j
    ext z
    rw [sliceRestr'_eq hX (fun j => R.continuousOn_kernelOp_corr hX hcont j), sliceRestr_apply,
      Hop_apply]
    refine congrFun (congrFun (kernelOp_congr fun i ζ hζ => ?_) j) z
    rw [sliceExt_of_mem _ hζ, sliceRestr'_eq hX hcont, sliceRestr_apply]
  have hHs : ∀ i, ∀ z ∈ F.coreSlice X i, R.H (R.solve hX f) i z = g i z := by
    intro i z hz
    rw [R.H_solve hX f, hgdef, resH, sliceExt_of_mem _ hz, hrestr, R.resolvent_Hop hX, Hop_apply]
    rfl
  have hG : ∀ i, ∀ z ∈ F.coreSlice X i, R.G hX f i z = (f - g) i z := by
    intro i z hz
    simp only [G, Pi.sub_apply, hHs i z hz]
  have hgc : ∀ i, ContinuousOn (g i) (F.coreSlice X i) := fun i => continuousOn_sliceExt _ i
  have hP : D.P (R.G hX f) = D.P f - D.P g := by
    rw [D.P_congr hG, D.P_sub hX hcont hgc]
  have hB : R.B (R.G hX f) = R.B f - R.B g := by
    rw [R.B_congr hG, R.B_sub hX hcont hgc]
  simp only [S, S1, hP, hB, Submodule.coe_sub, ← hgdef]
  abel

end FiniteRankCorrection

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.S_eq_S1
