import DegeneratePhaseSurfaceChart
import GaussianLocalizationSurface

/-!
# Lemma 12, interior part on `M`: from the slice `L¹` norm to the bulk measure

* `HolChartFamily.SliceComparison` : a measure `μ` on `M`, read on `Y` through `ψ`, is dominated by
  `C ×` the Lebesgue measure on the core slices.
* `integral_norm_le_lpNormOn` : `∫ ‖h‖ dμ ≤ C · ‖u‖_{L¹(slices)}` when `h = hY ∘ ψ` and `hY` reads as
  `sliceExt u` on the core slices.
* `tendsto_rpow_mul_integral_of_sliceComparison` : the limit `hμ` of
  `nonempty_surfaceCGOAt_of_fiber`.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology
open scoped Manifold Topology ENNReal

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

variable (F X) in
/-- **Slice comparison.** Integrals against `μ` of functions pulled back by `ψ` are dominated by
`C ×` the sum of the Lebesgue integrals of their chart readings over the core slices. -/
def SliceComparison {M : Type*} [MeasurableSpace M] (μ : Measure M) (ψ : M → Y) (C : ℝ≥0∞) :
    Prop :=
  ∀ G : Y → ℝ≥0∞, Measurable (fun x => G (ψ x)) →
    ∫⁻ x, G (ψ x) ∂μ ≤ C * ∑ i, ∫⁻ z in F.coreSlice X i, G ((F.chart i).symm z)

theorem lpNormOn_sliceExt_lt_top [T2Space Y] (hX : IsCompact X) (u : F.SliceSpace X) :
    F.lpNormOn X 1 (sliceExt u) < ∞ := by
  unfold lpNormOn
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  have hfin : volume (F.coreSlice X i) < ∞ := (F.isCompact_coreSlice hX i).measure_lt_top
  refine (eLpNorm_le_of_ae_bound (C := ‖u‖) (measurable_sliceExt hX u i).aestronglyMeasurable
    (Eventually.of_forall fun z =>
    norm_sliceExt_le u i z)).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by simp) ?_) ENNReal.ofReal_lt_top
  rw [Measure.restrict_apply_univ]
  exact hfin.ne

/-- **Domination of the bulk `L¹` norm by the slice `L¹` norm.** -/
theorem integral_norm_le_lpNormOn [T2Space Y] (hX : IsCompact X) {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {ψ : M → Y} {C : ℝ≥0∞} (hcmp : F.SliceComparison X μ ψ C) (hC : C ≠ ∞)
    {h : M → ℂ} (hm : Measurable h) {hY : Y → ℂ} (hhY : ∀ x, h x = hY (ψ x))
    {u : F.SliceSpace X}
    (hu : ∀ i, ∀ z ∈ F.coreSlice X i, hY ((F.chart i).symm z) = sliceExt u i z) :
    ∫ x, ‖h x‖ ∂μ ≤ C.toReal * (F.lpNormOn X 1 (sliceExt u)).toReal := by
  have h1 : ∫ x, ‖h x‖ ∂μ ≤ (∫⁻ x, ‖h x‖ₑ ∂μ).toReal := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun x => ?_
    rw [norm_norm, ofReal_norm]
  have h2 : ∫⁻ x, ‖h x‖ₑ ∂μ ≤ C * F.lpNormOn X 1 (sliceExt u) := by
    have hG := hcmp (fun y => ‖hY y‖ₑ) (by
      have : (fun x => ‖hY (ψ x)‖ₑ) = fun x => ‖h x‖ₑ := funext fun x => by rw [hhY]
      rw [this]
      exact hm.eNorm)
    have e1 : (fun x => ‖h x‖ₑ) = fun x => ‖hY (ψ x)‖ₑ := funext fun x => by rw [hhY]
    rw [e1]
    refine hG.trans (le_of_eq ?_)
    congr 1
    unfold lpNormOn
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_sliceExt hX u i).aestronglyMeasurable]
    exact setLIntegral_congr_fun_ae ((F.isCompact_coreSlice hX i).measurableSet)
      (Eventually.of_forall fun z hz => by rw [hu i z hz])
  refine h1.trans ?_
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (lpNormOn_sliceExt_lt_top hX u).ne) h2

/-- **The limit `hμ`** (`eq:small`, interior) for a remainder `ρ = ρY ∘ ψ` whose chart readings on
the core slices are the slice functions `r k`, given the interior conclusion of Lemma 12. -/
theorem tendsto_rpow_mul_integral_of_sliceComparison [T2Space Y] (hX : IsCompact X)
    {M : Type*} [MeasurableSpace M] {μ : Measure M} {ψ : M → Y} {C : ℝ≥0∞}
    (hcmp : F.SliceComparison X μ ψ C) (hC : C ≠ ∞)
    {ρ : ℂ → M → ℂ} {ρY : ℂ → Y → ℂ} (hρ : ∀ k x, ρ k x = ρY k (ψ x))
    (hmeas : ∀ᶠ k in cobounded ℂ, Measurable (ρ k)) {r : ℂ → F.SliceSpace X}
    (hrel : ∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
      ρY k ((F.chart i).symm z) = sliceExt (r k) i z) {D : ℝ}
    (hL : Tendsto (fun k : ℂ => (F.lpNormOn X 1 (sliceExt (r k))).toReal / (‖k‖ ^ (-1 / D)) ^ 2)
      (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / D) * ∫ x, ‖ρ k x‖ ∂μ) (cobounded ℂ) (𝓝 0) := by
  refine tendsto_rpow_mul_of_le_div_sq (C := C.toReal)
    (fun k => integral_nonneg fun x => norm_nonneg _) ?_ hL
  filter_upwards [hmeas, hrel] with k hk hkr
  exact integral_norm_le_lpNormOn hX hcmp hC hk (hρ k) hkr

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) Y] {D D' : F.ParametrixData X} {Φ : Y → ℂ}

open DegeneratePhase in
/-- **`hμ` from Lemma 12 (interior) and the slice comparison.** For the Lemma 6 fixed points
`r k = K_k (a + r k)`, per-chart planar data of `q a` with exponent `Dg > 7/3`, and a remainder
`ρ = ρY ∘ ψ` on `M` reading as `sliceExt (r k)` on the core slices, with `μ` comparable to the
slice measures through `ψ`: `|k|^{2/Dg} ∫ |ρ_k| dμ → 0`. -/
theorem tendsto_rpow_mul_integral_of_planar (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (hR : RT.SmoothWeights) (q a : F.SliceSpace X)
    {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {Dg : ℝ}
    (hD : 7 / 3 < Dg) (data : ∀ i, F.ChartPlanarData X Φ (sliceExt (q * a)) Dg i)
    {M : Type*} [MeasurableSpace M] {μ : Measure M} {ψ : M → Y} {C : ℝ≥0∞}
    (hcmp : F.SliceComparison X μ ψ C) (hC : C ≠ ∞)
    {ρ : ℂ → M → ℂ} {ρY : ℂ → Y → ℂ} (hρ : ∀ k x, ρ k x = ρY k (ψ x))
    (hmeas : ∀ᶠ k in cobounded ℂ, Measurable (ρ k))
    (hrel : ∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
      ρY k ((F.chart i).symm z) = sliceExt (r k) i z) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * ∫ x, ‖ρ k x‖ ∂μ) (cobounded ℂ) (𝓝 0) :=
  tendsto_rpow_mul_integral_of_sliceComparison hX hcmp hC hρ hmeas hrel
    (tendsto_lpNormOn_remainder_div_sq_of_planar hX hΦ RS RT hR q a hr hD data)

end ParametrixData

/-- The second CGO family is used at `-k`. -/
theorem tendsto_rpow_mul_integral_neg {M : Type*} [MeasurableSpace M] {μ : Measure M}
    {ρ : ℂ → M → ℂ} {D : ℝ}
    (h : Tendsto (fun k : ℂ => ‖k‖ ^ (2 / D) * ∫ x, ‖ρ k x‖ ∂μ) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / D) * ∫ x, ‖ρ (-k) x‖ ∂μ) (cobounded ℂ) (𝓝 0) := by
  have := tendsto_comp_neg_cobounded h
  simpa only [norm_neg] using this

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.integral_norm_le_lpNormOn
#print axioms PLaplaceGenus.HolChartFamily.tendsto_rpow_mul_integral_of_sliceComparison
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_rpow_mul_integral_of_planar
#print axioms PLaplaceGenus.HolChartFamily.tendsto_rpow_mul_integral_neg
