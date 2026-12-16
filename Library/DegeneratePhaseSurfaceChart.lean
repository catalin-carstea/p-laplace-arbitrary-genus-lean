import DegeneratePhaseSurfaceSplit
import DegeneratePhaseSurfacePlanar

/-!
# Lemma 12, surface part: `ChartIBPSplit` from per-chart planar data

`ChartPlanarData` records, for one chart `i`, the standard local facts used by the proof of
Lemma 12 in that chart:
* a smooth chart datum `w` agreeing with `f i` on the core slice and vanishing off a compact
  `K ⊆ {z ∈ target | chart⁻¹ z ∈ X}`, with `|w| ≤ Mw`, `|∂w| ≤ Mw'`;
* a finite set `P` (the critical points of `Φ_i` on `K`) off which, on `K`,
  `Φ_i' ≠ 0`, `|1/Φ_i'| ≤ c ρ^{1-D}`, `|(1/Φ_i')'| ≤ c ρ^{-D}` with `ρ = min (1, dist (·, P))`
  (the local normal form at a critical point of order `≤ D - 1`).

* `chartIBPSplit_of_planar` : these data in every chart give `ChartIBPSplit` (for `D > 7/3`).
* `tendsto_lpNormOn_remainder_div_sq_of_planar` : **interior conclusion of Lemma 12**,
  `‖r_k‖_{L¹} = o(δ²)` for the Lemma 6 fixed points, from per-chart planar data of `q a`.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

open DegeneratePhase

variable (F X) in
/-- **Per-chart planar data** for the datum `f i` and the phase `Φ` in chart `i`. -/
structure ChartPlanarData (Φ : Y → ℂ) (f : ι → ℂ → ℂ) (D : ℝ) (i : ι) where
  /-- The smooth chart datum. -/
  w : ℂ → ℂ
  /-- Its compact support set. -/
  K : Set ℂ
  /-- The critical points. -/
  P : Finset ℂ
  /-- Constants. -/
  c : ℝ
  Mw : ℝ
  Mw' : ℝ
  isCompact : IsCompact K
  subset : K ⊆ {z ∈ (F.chart i).target | (F.chart i).symm z ∈ X}
  smooth : ContDiff ℝ ∞ w
  vanish : ∀ z, z ∉ K → w z = 0
  bound : ∀ z, ‖w z‖ ≤ Mw
  bound' : ∀ z, ‖dz w z‖ ≤ Mw'
  c_nonneg : 0 ≤ c
  crit : ∀ z ∈ K, z ∉ P → deriv (F.phaseChart Φ i) z ≠ 0 ∧
    ‖(deriv (F.phaseChart Φ i) z)⁻¹‖ ≤ c * distP P z ^ (1 - D) ∧
    ‖deriv (fun u => (deriv (F.phaseChart Φ i) u)⁻¹) z‖ ≤ c * distP P z ^ (-D)
  agree : ∀ z ∈ F.coreSlice X i, f i z = w z

omit [Fintype ι] in
theorem phaseFactor_eq_phase (Φ : Y → ℂ) (k : ℂ) (i : ι) (z : ℂ) :
    F.phaseFactor Φ k i z = phase (F.phaseChart Φ i) k z := rfl

/-- **`ChartIBPSplit` from per-chart planar data.** -/
theorem chartIBPSplit_of_planar [T2Space Y] (hX : IsCompact X) {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) {f : ι → ℂ → ℂ} {D : ℝ} (hD : 7 / 3 < D)
    (data : ∀ i, F.ChartPlanarData X Φ f D i) :
    ∃ c₀ K₁ K₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ F.ChartIBPSplit X Φ f D c₀ K₁ K₂ := by
  have hs := fun i => planar_split (F := F.phaseChart Φ i) (U := (F.chart i).target)
    (F.chart i).open_target (data i).isCompact (fun z hz => ((data i).subset hz).1) (hΦ.holo i)
    (data i).smooth (data i).vanish (data i).bound (data i).bound' hD (data i).c_nonneg
    (data i).crit
  choose c₀ K₁ K₂ hc₀ hK₁ hK₂ hsplit using hs
  refine ⟨∑ i, c₀ i, ∑ i, K₁ i, ∑ i, K₂ i, Finset.sum_nonneg fun i _ => hc₀ i,
    Finset.sum_nonneg fun i _ => hK₁ i, Finset.sum_nonneg fun i _ => hK₂ i, fun i A hA => ?_⟩
  obtain ⟨tA, htA⟩ := hsplit i A hA
  refine ⟨tA, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := htA k hk
  set R := A * ‖k‖ ^ (-1 / D)
  set d := data i
  have hR : 0 ≤ R := mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  have hkinv : 0 ≤ ‖k‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have hle : ∀ (G : ι → ℝ), (∀ j, 0 ≤ G j) → G i ≤ ∑ j, G j := fun G hG =>
    Finset.single_le_sum (fun j _ => hG j) (Finset.mem_univ i)
  have hMw0 : 0 ≤ d.Mw := (norm_nonneg _).trans (d.bound 0)
  have hslice : MeasurableSet (F.coreSlice X i) := (F.isCompact_coreSlice hX i).measurableSet
  refine ⟨cutData d.P R d.w, ibpForm (F.phaseChart Φ i) (cutData d.P R d.w) k, ?_,
    ⟨(1 + d.P.card) * d.Mw, fun z => ?_⟩, h1, fun z hz hzX => h2 z fun hK => hzX
      (d.subset hK).2, fun z _ => h3 z, ?_, ?_, ?_⟩
  · exact ((Complex.continuous_ofReal.comp (contDiff_cutoffP d.P R).continuous).mul
      d.smooth.continuous).measurable
  · simp only [cutData, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_cutoffP_le d.P R z) (d.bound z) (norm_nonneg _) (by positivity)
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h4.trans ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hle K₁ hK₁) hkinv) (Real.rpow_nonneg hR _))
  · refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h5.trans ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hle K₂ hK₂) hkinv) (Real.rpow_nonneg hR _))
  · have hcongr : eLpNorm (fun z => f i z - cutData d.P R d.w z) 1
        (volume.restrict (F.coreSlice X i)) =
        eLpNorm (fun z => d.w z - cutData d.P R d.w z) 1 (volume.restrict (F.coreSlice X i)) :=
      eLpNorm_congr_ae ((ae_restrict_iff' hslice).2 (Eventually.of_forall fun z hz => by
        simp only [d.agree z hz]))
    rw [hcongr]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h6.trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hle c₀ hc₀) (sq_nonneg _))

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {D D' : F.ParametrixData X} {Φ : Y → ℂ}

/-- **Interior conclusion of Lemma 12 from per-chart planar data.** For the fixed points
`r_k = K_k (a + r_k)` of Lemma 6 with `T` having smooth weights, if the datum `q a` admits
per-chart planar data (`ChartPlanarData`) with exponent `D > 7/3`, then
`‖r_k‖_{L¹} / δ² → 0`, `δ = |k|^{-1/D}`. -/
theorem tendsto_lpNormOn_remainder_div_sq_of_planar (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (hR : RT.SmoothWeights) (q a : F.SliceSpace X)
    {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {Dg : ℝ}
    (hD : 7 / 3 < Dg) (data : ∀ i, F.ChartPlanarData X Φ (sliceExt (q * a)) Dg i) :
    Tendsto (fun k : ℂ => (F.lpNormOn X 1 (sliceExt (r k))).toReal / (‖k‖ ^ (-1 / Dg)) ^ 2)
      (cobounded ℂ) (𝓝 0) := by
  obtain ⟨c₀, K₁, K₂, -, hK₁, hK₂, hsplit⟩ := chartIBPSplit_of_planar hX hΦ hD data
  exact tendsto_lpNormOn_remainder_div_sq_of_chartIBPSplit hX hΦ RS RT hR q a hr
    (by linarith) hK₁ hK₂ hsplit

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.DegeneratePhase.planar_split
#print axioms PLaplaceGenus.HolChartFamily.chartIBPSplit_of_planar
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_lpNormOn_remainder_div_sq_of_planar
