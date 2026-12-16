import CauchyOperatorIntegralLeft
import CauchyOperatorIntegralInverseDel
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# The left estimate `‖T ∂ b‖_{3/2} ≤ c (‖b‖_{3/2} + ‖b‖_1)` (Lemma 3, part 3)

For `b` smooth on the chart targets and vanishing near chart points over the complement of `X`:

* `HolChartFamily.integral_dz_eq_zero` : `∫ ∂u = 0` for compactly supported `C¹` functions;
* `HolChartFamily.indicator_mul_dz_eq` : Leibniz `1_{slice} g ∂ b_i = ∂ (g b_i) - (∂ g) b_i` for
  smooth `g` supported in the interior of the core;
* `ParametrixData.exists_J_dz_le` : `sup_{slices} |J ∂ b| ≤ c ‖b‖_1` (the kernel of `J` is smooth
  since `∂ χ_i` vanishes near the support of `ρ̃_i`);
* `FiniteRankCorrectionDel.enorm_coeff_dz_le` : for **smooth weights supported in the interior of
  the cores**, `|coeff (∂ b)| ≤ c ‖b‖_1` (integration by parts);
* `FiniteRankCorrectionDel.exists_lpNormOn_S1_dz_le` and `exists_lpNormOn_S_dz_le` : **the left
  estimate** for `T` (`= S₁` on continuous data), under the smooth-weight hypothesis on the
  finite-rank correction `R`.

The smooth-weight hypothesis is not provided by the existing construction of `R`
(`exists_finiteRankCorrectionDel`), whose weights are only continuous.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

/-- `∫ ∂ u = 0` for compactly supported `C¹` functions. -/
theorem integral_dz_eq_zero {u : ℂ → ℂ} (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) :
    ∫ ζ, dz u ζ = 0 := by
  have hint : ∀ v : ℂ, Integrable fun x => fderiv ℝ u x v := fun v =>
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v)
  have key : ∀ v : ℂ, ∫ ζ, fderiv ℝ u ζ v = 0 := by
    intro v
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ => (1 : ℂ)) (g := u) (v := v) (by simp) (by simpa using hint v)
      (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
      (fun x _ => differentiableAt_const _) (fun x _ => hu.differentiable one_ne_zero x)
    simpa using h
  have h1 : (fun ζ => dz u ζ) = fun ζ =>
      (2 : ℂ)⁻¹ • (fderiv ℝ u ζ 1 - I • fderiv ℝ u ζ (I • 1)) := by
    funext ζ
    simp only [dz, TauCeti.wirtingerDeriv_apply]
  rw [h1, integral_smul, integral_sub (hint 1)
    (show Integrable (fun a => I • fderiv ℝ u a (I • 1)) from (hint (I • 1)).smul I), integral_smul, key, key]
  simp

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι} {X : Set Y}

/-- **Leibniz on the core slices** for a smooth `g` supported in the interior of the core. -/
theorem indicator_mul_dz_eq {b : ι → ℂ → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target)
    (hbX : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) {i : ι}
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ interior (F.core i)) :
    (F.coreSlice X i).indicator (fun w => g w * dz (b i) w) =
      fun w => dz (fun w => g w * b i w) w - dz g w * b i w := by
  funext w
  by_cases hs : w ∈ F.coreSlice X i
  · have hwt : w ∈ (F.chart i).target := F.core_subset_target i hs.1
    have hbd : DifferentiableAt ℝ (b i) w :=
      ((hb i).contDiffAt ((F.chart i).open_target.mem_nhds hwt)).differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ g w := hg.differentiable (by simp) w
    rw [indicator_of_mem hs, dz_mul hgd hbd]
    ring
  · rw [indicator_of_notMem hs]
    by_cases hl : w ∈ tsupport g
    · have hwc : w ∈ F.core i := interior_subset (hgs hl)
      have hev : b i =ᶠ[𝓝 w] 0 := hbX i w (F.core_subset_target i hwc) fun h => hs ⟨hwc, h⟩
      have h1 : dz (fun w => g w * b i w) w = 0 := dz_eq_zero_of_eventuallyEq_const (c := 0) (by
        filter_upwards [hev] with v hv
        simp [hv])
      have h2 : b i w = 0 := hev.self_of_nhds
      simp [h1, h2]
    · have hev := notMem_tsupport_iff_eventuallyEq.1 hl
      have h1 : dz (fun w => g w * b i w) w = 0 := dz_eq_zero_of_eventuallyEq_const (c := 0) (by
        filter_upwards [hev] with v hv
        simp [hv])
      have h2 : dz g w = 0 := dz_eq_zero_of_eventuallyEq_const (c := 0) hev
      simp [h1, h2]

/-- The domination `|g b_i| ≤ L |1_{slice} b_i|` for `g` supported in the interior of the core. -/
theorem norm_mul_le_indicator_of_core {b : ι → ℂ → ℂ}
    (hbX : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0)
    {i : ι} {g : ℂ → ℂ} (hg : tsupport g ⊆ interior (F.core i)) {L : ℝ} (hL : ∀ w, ‖g w‖ ≤ L)
    (w : ℂ) : ‖g w * b i w‖ ≤ L * ‖(F.coreSlice X i).indicator (b i) w‖ := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL w)
  by_cases hs : w ∈ F.coreSlice X i
  · rw [indicator_of_mem hs, norm_mul]
    exact mul_le_mul_of_nonneg_right (hL w) (norm_nonneg _)
  · by_cases hl : w ∈ tsupport g
    · have hwc : w ∈ F.core i := interior_subset (hg hl)
      rw [(hbX i w (F.core_subset_target i hwc) fun h => hs ⟨hwc, h⟩).self_of_nhds]
      simp
      positivity
    · have hgw : g w = 0 := image_eq_zero_of_notMem_tsupport hl
      simp [hgw]
      positivity

theorem hasCompactSupport_of_tsupport_core {g : ℂ → ℂ} {i : ι}
    (hg : tsupport g ⊆ interior (F.core i)) : HasCompactSupport g :=
  IsCompact.of_isClosed_subset (F.isCompact_core i) (isClosed_tsupport _)
    (hg.trans interior_subset)

/-- `|∫ g ∂ b_i 1_{slice}| ≤ sup |∂ g| ‖b_i‖_{L¹(slice)}` by integration by parts. -/
theorem enorm_integral_mul_dz_le [T2Space Y] (hX : IsCompact X) {b : ι → ℂ → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target)
    (hbX : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) {i : ι}
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ interior (F.core i)) {L : ℝ}
    (hL : ∀ w, ‖dz g w‖ ≤ L) :
    ‖∫ ζ, g ζ * (F.coreSlice X i).indicator (fun w => dz (b i) w) ζ‖ₑ ≤
      ENNReal.ofReal L * eLpNorm (b i) 1 (volume.restrict (F.coreSlice X i)) := by
  have hgt : tsupport g ⊆ (F.chart i).target :=
    hgs.trans (interior_subset.trans (F.core_subset_target i))
  have hgc : HasCompactSupport g := hasCompactSupport_of_tsupport_core hgs
  have hu : ContDiff ℝ ∞ fun w => g w * b i w :=
    contDiff_mul_of_tsupport_subset (F.chart i).open_target hg hgt (hb i)
  have huc : HasCompactSupport fun w => g w * b i w := hgc.mul_right
  have hdg : tsupport (dz g) ⊆ interior (F.core i) := (tsupport_dz_subset g).trans hgs
  have hh : Continuous fun w => dz g w * b i w :=
    continuous_mul_of_tsupport_subset (F.chart i).open_target (contDiff_dz hg).continuous
      (hdg.trans (interior_subset.trans (F.core_subset_target i))) (hb i).continuousOn
  have hhc : HasCompactSupport fun w => dz g w * b i w :=
    (hasCompactSupport_dz hgc).mul_right
  have heq : (fun ζ => g ζ * (F.coreSlice X i).indicator (fun w => dz (b i) w) ζ) =
      (F.coreSlice X i).indicator (fun w => g w * dz (b i) w) := by
    funext ζ
    by_cases hζ : ζ ∈ F.coreSlice X i <;> simp [hζ]
  rw [heq, indicator_mul_dz_eq hb hbX hg hgs,
    integral_sub ((contDiff_dz hu).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_dz huc)) (hh.integrable_of_hasCompactSupport hhc),
    integral_dz_eq_zero huc (hu.of_le (by simp)), zero_sub, eNorm_neg]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
  exact ParametrixData.eLpNorm_le_of_le_indicator hX hh
    (norm_mul_le_indicator_of_core hbX hdg hL) 1

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] (D : F.ParametrixData X)

/-- On the support of `∂ χ_i`, `J ∂ b` sees only the smooth part `-(∂ χ_i) L̄((∂ ρ̃_i) b_i)`. -/
theorem dz_χ_mul_cauchyTransformConj_data_dz {b : ι → ℂ → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target)
    (hbX : ∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) (i : ι)
    (w : ℂ) : dz (D.χ i) w * cauchyTransformConj (D.data (fun i => dz (b i)) i) w =
      -(dz (D.χ i) w * cauchyTransformConj (D.locDer b i) w) := by
  rw [D.cauchyTransformConj_data_dz hb hbX i, Pi.sub_apply]
  by_cases hl : D.loc i w = 0
  · simp [locMul, hl]
  · rw [D.dz_χ_eq_zero_of_mem_U (D.partitionChartSupport_subset_U i
      (support_localPartition_subset i hl))]
    simp

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- The distance between the supports of `∂ χ_i` and `ρ̃_i` is positive. -/
theorem exists_sep (i : ι) : ∃ δ > 0, ∀ w ∈ tsupport (dz (D.χ i)), ∀ ζ ∈ tsupport (D.loc i),
    δ ≤ dist w ζ := by
  obtain ⟨δ, hδ, hsub⟩ := (hasCompactSupport_localPartition D.subordinate i).exists_thickening_subset_open
    (D.isOpen_U i) ((tsupport_localPartition_subset D.subordinate i).trans
      (D.partitionChartSupport_subset_U i))
  refine ⟨δ, hδ, fun w hw ζ hζ => not_lt.1 fun hlt => D.tsupport_dz_χ_subset_compl i hw
    (hsub (mem_thickening_iff.2 ⟨ζ, hζ, hlt⟩))⟩

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- `|L̄ ((∂ ρ̃_i) b_i)| ≤ (π δ)⁻¹ ∫ |(∂ ρ̃_i) b_i|` on the support of `∂ χ_i`. -/
theorem enorm_cauchyTransformConj_locDer_le (b : ι → ℂ → ℂ) {i : ι} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ w ∈ tsupport (dz (D.χ i)), ∀ ζ ∈ tsupport (D.loc i), δ ≤ dist w ζ) {w : ℂ}
    (hw : w ∈ tsupport (dz (D.χ i))) :
    ‖cauchyTransformConj (D.locDer b i) w‖ₑ ≤
      ENNReal.ofReal (Real.pi⁻¹ * δ⁻¹) * ∫⁻ ζ, ‖D.locDer b i ζ‖ₑ := by
  rw [cauchyTransformConj_eq, eNorm_smul, ENNReal.ofReal_mul (by positivity), mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hπ : ‖((Real.pi : ℂ)⁻¹)‖ₑ = ENNReal.ofReal Real.pi⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hπ]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ζ => ?_)
  rw [eNorm_smul]
  by_cases hζ : D.locDer b i ζ = 0
  · simp [hζ]
  have hζs : ζ ∈ tsupport (D.loc i) := by
    by_contra h
    exact hζ (by simp [locDer, dz_eq_zero_of_eventuallyEq_const (c := 0)
      (notMem_tsupport_iff_eventuallyEq.1 h)])
  gcongr
  rw [← ofReal_norm, map_inv₀, norm_inv, Complex.norm_conj, ← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ hδ (hsep w hw ζ hζs))

variable [Fintype ι] [IsManifold 𝓘(ℂ, ℂ) 1 Y]

/-- **`J ∂ b` is bounded by `‖b‖_1` on the core slices** (smooth kernel). -/
theorem exists_J_dz_le (hX : IsCompact X) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ b : ι → ℂ → ℂ, (∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target) →
      (∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) →
        ∀ j, ∀ z ∈ F.coreSlice X j, ‖D.J (fun i => dz (b i)) j z‖ₑ ≤ c * F.lpNormOn X 1 b := by
  -- bounds for `∂ χ_i`, `∂ ρ̃_i`, the separation and the transition derivatives
  have hMχ : ∀ i, ∃ M : ℝ, ∀ w, ‖dz (D.χ i) w‖ ≤ M := fun i =>
    exists_bound_of_continuous_hasCompactSupport (contDiff_dz (D.contDiff_χ i)).continuous
      (hasCompactSupport_dz (D.hasCompactSupport_χ i))
  choose Mχ hMχ using hMχ
  have hL' : ∀ i, ∃ L' : ℝ, ∀ w, ‖dz (D.loc i) w‖ ≤ L' := fun i =>
    exists_bound_of_continuous_hasCompactSupport (contDiff_dz (D.contDiff_loc i)).continuous
      (hasCompactSupport_dz (u := D.loc i) (hasCompactSupport_localPartition D.subordinate i))
  choose L' hL' using hL'
  have hsep := D.exists_sep
  choose δ hδ hsep using hsep
  have hKt : ∀ i, tsupport (dz (D.χ i)) ⊆ (F.chart i).target := fun i =>
    (D.tsupport_dz_χ_subset i).trans (D.tsupport_χ_subset_target i)
  have hKc : ∀ i, IsCompact (tsupport (dz (D.χ i))) := fun i =>
    hasCompactSupport_dz (D.hasCompactSupport_χ i)
  have hDer : ∀ i j, ∃ Dm : ℝ, ∀ z ∈ F.transitionRegion i j (tsupport (dz (D.χ i))),
      ‖deriv (F.transition j i) z‖ ≤ Dm := fun i j =>
    (F.isCompact_transitionRegion (hKc i) (hKt i)).exists_bound_of_continuousOn
      ((F.continuousOn_deriv_transition i j).mono (F.transitionRegion_subset_overlap (hKt i)))
  choose Dm hDm using hDer
  set c : ℝ≥0∞ := ∑ i, ∑ j, ENNReal.ofReal (Dm i j ^ 2) * (ENNReal.ofReal (Mχ i) *
    (ENNReal.ofReal (Real.pi⁻¹ * (δ i)⁻¹) * ENNReal.ofReal (L' i))) with hc
  refine ⟨c, by simp [hc, ENNReal.mul_eq_top], fun b hb hbX j z hz => ?_⟩
  rw [D.J_apply]
  refine (eNorm_sum_le _ _).trans ?_
  rw [hc, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ ((Finset.single_le_sum (f := fun j => ENNReal.ofReal (Dm i j ^ 2) *
    (ENNReal.ofReal (Mχ i) * (ENNReal.ofReal (Real.pi⁻¹ * (δ i)⁻¹) * ENNReal.ofReal (L' i))) *
      F.lpNormOn X 1 b) (fun _ _ => bot_le) (Finset.mem_univ j)).trans
        (le_of_eq (Finset.sum_mul _ _ _).symm))
  by_cases hzo : z ∈ F.overlap j i
  · rw [F.push_of_mem 1 1 _ hzo, D.dz_χ_mul_cauchyTransformConj_data_dz hb hbX i]
    set τ := F.transition j i z
    by_cases hτ : τ ∈ tsupport (dz (D.χ i))
    · have hzr : z ∈ F.transitionRegion i j (tsupport (dz (D.χ i))) :=
        F.mem_transitionRegion hz.1 hzo hτ
      have hd : ‖deriv (F.transition j i) z‖ ≤ Dm i j := hDm i j z hzr
      have hb1 : ∫⁻ ζ, ‖D.locDer b i ζ‖ₑ ≤ ENNReal.ofReal (L' i) * F.lpNormOn X 1 b := by
        have hh := D.continuous_locDer hb i
        rw [← eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable]
        refine (eLpNorm_le_of_le_indicator hX hh
          (D.norm_mul_le_indicator hbX (tsupport_dz_subset _) (hL' i)) 1).trans ?_
        gcongr
        exact eLpNorm_le_lpNormOn X 1 b i
      calc ‖-(dz (D.χ i) τ * cauchyTransformConj (D.locDer b i) τ) *
            deriv (F.transition j i) z ^ 1 * conj (deriv (F.transition j i) z) ^ 1‖ₑ
          = ‖deriv (F.transition j i) z‖ₑ ^ 2 * (‖dz (D.χ i) τ‖ₑ *
              ‖cauchyTransformConj (D.locDer b i) τ‖ₑ) := by
            simp only [eNorm_mul, eNorm_neg, pow_one, ← RCLike.eNorm_conj (deriv _ z)]
            ring
        _ ≤ ENNReal.ofReal (Dm i j ^ 2) * (ENNReal.ofReal (Mχ i) *
              (ENNReal.ofReal (Real.pi⁻¹ * (δ i)⁻¹) * (ENNReal.ofReal (L' i) *
                F.lpNormOn X 1 b))) := by
            gcongr
            · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hd 2)
            · rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hMχ i τ)
            · exact (D.enorm_cauchyTransformConj_locDer_le b (hδ i) (hsep i) hτ).trans
                (by gcongr)
        _ = _ := by ring
    · have h0 : dz (D.χ i) τ = 0 := image_eq_zero_of_notMem_tsupport hτ
      simp [h0]
  · simp [F.push_of_notMem 1 1 _ hzo]

namespace FiniteRankCorrectionDel

variable {D : F.ParametrixData X} (R : D.FiniteRankCorrectionDel)

/-- **Smooth weights**: the source weights of the finite-rank correction are smooth and supported
in the interiors of the cores. (Not provided by `exists_finiteRankCorrectionDel`.) -/
def SmoothWeights : Prop :=
  ∀ i t, ContDiff ℝ ∞ (R.φ i t) ∧ tsupport (R.φ i t) ⊆ interior (F.core i)

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- With smooth weights, the coefficients of `B ∂ b` are bounded by `‖b‖_1`. -/
theorem exists_coeff_dz_le (hX : IsCompact X) (hR : R.SmoothWeights) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ b : ι → ℂ → ℂ, (∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target) →
      (∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) →
        ∀ i t, ‖R.coeff (fun i => dz (b i)) i t‖ₑ ≤ c * F.lpNormOn X 1 b := by
  have hg : ∀ i t, ContDiff ℝ ∞ (fun ζ => (R.φ i t ζ : ℂ)) := fun i t =>
    ofRealCLM.contDiff.comp (hR i t).1
  have hgs : ∀ i t, tsupport (fun ζ => (R.φ i t ζ : ℂ)) ⊆ interior (F.core i) := fun i t =>
    (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero (R.φ i t)).trans (hR i t).2
  have hL : ∀ i (t : R.T i), ∃ L : ℝ, ∀ w, ‖dz (fun ζ => (R.φ i t ζ : ℂ)) w‖ ≤ L := fun i t =>
    exists_bound_of_continuous_hasCompactSupport (contDiff_dz (hg i t)).continuous
      (hasCompactSupport_dz (hasCompactSupport_of_tsupport_core (hgs i t)))
  choose L hL using hL
  refine ⟨∑ i, ∑ t, ENNReal.ofReal (L i t), by simp, fun b hb hbX i t => ?_⟩
  refine (enorm_integral_mul_dz_le hX hb hbX (hg i t) (hgs i t) (hL i t)).trans ?_
  gcongr
  · exact (Finset.single_le_sum (f := fun t => ENNReal.ofReal (L i t)) (fun _ _ => bot_le)
      (Finset.mem_univ t)).trans (Finset.single_le_sum (f := fun i => ∑ t, ENNReal.ofReal (L i t))
        (fun _ _ => bot_le) (Finset.mem_univ i))
  · exact eLpNorm_le_lpNormOn X 1 b i

theorem norm_le_toReal_of_enorm_le {x : ℂ} {E : ℝ≥0∞} (hE : E ≠ ⊤) (h : ‖x‖ₑ ≤ E) :
    ‖x‖ ≤ E.toReal := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hE).1 h

/-- **The left estimate** `‖T ∂ b‖_{3/2} ≤ C (‖b‖_{3/2} + ‖b‖_1)` (for the extension `S₁` of `T`),
for a finite-rank correction with smooth weights. -/
theorem exists_lpNormOn_S1_dz_le (hX : IsCompact X) (hR : R.SmoothWeights) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b : ι → ℂ → ℂ, (∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target) →
      (∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) →
        F.lpNormOn X (3 / 2) (R.S1 hX fun i => dz (b i)) ≤
          C * (F.lpNormOn X (3 / 2) b + F.lpNormOn X 1 b) := by
  obtain ⟨CQ, hCQ, hQ⟩ := D.exists_lpNormOn_Q_dz_le hX
  obtain ⟨cc, hcc, hcoeff⟩ := R.exists_coeff_dz_le hX hR
  obtain ⟨cJ, hcJ, hJ⟩ := D.exists_J_dz_le hX
  obtain ⟨L, hL, hPsi⟩ := R.exists_lpNormOn_PsiT_le hX
  have hMv : ∀ i (t : R.T i) j, ∃ M : ℝ, ∀ z ∈ F.coreSlice X j,
      ‖((F.del (R.v i t) : F.smoothFormSpace 1 1) : ι → ℂ → ℂ) j z‖ ≤ M := fun i t j =>
    (F.isCompact_coreSlice hX j).exists_bound_of_continuousOn
      (((F.del (R.v i t)).2.2 j).continuousOn.mono (F.coreSlice_subset_target X j))
  choose Mv hMv using hMv
  set vv : (i : ι) → R.T i → ι → ℂ → ℂ := fun i t =>
    ((R.v i t : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) with hvv
  set Vv : ℝ≥0∞ := ∑ i, ∑ t, F.lpNormOn X (3 / 2) (vv i t) with hVv
  have hVvt : Vv ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.sum_ne_top.2 fun t _ =>
    R.lpNormOn_v_ne_top hX _ i t
  set MV : ℝ≥0∞ := ∑ i, ∑ t, ∑ j, ENNReal.ofReal (Mv i t j) with hMV
  set ρ : ℝ := ‖R.resolvent hX‖
  set E0 : ℝ≥0∞ := cJ + cc * MV with hE0
  have hE0t : E0 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hcJ, ENNReal.mul_ne_top hcc (by simp [hMV])⟩
  refine ⟨CQ + cc * Vv + L * ENNReal.ofReal ρ * E0, by
    simp [hCQ, hcc, hVvt, hL, hE0t, ENNReal.mul_eq_top], fun b hb hbX => ?_⟩
  set f : ι → ℂ → ℂ := fun i => dz (b i) with hf
  have hfcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i) := fun i =>
    (contDiffOn_dz (hb i) (F.chart i).open_target).continuousOn.mono
      (F.coreSlice_subset_target X i)
  have hfin : F.lpNormOn X 1 f ≠ ⊤ := lpNormOn_ne_top_of_continuousOn hX 1 hfcont
  have hbfin : F.lpNormOn X 1 b ≠ ⊤ := lpNormOn_ne_top_of_continuousOn hX 1 fun i =>
    (hb i).continuousOn.mono (F.coreSlice_subset_target X i)
  set A : ℝ≥0∞ := F.lpNormOn X (3 / 2) b + F.lpNormOn X 1 b
  have h1A : F.lpNormOn X 1 b ≤ A := le_add_self
  -- the finite-rank part
  have hB : F.lpNormOn X (3 / 2) ((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) ≤
      cc * Vv * F.lpNormOn X 1 b := by
    rw [R.coe_B_eq]
    refine (lpNormOn_sum_le _ one_le_three_halves _).trans ?_
    rw [hVv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (lpNormOn_sum_le _ one_le_three_halves _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [lpNormOn_smul]
    calc ‖R.coeff f i t‖ₑ * F.lpNormOn X (3 / 2) (vv i t)
        ≤ cc * F.lpNormOn X 1 b * F.lpNormOn X (3 / 2) (vv i t) := by
          gcongr
          exact hcoeff b hb hbX i t
      _ = cc * F.lpNormOn X (3 / 2) (vv i t) * F.lpNormOn X 1 b := by ring
  -- the kernel part
  have hK : ∀ j, ∀ z ∈ F.coreSlice X j,
      ‖F.kernelOp X R.corrKernel f j z‖ₑ ≤ E0 * F.lpNormOn X 1 b := by
    intro j z hz
    rw [← R.H_eq_kernelOp hX hfcont]
    change ‖D.J f j z - ((F.del (R.B f) : F.smoothFormSpace 1 1) : ι → ℂ → ℂ) j z‖ₑ ≤ _
    rw [R.del_B_apply]
    refine (eNorm_sub_le).trans ?_
    rw [hE0, add_mul]
    gcongr
    · exact hJ b hb hbX j z hz
    · refine (eNorm_sum_le _ _).trans ?_
      rw [hMV, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (eNorm_sum_le _ _).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [eNorm_mul]
      calc ‖R.coeff f i t‖ₑ * ‖((F.del (R.v i t) : F.smoothFormSpace 1 1) : ι → ℂ → ℂ) j z‖ₑ
          ≤ cc * F.lpNormOn X 1 b * ENNReal.ofReal (Mv i t j) := by
            gcongr
            · exact hcoeff b hb hbX i t
            · rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hMv i t j z hz)
        _ ≤ cc * F.lpNormOn X 1 b * ∑ j, ENNReal.ofReal (Mv i t j) := by
            gcongr
            exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (Mv i t j))
              (fun _ _ => bot_le) (Finset.mem_univ j)
        _ = cc * (∑ j, ENNReal.ofReal (Mv i t j)) * F.lpNormOn X 1 b := by ring
  have hEt : E0 * F.lpNormOn X 1 b ≠ ⊤ := ENNReal.mul_ne_top hE0t hbfin
  have hw : ‖R.wH hX f‖ ≤ (E0 * F.lpNormOn X 1 b).toReal := by
    refine (pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg).2 fun j =>
      (BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg).2 fun z => ?_
    rw [R.wH_apply hX hfin]
    exact norm_le_toReal_of_enorm_le hEt (hK j z z.2)
  have hres : ENNReal.ofReal ‖R.resolvent hX (R.wH hX f)‖ ≤
      ENNReal.ofReal ρ * (E0 * F.lpNormOn X 1 b) := by
    rw [← ENNReal.ofReal_toReal hEt, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (((R.resolvent hX).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _)))
  rw [R.S1_eq]
  refine (lpNormOn_sub_le one_le_three_halves _ _).trans ?_
  refine (add_le_add (lpNormOn_sub_le one_le_three_halves _ _) (hPsi _)).trans ?_
  calc F.lpNormOn X (3 / 2) (D.Q f) +
        F.lpNormOn X (3 / 2) ((R.B f : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) +
        L * ENNReal.ofReal ‖R.resolvent hX (R.wH hX f)‖
      ≤ CQ * A + cc * Vv * A + L * (ENNReal.ofReal ρ * (E0 * A)) := by
        gcongr
        · exact hQ b hb hbX
        · exact hB.trans (by gcongr)
        · exact hres.trans (by gcongr)
    _ = (CQ + cc * Vv + L * ENNReal.ofReal ρ * E0) * A := by ring

/-- **The left estimate for `T`** itself: `‖T ∂ b‖_{3/2} ≤ C (‖b‖_{3/2} + ‖b‖_1)`, for a
finite-rank correction with smooth weights. -/
theorem exists_lpNormOn_S_dz_le (hX : IsCompact X) (hR : R.SmoothWeights) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ b : ι → ℂ → ℂ, (∀ i, ContDiffOn ℝ ∞ (b i) (F.chart i).target) →
      (∀ i, ∀ z ∈ (F.chart i).target, (F.chart i).symm z ∉ X → b i =ᶠ[𝓝 z] 0) →
        F.lpNormOn X (3 / 2) (R.S hX fun i => dz (b i)) ≤
          C * (F.lpNormOn X (3 / 2) b + F.lpNormOn X 1 b) := by
  obtain ⟨C, hC, h⟩ := R.exists_lpNormOn_S1_dz_le hX hR
  refine ⟨C, hC, fun b hb hbX => ?_⟩
  rw [R.S_eq_S1 hX fun i => (contDiffOn_dz (hb i) (F.chart i).open_target).continuousOn.mono
    (F.coreSlice_subset_target X i)]
  exact h b hb hbX

end FiniteRankCorrectionDel

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_dz_eq_zero
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_J_dz_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_coeff_dz_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_lpNormOn_S1_dz_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_lpNormOn_S_dz_le
