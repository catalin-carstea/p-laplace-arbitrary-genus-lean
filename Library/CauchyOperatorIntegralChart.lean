import CauchyParametrixPush
import CauchyParametrixData
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-!
# Chart changes of integral norms

Coordinate estimates on finitely many charts change integral norms by fixed factors. For a
holomorphic chart family `F`, charts `i, j` and a compact `K ⊆ target i`:

* `lintegral_comp_le_of_deriv` : planar change of variables inequality
  `∫_A G (τ z) dz ≤ m⁻¹ ∫_{τ A} G` when `τ` is holomorphic and injective on `A` with
  `‖τ'‖² ≥ m > 0` there (the real Jacobian of a holomorphic map is `‖τ'‖²`).
* `HolChartFamily.exists_lintegral_transition_le` : for `τ = transition j i`,
  `∫_{coreSlice X j} 1_{overlap j i ∩ τ⁻¹ K} G (τ z) dz ≤ C ∫_K G`, for all `G`.
* `HolChartFamily.aestronglyMeasurable_push` : pushed coefficients of measurable functions are
  a.e. strongly measurable.
* `HolChartFamily.exists_eLpNorm_push_le` : for a bounded `χ` with compact support in
  `target i` there is a finite `C` with
  `‖push p q i (χ u) j‖_{L^r(coreSlice X j)} ≤ C ‖u‖_{L^r(tsupport χ)}` for measurable `u`.
-/

open Set Filter Function MeasureTheory Complex
open scoped Manifold Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

/-- The real determinant of multiplication by `d` is `‖d‖²`. -/
theorem det_restrictScalars_smulRight (d : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ).det = ‖d‖ ^ 2 := by
  have hlin : (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ :
      ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ d := by
    ext v
    simp [mul_comm]
  rw [ContinuousLinearMap.det, hlin, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

/-- **Change of variables inequality** for a holomorphic map injective on `A` with
`‖τ'‖² ≥ m > 0` on `A`. -/
theorem lintegral_comp_le_of_deriv {τ : ℂ → ℂ} {A : Set ℂ} (hA : MeasurableSet A)
    (hτ : ∀ z ∈ A, DifferentiableAt ℂ τ z) (hinj : InjOn τ A) {m : ℝ} (hm : 0 < m)
    (hder : ∀ z ∈ A, m ≤ ‖deriv τ z‖ ^ 2) (G : ℂ → ℝ≥0∞) :
    ∫⁻ z in A, G (τ z) ≤ (ENNReal.ofReal m)⁻¹ * ∫⁻ w in τ '' A, G w := by
  have hmain := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
    (f' := fun z => (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv τ z)).restrictScalars ℝ)
    (fun z hz => ((hτ z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    hinj G
  rw [hmain, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne')]
  refine setLIntegral_mono' hA fun z hz => ?_
  rw [det_restrictScalars_smulRight, abs_of_nonneg (by positivity), ← mul_assoc]
  have h1 : 1 ≤ (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (‖deriv τ z‖ ^ 2) := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hm).ne')
      (Or.inl ENNReal.ofReal_ne_top), one_mul]
    exact ENNReal.ofReal_le_ofReal (hder z hz)
  calc G (τ z) = 1 * G (τ z) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left h1 _

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-- The compact region of chart `j` over the core of `j` whose image under `transition j i` lies
in `K`. -/
def transitionRegion (i j : ι) (K : Set ℂ) : Set ℂ :=
  F.chart j '' ((F.chart j).symm '' F.core j ∩ (F.chart i).symm '' K)

variable {F}

theorem isCompact_transitionRegion [T2Space Y] {i j : ι} {K : Set ℂ} (hK : IsCompact K)
    (hKi : K ⊆ (F.chart i).target) : IsCompact (F.transitionRegion i j K) := by
  have h1 := F.isCompact_symm_image_core j
  have h2 : IsCompact ((F.chart i).symm '' K) :=
    hK.image_of_continuousOn ((F.chart i).continuousOn_symm.mono hKi)
  refine (h1.inter h2).image_of_continuousOn ((F.chart j).continuousOn.mono ?_)
  rintro _ ⟨⟨z, hz, rfl⟩, -⟩
  exact (F.chart j).map_target (F.core_subset_target j hz)

theorem transitionRegion_subset_overlap {i j : ι} {K : Set ℂ} (hKi : K ⊆ (F.chart i).target) :
    F.transitionRegion i j K ⊆ F.overlap j i := by
  rintro _ ⟨y, ⟨⟨z, hz, rfl⟩, ⟨w, hw, hwy⟩⟩, rfl⟩
  have hys : (F.chart j).symm z ∈ (F.chart j).source :=
    (F.chart j).map_target (F.core_subset_target j hz)
  refine ⟨(F.chart j).map_source hys, ?_⟩
  rw [Set.mem_preimage, (F.chart j).left_inv hys, ← hwy]
  exact (F.chart i).map_target (hKi hw)

theorem mem_transitionRegion {i j : ι} {K : Set ℂ} {z : ℂ} (hz : z ∈ F.core j)
    (hzo : z ∈ F.overlap j i) (hzK : F.transition j i z ∈ K) :
    z ∈ F.transitionRegion i j K := by
  refine ⟨(F.chart j).symm z, ⟨⟨z, hz, rfl⟩, ⟨F.transition j i z, hzK, ?_⟩⟩,
    (F.chart j).right_inv hzo.1⟩
  exact F.symm_transition hzo

theorem injOn_transition {i j : ι} : InjOn (F.transition j i) (F.overlap j i) := by
  intro z hz z' hz' h
  have h1 := F.symm_transition hz
  have h2 := F.symm_transition hz'
  rw [h] at h1
  rw [← (F.chart j).right_inv hz.1, ← (F.chart j).right_inv hz'.1, ← h1, h2]

theorem measurableSet_overlap_preimage {i j : ι} {K : Set ℂ} (hK : IsClosed K) :
    MeasurableSet (F.overlap j i ∩ F.transition j i ⁻¹' K) := by
  have hc : ContinuousOn (F.transition j i) (F.overlap j i) :=
    (F.chart i).continuousOn.comp ((F.chart j).continuousOn_symm.mono (F.overlap_subset_target j i))
      fun _ (hz : _ ∈ F.overlap j i) => hz.2
  have hopen := hc.isOpen_inter_preimage (F.isOpen_overlap j i) hK.isOpen_compl
  have heq : F.overlap j i ∩ F.transition j i ⁻¹' K =
      F.overlap j i \ (F.overlap j i ∩ F.transition j i ⁻¹' Kᶜ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun h => h.2 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by_contra fun h => h2 ⟨h1, h⟩⟩
  rw [heq]
  exact (F.isOpen_overlap j i).measurableSet.diff hopen.measurableSet

theorem continuousOn_transition (i j : ι) :
    ContinuousOn (F.transition j i) (F.overlap j i) :=
  (F.chart i).continuousOn.comp ((F.chart j).continuousOn_symm.mono (F.overlap_subset_target j i))
    fun _ (hz : _ ∈ F.overlap j i) => hz.2

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y]

theorem continuousOn_deriv_transition (i j : ι) :
    ContinuousOn (deriv (F.transition j i)) (F.overlap j i) := fun _ hz =>
  (F.differentiableAt_deriv_transition hz).continuousAt.continuousWithinAt

theorem coi_deriv_transition_ne_zero {i j : ι} {z : ℂ} (hz : z ∈ F.overlap j i) :
    deriv (F.transition j i) z ≠ 0 := by
  have h := F.deriv_transition_transition (i := j) (j := j) (k := i) hz
    (F.self_mem_overlap hz.1)
  have hid : deriv (F.transition j j) z = 1 := by
    have hev : F.transition j j =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((F.chart j).open_target.mem_nhds hz.1) fun w hw =>
        F.transition_self hw
    rw [hev.deriv_eq, deriv_id]
  rw [hid] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero h

/-- **Chart transfer of integrals**: for `τ = transition j i` and compact `K ⊆ target i`,
`∫_{coreSlice X j} 1_{overlap j i ∩ τ⁻¹ K} G (τ z) dz ≤ C ∫_K G` for every `G`. -/
theorem exists_lintegral_transition_le [T2Space Y] {X : Set Y} (hX : IsCompact X) (i j : ι)
    {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ (F.chart i).target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ G : ℂ → ℝ≥0∞,
      ∫⁻ z in F.coreSlice X j,
          (F.overlap j i ∩ F.transition j i ⁻¹' K).indicator (fun z => G (F.transition j i z)) z ≤
        C * ∫⁻ w in K, G w := by
  set R := F.transitionRegion i j K with hRdef
  have hR : IsCompact R := isCompact_transitionRegion hK hKi
  have hRo : R ⊆ F.overlap j i := transitionRegion_subset_overlap hKi
  -- a positive lower bound for `‖τ'‖²` on `R`
  obtain ⟨m, hm, hmR⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ R, m ≤ ‖deriv (F.transition j i) z‖ ^ 2 := by
    rcases R.eq_empty_or_nonempty with hRe | hRne
    · exact ⟨1, one_pos, fun z hz => by rw [hRe] at hz; exact absurd hz (notMem_empty z)⟩
    · have hc : ContinuousOn (fun z => ‖deriv (F.transition j i) z‖ ^ 2) R :=
        ((continuousOn_deriv_transition i j).mono hRo).norm.pow 2
      obtain ⟨z₀, hz₀, hmin⟩ := hR.exists_isMinOn hRne hc
      refine ⟨‖deriv (F.transition j i) z₀‖ ^ 2, ?_, fun z hz => hmin hz⟩
      have := coi_deriv_transition_ne_zero (hRo hz₀)
      positivity
  refine ⟨(ENNReal.ofReal m)⁻¹, ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hm).ne', fun G => ?_⟩
  set A := F.coreSlice X j ∩ (F.overlap j i ∩ F.transition j i ⁻¹' K) with hA
  have hAm : MeasurableSet A :=
    (F.isCompact_coreSlice hX j).measurableSet.inter (measurableSet_overlap_preimage hK.isClosed)
  have hAR : A ⊆ R := fun z hz => mem_transitionRegion hz.1.1 hz.2.1 hz.2.2
  rw [setLIntegral_indicator (measurableSet_overlap_preimage hK.isClosed), Set.inter_comm]
  refine (lintegral_comp_le_of_deriv hAm
    (fun z hz => F.differentiableAt_transition hz.2.1) (injOn_transition.mono fun z hz => hz.2.1)
    hm (fun z hz => hmR z (hAR hz)) G).trans ?_
  gcongr
  · rintro _ ⟨z, hz, rfl⟩; exact hz.2.2

/-! ### Pushed coefficients -/

theorem aestronglyMeasurable_push (p q : ℕ) (i j : ι) {g : ℂ → ℂ} (hg : Measurable g)
    {μ : Measure ℂ} (hμ : μ ≪ volume) :
    AEStronglyMeasurable (F.push p q i g j) μ := by
  have hv : AEStronglyMeasurable (F.push p q i g j) volume := by
    refine (aestronglyMeasurable_indicator_iff (F.isOpen_overlap j i).measurableSet).2 ?_
    have hτ : AEMeasurable (F.transition j i) (volume.restrict (F.overlap j i)) :=
      (continuousOn_transition i j).aemeasurable (F.isOpen_overlap j i).measurableSet
    have hd : AEMeasurable (deriv (F.transition j i)) (volume.restrict (F.overlap j i)) :=
      (continuousOn_deriv_transition i j).aemeasurable (F.isOpen_overlap j i).measurableSet
    exact (((hg.comp_aemeasurable hτ).mul (hd.pow_const p)).mul
      ((Complex.continuous_conj.measurable.comp_aemeasurable hd).pow_const q)).aestronglyMeasurable
  exact hv.mono_ac hμ

/-- **`L^r` bound for pushed coefficients**: for a bounded `χ` with compact support in the target of
chart `i`, `‖push p q i (χ u) j‖_{L^r(coreSlice X j)} ≤ C ‖u‖_{L^r(tsupport χ)}` for every
measurable `u`. -/
theorem exists_eLpNorm_push_le [T2Space Y] {X : Set Y} (hX : IsCompact X) (p q : ℕ) (i j : ι)
    {χ : ℂ → ℂ} (hχc : HasCompactSupport χ) (hχt : tsupport χ ⊆ (F.chart i).target)
    (hχ : Continuous χ) {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrt : r ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : ℂ → ℂ, Measurable u →
      eLpNorm (F.push p q i (fun w => χ w * u w) j) r (volume.restrict (F.coreSlice X j)) ≤
        C * eLpNorm u r (volume.restrict (tsupport χ)) := by
  set K := tsupport χ with hKdef
  obtain ⟨C₀, hC₀, hT⟩ := exists_lintegral_transition_le (F := F) hX i j hχc hχt
  have hR := isCompact_transitionRegion (j := j) hχc hχt
  have hRo := transitionRegion_subset_overlap (F := F) (j := j) hχt
  obtain ⟨Md, hMd⟩ := hR.exists_bound_of_continuousOn
    ((continuousOn_deriv_transition i j).mono hRo)
  obtain ⟨Mχ, hMχ⟩ := hχ.bounded_above_of_compact_support hχc
  set B : ℝ := max Mχ 0 * max Md 0 ^ (p + q) with hB
  have hB0 : 0 ≤ B := by positivity
  set t : ℝ := r.toReal with ht
  have ht0 : 0 < t := ENNReal.toReal_pos hr0 hrt
  refine ⟨ENNReal.ofReal B * C₀ ^ (1 / t), ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hC₀), fun u hu => ?_⟩
  -- pointwise bound
  have hpt : ∀ z ∈ F.coreSlice X j, ‖F.push p q i (fun w => χ w * u w) j z‖ₑ ≤
      ENNReal.ofReal B * (F.overlap j i ∩ F.transition j i ⁻¹' K).indicator
        (fun z => ‖u (F.transition j i z)‖ₑ) z := by
    intro z hz
    by_cases hzo : z ∈ F.overlap j i
    · rw [F.push_of_mem p q _ hzo]
      by_cases hzK : F.transition j i z ∈ K
      · rw [indicator_of_mem (show z ∈ F.overlap j i ∩ F.transition j i ⁻¹' K from ⟨hzo, hzK⟩)]
        have hzR := mem_transitionRegion (F := F) hz.1 hzo hzK
        have hd : ‖deriv (F.transition j i) z‖ ≤ max Md 0 := (hMd z hzR).trans (le_max_left _ _)
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB0]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, hB, pow_add]
        have h1 : ‖χ (F.transition j i z)‖ ≤ max Mχ 0 := (hMχ _).trans (le_max_left _ _)
        have h2 : ‖deriv (F.transition j i) z‖ ^ p ≤ max Md 0 ^ p :=
          pow_le_pow_left₀ (norm_nonneg _) hd p
        have h3 : ‖deriv (F.transition j i) z‖ ^ q ≤ max Md 0 ^ q :=
          pow_le_pow_left₀ (norm_nonneg _) hd q
        calc ‖χ (F.transition j i z)‖ * ‖u (F.transition j i z)‖ *
              ‖deriv (F.transition j i) z‖ ^ p * ‖deriv (F.transition j i) z‖ ^ q
            ≤ max Mχ 0 * ‖u (F.transition j i z)‖ * max Md 0 ^ p * max Md 0 ^ q := by
              gcongr
          _ = max Mχ 0 * (max Md 0 ^ p * max Md 0 ^ q) * ‖u (F.transition j i z)‖ := by ring
      · have h0 : χ (F.transition j i z) = 0 := image_eq_zero_of_notMem_tsupport hzK
        simp [h0]
    · rw [F.push_of_notMem p q _ hzo]
      simp
  have hmeasL := aestronglyMeasurable_push (F := F) p q i j
    (g := fun w => χ w * u w) ?_ (μ := volume.restrict (F.coreSlice X j))
    Measure.restrict_le_self.absolutelyContinuous
  swap
  · exact hχ.measurable.mul hu
  have hslice : MeasurableSet (F.coreSlice X j) := (F.isCompact_coreSlice hX j).measurableSet
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hmeasL,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hu.aestronglyMeasurable, ← ht]
  have h1 : ∫⁻ z in F.coreSlice X j, ‖F.push p q i (fun w => χ w * u w) j z‖ₑ ^ t ≤
      ENNReal.ofReal B ^ t * (C₀ * ∫⁻ w in K, ‖u w‖ₑ ^ t) := by
    calc ∫⁻ z in F.coreSlice X j, ‖F.push p q i (fun w => χ w * u w) j z‖ₑ ^ t
        ≤ ∫⁻ z in F.coreSlice X j, ENNReal.ofReal B ^ t *
            (F.overlap j i ∩ F.transition j i ⁻¹' K).indicator
              (fun z => ‖u (F.transition j i z)‖ₑ ^ t) z := by
          refine setLIntegral_mono' hslice fun z hz => ?_
          refine (ENNReal.rpow_le_rpow (hpt z hz) ht0.le).trans (le_of_eq ?_)
          rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
          congr 1
          by_cases hz' : z ∈ F.overlap j i ∩ F.transition j i ⁻¹' K
          · simp only [indicator_of_mem hz']
          · simp only [indicator_of_notMem hz']
            exact ENNReal.zero_rpow_of_pos ht0
      _ = ENNReal.ofReal B ^ t * ∫⁻ z in F.coreSlice X j,
            (F.overlap j i ∩ F.transition j i ⁻¹' K).indicator
              (fun z => ‖u (F.transition j i z)‖ₑ ^ t) z :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ht0.le ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal B ^ t * (C₀ * ∫⁻ w in K, ‖u w‖ₑ ^ t) := by
          gcongr
          exact hT fun w => ‖u w‖ₑ ^ t
  calc (∫⁻ z in F.coreSlice X j, ‖F.push p q i (fun w => χ w * u w) j z‖ₑ ^ t) ^ (1 / t)
      ≤ (ENNReal.ofReal B ^ t * (C₀ * ∫⁻ w in K, ‖u w‖ₑ ^ t)) ^ (1 / t) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = ENNReal.ofReal B * C₀ ^ (1 / t) * (∫⁻ w in K, ‖u w‖ₑ ^ t) ^ (1 / t) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel ht0.ne', ENNReal.rpow_one, mul_assoc]

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.lintegral_comp_le_of_deriv
#print axioms PLaplaceGenus.HolChartFamily.exists_lintegral_transition_le
#print axioms PLaplaceGenus.HolChartFamily.aestronglyMeasurable_push
#print axioms PLaplaceGenus.HolChartFamily.exists_eLpNorm_push_le
