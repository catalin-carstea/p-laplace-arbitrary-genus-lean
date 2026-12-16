import CauchyOperatorCurveTransition

/-!
# Curve restriction of the patched operators `P` and `Q`

For a chart curve `γ : [a, b] → target j` which is chord-arc and Lipschitz, and a planar operator
`Φ` with `PlanarCurveCompact Φ` (the Cauchy transforms `L` and `L̄`):

* `HolChartFamily.measurable_push` : pushed coefficients of measurable functions are measurable;
* `ParametrixData.exists_push_curve_le` : along `γ`, the pushed term `push p q i (χ_i u)` in
  chart `j` is bounded by `W · 1_E |u ∘ transition j i ∘ γ|` on the transported parameter set `E`;
* `ParametrixData.exists_lintegral_patchOp_curve_le` : `‖patchOp f ∘ γ‖_{L¹[a,b]} ≤ C ‖f‖_{3/2}`;
* `ParametrixData.exists_patchOp_curve_net` : **compactness**: finite nets in `L¹[a, b]` for the
  images of `L^{3/2}`-balls (chartwise norm `lpNormOn X (3/2)`).
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

theorem ChordArcOn.continuousOn {γ : ℝ → ℂ} {s : Set ℝ} {κ Λ : ℝ} (h : ChordArcOn γ s κ Λ) :
    ContinuousOn γ s := by
  refine Metric.continuousOn_iff.2 fun t ht ε hε =>
    ⟨ε / (|Λ| + 1), by positivity, fun u hu hd => ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hd
  calc ‖γ u - γ t‖ ≤ Λ * |u - t| := h.upper u hu t ht
    _ ≤ |Λ| * |u - t| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ ≤ |Λ| * (ε / (|Λ| + 1)) := by gcongr
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg Λ]

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

theorem measurable_push [IsManifold 𝓘(ℂ, ℂ) 1 Y] (p q : ℕ) (i j : ι) {G : ℂ → ℂ}
    (hG : Measurable G) : Measurable (F.push p q i G j) := by
  classical
  have hU := (F.isOpen_overlap j i).measurableSet
  have hτ : Measurable ((F.overlap j i).piecewise (F.transition j i) 0) :=
    (continuousOn_transition i j).measurable_piecewise continuousOn_const hU
  have hd : Measurable ((F.overlap j i).piecewise (deriv (F.transition j i)) 0) :=
    (continuousOn_deriv_transition i j).measurable_piecewise continuousOn_const hU
  have h : F.push p q i G j = (F.overlap j i).indicator (fun w =>
      G ((F.overlap j i).piecewise (F.transition j i) 0 w) *
        (F.overlap j i).piecewise (deriv (F.transition j i)) 0 w ^ p *
        conj ((F.overlap j i).piecewise (deriv (F.transition j i)) 0 w) ^ q) := by
    funext w
    by_cases hw : w ∈ F.overlap j i
    · rw [F.push_of_mem p q _ hw, indicator_of_mem hw, piecewise_eq_of_mem _ _ _ hw,
        piecewise_eq_of_mem _ _ _ hw]
    · rw [F.push_of_notMem p q _ hw, indicator_of_notMem hw]
  rw [h]
  exact (((hG.comp hτ).mul (hd.pow_const p)).mul
    ((Complex.continuous_conj.measurable.comp hd).pow_const q)).indicator hU

namespace ParametrixData

variable [Fintype ι] {X : Set Y} (D : F.ParametrixData X)

omit [Fintype ι] in
/-- **Pointwise bound for a pushed term along a chart curve.** -/
theorem exists_push_curve_le [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y] (p q : ℕ) (i : ι) {j : ι}
    {γ : ℝ → ℂ} {a b κ Λ : ℝ} (hγ : ChordArcOn γ (Icc a b) κ Λ)
    (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (u : ℂ → ℂ), ∀ t ∈ Icc a b,
      ‖F.push p q i (fun w => D.χ i w * u w) j (γ t)‖ₑ ≤
        ENNReal.ofReal W * (F.transportParam j i γ a b (tsupport (D.χ i))).indicator
          (fun t => ‖u (F.transition j i (γ t))‖ₑ) t := by
  set K := tsupport (D.χ i) with hKdef
  have hKc : IsCompact K := D.hasCompactSupport_χ i
  have hKt : K ⊆ (F.chart i).target := D.tsupport_χ_subset_target i
  have hγc := hγ.continuousOn
  set E := F.transportParam j i γ a b K with hE
  have hEc : IsCompact E := isCompact_transportParam hγc hγt hKc hKt
  have hEI : E ⊆ Icc a b := inter_subset_left
  have hEo : ∀ t ∈ E, γ t ∈ F.overlap j i ∧ F.transition j i (γ t) ∈ K := fun t ht =>
    mem_overlap_of_mem_transportParam hγt hKt ht
  have hK'c : IsCompact (γ '' E) := hEc.image_of_continuousOn (hγc.mono hEI)
  have hK'o : γ '' E ⊆ F.overlap j i := by rintro _ ⟨t, ht, rfl⟩; exact (hEo t ht).1
  obtain ⟨Md, hMd⟩ := hK'c.exists_bound_of_continuousOn
    ((continuousOn_deriv_transition i j).mono hK'o)
  obtain ⟨Mχ, hMχ⟩ := (D.contDiff_χ i).continuous.bounded_above_of_compact_support
    (D.hasCompactSupport_χ i)
  refine ⟨max Mχ 0 * max Md 0 ^ (p + q), by positivity, fun u t ht => ?_⟩
  by_cases htE : t ∈ E
  · obtain ⟨hov, -⟩ := hEo t htE
    rw [F.push_of_mem p q _ hov, indicator_of_mem htE, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd : ‖deriv (F.transition j i) (γ t)‖ ≤ max Md 0 :=
      (hMd _ ⟨t, htE, rfl⟩).trans (le_max_left _ _)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, pow_add]
    have h1 : ‖D.χ i (F.transition j i (γ t))‖ ≤ max Mχ 0 := (hMχ _).trans (le_max_left _ _)
    have h2 : ‖deriv (F.transition j i) (γ t)‖ ^ p ≤ max Md 0 ^ p :=
      pow_le_pow_left₀ (norm_nonneg _) hd p
    have h3 : ‖deriv (F.transition j i) (γ t)‖ ^ q ≤ max Md 0 ^ q :=
      pow_le_pow_left₀ (norm_nonneg _) hd q
    calc ‖D.χ i (F.transition j i (γ t))‖ * ‖u (F.transition j i (γ t))‖ *
          ‖deriv (F.transition j i) (γ t)‖ ^ p * ‖deriv (F.transition j i) (γ t)‖ ^ q
        ≤ max Mχ 0 * ‖u (F.transition j i (γ t))‖ * max Md 0 ^ p * max Md 0 ^ q := by gcongr
      _ = max Mχ 0 * (max Md 0 ^ p * max Md 0 ^ q) * ‖u (F.transition j i (γ t))‖ := by ring
  · rw [indicator_of_notMem htE, mul_zero, nonpos_iff_eq_zero, eNorm_eq_zero]
    by_cases hov : γ t ∈ F.overlap j i
    · have hnK : F.transition j i (γ t) ∉ K := fun h =>
        htE (mem_transportParam_of_mem_overlap ht hov h)
      rw [F.push_of_mem p q _ hov, image_eq_zero_of_notMem_tsupport hnK]
      ring
    · exact F.push_of_notMem p q _ hov

omit [Fintype ι] in
/-- The integrated form of `exists_push_curve_le`. -/
theorem exists_lintegral_push_curve_le [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y] (p q : ℕ) (i : ι)
    {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ} (hγ : ChordArcOn γ (Icc a b) κ Λ)
    (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (u : ℂ → ℂ),
      ∫⁻ t in Icc a b, ‖F.push p q i (fun w => D.χ i w * u w) j (γ t)‖ₑ ≤
        ENNReal.ofReal W * ∫⁻ t in F.transportParam j i γ a b (tsupport (D.χ i)),
          ‖u (F.transition j i (γ t))‖ₑ := by
  obtain ⟨W, hW, hb⟩ := D.exists_push_curve_le p q i hγ hγt
  have hEm : MeasurableSet (F.transportParam j i γ a b (tsupport (D.χ i))) :=
    (isCompact_transportParam hγ.continuousOn hγt (D.hasCompactSupport_χ i)
      (D.tsupport_χ_subset_target i)).measurableSet
  refine ⟨W, hW, fun u => ?_⟩
  calc ∫⁻ t in Icc a b, ‖F.push p q i (fun w => D.χ i w * u w) j (γ t)‖ₑ
      ≤ ∫⁻ t in Icc a b, ENNReal.ofReal W * (F.transportParam j i γ a b
          (tsupport (D.χ i))).indicator (fun t => ‖u (F.transition j i (γ t))‖ₑ) t :=
        setLIntegral_mono' measurableSet_Icc fun t ht => hb u t ht
    _ ≤ ∫⁻ t, ENNReal.ofReal W * (F.transportParam j i γ a b
          (tsupport (D.χ i))).indicator (fun t => ‖u (F.transition j i (γ t))‖ₑ) t :=
        setLIntegral_le_lintegral _ _
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hEm]

omit [Fintype ι] in
theorem eLpNorm_data_le [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] (hX : IsCompact X) {L : ℝ}
    (hL : ∀ i w, ‖D.loc i w‖ ≤ L) (f : ι → ℂ → ℂ) (i : ι) (hf : Measurable (f i)) :
    eLpNorm (D.data f i) (3 / 2) volume ≤
      ENNReal.ofReal L * eLpNorm (f i) (3 / 2) (volume.restrict (F.coreSlice X i)) := by
  rw [data, eLpNorm_indicator_eq_eLpNorm_restrict
    (F.isCompact_coreSlice hX i).measurableSet.nullMeasurableSet]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((D.contDiff_loc i).continuous.measurable.mul hf).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_) _
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hL i w) (norm_nonneg _)

theorem eLpNorm_le_lpNormOn' (X : Set Y) (r : ℝ≥0∞) (a : ι → ℂ → ℂ) (i : ι) :
    eLpNorm (a i) r (volume.restrict (F.coreSlice X i)) ≤ F.lpNormOn X r a :=
  Finset.single_le_sum (f := fun i => eLpNorm (a i) r (volume.restrict (F.coreSlice X i)))
    (fun _ _ => bot_le) (Finset.mem_univ i)

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

omit [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem aemeasurable_push_curve (p q : ℕ) (i : ι) {j : ι} {G : ℂ → ℂ} (hG : Measurable G)
    {γ : ℝ → ℂ} {a b : ℝ} (hγc : ContinuousOn γ (Icc a b)) :
    AEMeasurable (fun t => F.push p q i G j (γ t)) (volume.restrict (Icc a b)) :=
  (measurable_push p q i j hG).comp_aemeasurable (hγc.aemeasurable measurableSet_Icc)

omit [Fintype ι] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- The data in chart `i` of the transported curve, packaged. -/
theorem goodCurve_χ (i : ι) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ} (hab : a ≤ b)
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ c : ℝ → ℂ, GoodCurve c (F.transportParam j i γ a b (tsupport (D.χ i))) ∧
      ∀ t ∈ F.transportParam j i γ a b (tsupport (D.χ i)), c t = F.transition j i (γ t) := by
  classical
  refine ⟨_, goodCurve_transport hab hγ hγ.continuousOn hγt (D.hasCompactSupport_χ i)
    (D.tsupport_χ_subset_target i), fun t ht => ?_⟩
  rw [piecewise_eq_of_mem _ _ _ ht]

/-- **Boundedness** of the curve restriction of the patched operators `L^{3/2} → L¹[a, b]`. -/
theorem exists_lintegral_patchOp_curve_le (hX : IsCompact X) (p q : ℕ) {Φ : (ℂ → ℂ) → ℂ → ℂ}
    (hΦ : PlanarCurveCompact Φ) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ} (hab : a ≤ b)
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      ∫⁻ t in Icc a b, ‖D.patchOp p q Φ f j (γ t)‖ₑ ≤ C * F.lpNormOn X (3 / 2) f := by
  obtain ⟨R0, -, hR0⟩ := exists_radius_core (F := F)
  obtain ⟨L, -, hL⟩ := D.exists_loc_bound
  have hW : ∀ i, ∃ W : ℝ, 0 ≤ W ∧ ∀ (u : ℂ → ℂ),
      ∫⁻ t in Icc a b, ‖F.push p q i (fun w => D.χ i w * u w) j (γ t)‖ₑ ≤
        ENNReal.ofReal W * ∫⁻ t in F.transportParam j i γ a b (tsupport (D.χ i)),
          ‖u (F.transition j i (γ t))‖ₑ := fun i => D.exists_lintegral_push_curve_le p q i hγ hγt
  choose W hW0 hWb using hW
  have hc := fun i => D.goodCurve_χ i hab hγ hγt
  choose c hcg hceq using hc
  have hC : ∀ i, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h, Measurable h → (∀ w ∉ closedBall (0 : ℂ) R0, h w = 0) →
      ∫⁻ t in F.transportParam j i γ a b (tsupport (D.χ i)), ‖Φ h (c i t)‖ₑ ≤
        C * eLpNorm h (3 / 2) volume := fun i => hΦ.bound _ _ (hcg i) R0
  choose C hCt hCb using hC
  refine ⟨∑ i, ENNReal.ofReal (W i) * C i * ENNReal.ofReal L,
    ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hCt i)) ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  have hdm : ∀ i, Measurable (D.data f i) := fun i => D.measurable_data hX (hf i)
  have hGm : ∀ i, Measurable fun w => D.χ i w * Φ (D.data f i) w := fun i =>
    (D.contDiff_χ i).continuous.measurable.mul (hΦ.measurable _ (hdm i))
  calc ∫⁻ t in Icc a b, ‖D.patchOp p q Φ f j (γ t)‖ₑ
      ≤ ∫⁻ t in Icc a b, ∑ i, ‖F.push p q i (fun w => D.χ i w * Φ (D.data f i) w) j (γ t)‖ₑ := by
        refine lintegral_mono fun t => ?_
        rw [D.patchOp_apply, Finset.sum_apply]
        exact eNorm_sum_le _ _
    _ = ∑ i, ∫⁻ t in Icc a b, ‖F.push p q i (fun w => D.χ i w * Φ (D.data f i) w) j (γ t)‖ₑ :=
        lintegral_finsetSum' _ fun i _ => (aemeasurable_push_curve p q i (hGm i)
          hγ.continuousOn).eNorm
    _ ≤ ∑ i, ENNReal.ofReal (W i) * C i * ENNReal.ofReal L * F.lpNormOn X (3 / 2) f := by
        refine Finset.sum_le_sum fun i _ => (hWb i _).trans ?_
        have hEm : MeasurableSet (F.transportParam j i γ a b (tsupport (D.χ i))) :=
          (hcg i).measurableSet
        rw [setLIntegral_congr_fun hEm (g := fun t => ‖Φ (D.data f i) (c i t)‖ₑ)
          (fun t ht => by simp only [hceq i t ht])]
        calc ENNReal.ofReal (W i) * ∫⁻ t in F.transportParam j i γ a b (tsupport (D.χ i)),
              ‖Φ (D.data f i) (c i t)‖ₑ
            ≤ ENNReal.ofReal (W i) * (C i * eLpNorm (D.data f i) (3 / 2) volume) := by
              gcongr
              exact hCb i _ (hdm i) fun w hw => D.data_eq_zero_of_notMem hR0 f i hw
          _ ≤ ENNReal.ofReal (W i) * (C i * (ENNReal.ofReal L * F.lpNormOn X (3 / 2) f)) := by
              gcongr
              exact (D.eLpNorm_data_le hX hL f i (hf i)).trans
                (by gcongr; exact eLpNorm_le_lpNormOn' X _ f i)
          _ = _ := by ring
    _ = (∑ i, ENNReal.ofReal (W i) * C i * ENNReal.ofReal L) * F.lpNormOn X (3 / 2) f :=
        (Finset.sum_mul _ _ _).symm

/-- **Compactness** of the curve restriction of the patched operators `L^{3/2} → L¹[a, b]`. -/
theorem exists_patchOp_curve_net (hX : IsCompact X) (p q : ℕ) {Φ : (ℂ → ℂ) → ℂ → ℂ}
    (hΦ : PlanarCurveCompact Φ) {j : ι} {γ : ℝ → ℂ} {a b κ Λ : ℝ} (hab : a ≤ b)
    (hγ : ChordArcOn γ (Icc a b) κ Λ) (hγt : ∀ t ∈ Icc a b, γ t ∈ (F.chart j).target)
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ℝ → ℂ), (∀ g ∈ N, AEMeasurable g (volume.restrict (Icc a b))) ∧
      ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) → F.lpNormOn X (3 / 2) f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, ∫⁻ t in Icc a b, ‖D.patchOp p q Φ f j (γ t) - g t‖ₑ ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨R0, -, hR0⟩ := exists_radius_core (F := F)
  obtain ⟨L, hL0, hL⟩ := D.exists_loc_bound
  have hW : ∀ i, ∃ W : ℝ, 0 ≤ W ∧ ∀ (u : ℂ → ℂ),
      ∫⁻ t in Icc a b, ‖F.push p q i (fun w => D.χ i w * u w) j (γ t)‖ₑ ≤
        ENNReal.ofReal W * ∫⁻ t in F.transportParam j i γ a b (tsupport (D.χ i)),
          ‖u (F.transition j i (γ t))‖ₑ := fun i => D.exists_lintegral_push_curve_le p q i hγ hγt
  choose W hW0 hWb using hW
  have hc := fun i => D.goodCurve_χ i hab hγ hγt
  choose c hcg hceq using hc
  set Wt : ℝ := ∑ i, W i with hWt
  have hWt0 : 0 ≤ Wt := Finset.sum_nonneg fun i _ => hW0 i
  set δ' : ℝ := δ / (Wt + 1) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hN : ∀ i, ∃ N : Finset (ℂ → ℂ), (∀ g ∈ N, Measurable g) ∧ ∀ h, Measurable h →
      (∀ w ∉ closedBall (0 : ℂ) R0, h w = 0) →
        eLpNorm h (3 / 2) volume ≤ ENNReal.ofReal (L * max M 0) →
          ∃ g ∈ N, ∫⁻ t in F.transportParam j i γ a b (tsupport (D.χ i)),
            ‖Φ h (c i t) - g (c i t)‖ₑ ≤ ENNReal.ofReal δ' := fun i =>
    hΦ.net _ _ (hcg i) R0 (L * max M 0) δ' hδ'0
  choose N hNm hN using hN
  refine ⟨(Fintype.piFinset N).image
    (fun g t => ∑ i, F.push p q i (fun w => D.χ i w * g i w) j (γ t)), ?_, fun f hf hfM => ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    refine Finset.aemeasurable_fun_sum _ fun i _ => aemeasurable_push_curve p q i ?_
      hγ.continuousOn
    exact (D.contDiff_χ i).continuous.measurable.mul (hNm i _ (Fintype.mem_piFinset.1 hg' i))
  have hdm : ∀ i, Measurable (D.data f i) := fun i => D.measurable_data hX (hf i)
  have hsel : ∀ i, ∃ g ∈ N i, ∫⁻ t in F.transportParam j i γ a b (tsupport (D.χ i)),
      ‖Φ (D.data f i) (c i t) - g (c i t)‖ₑ ≤ ENNReal.ofReal δ' := by
    intro i
    refine hN i _ (hdm i) (fun w hw => D.data_eq_zero_of_notMem hR0 f i hw) ?_
    refine (D.eLpNorm_data_le hX hL f i (hf i)).trans ?_
    rw [ENNReal.ofReal_mul hL0]
    gcongr
    exact (eLpNorm_le_lpNormOn' X _ f i).trans
      (hfM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  choose g hgN hg using hsel
  refine ⟨fun t => ∑ i, F.push p q i (fun w => D.χ i w * g i w) j (γ t),
    Finset.mem_image.2 ⟨g, Fintype.mem_piFinset.2 hgN, rfl⟩, ?_⟩
  have hGm : ∀ i, Measurable fun w => D.χ i w * (Φ (D.data f i) w - g i w) := fun i =>
    (D.contDiff_χ i).continuous.measurable.mul
      ((hΦ.measurable _ (hdm i)).sub (hNm i _ (hgN i)))
  calc ∫⁻ t in Icc a b, ‖D.patchOp p q Φ f j (γ t) -
        ∑ i, F.push p q i (fun w => D.χ i w * g i w) j (γ t)‖ₑ
      ≤ ∫⁻ t in Icc a b, ∑ i,
          ‖F.push p q i (fun w => D.χ i w * (Φ (D.data f i) w - g i w)) j (γ t)‖ₑ := by
        refine lintegral_mono fun t => ?_
        rw [D.patchOp_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
        refine (eNorm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [push_sub_apply]
        congr 3
        funext w
        ring
    _ = ∑ i, ∫⁻ t in Icc a b,
          ‖F.push p q i (fun w => D.χ i w * (Φ (D.data f i) w - g i w)) j (γ t)‖ₑ :=
        lintegral_finsetSum' _ fun i _ => (aemeasurable_push_curve p q i (hGm i)
          hγ.continuousOn).eNorm
    _ ≤ ∑ i, ENNReal.ofReal (W i) * ENNReal.ofReal δ' := by
        refine Finset.sum_le_sum fun i _ => (hWb i _).trans ?_
        have hEm : MeasurableSet (F.transportParam j i γ a b (tsupport (D.χ i))) :=
          (hcg i).measurableSet
        rw [setLIntegral_congr_fun hEm
          (g := fun t => ‖Φ (D.data f i) (c i t) - g i (c i t)‖ₑ)
          (fun t ht => by simp only [hceq i t ht])]
        gcongr
        exact hg i
    _ ≤ ENNReal.ofReal δ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => hW0 i,
          ← ENNReal.ofReal_mul hWt0]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hδ', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- The curve restriction of `patchOp f` is a.e. measurable. -/
theorem aemeasurable_patchOp_curve (hX : IsCompact X) (p q : ℕ) {Φ : (ℂ → ℂ) → ℂ → ℂ}
    (hΦ : PlanarCurveCompact Φ) {j : ι} {γ : ℝ → ℂ} {a b : ℝ} (hγc : ContinuousOn γ (Icc a b))
    {f : ι → ℂ → ℂ} (hf : ∀ i, Measurable (f i)) :
    AEMeasurable (fun t => D.patchOp p q Φ f j (γ t)) (volume.restrict (Icc a b)) := by
  simp_rw [D.patchOp_apply, Finset.sum_apply]
  exact Finset.aemeasurable_fun_sum _ fun i _ => aemeasurable_push_curve p q i
    ((D.contDiff_χ i).continuous.measurable.mul (hΦ.measurable _ (D.measurable_data hX (hf i))))
    hγc

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.measurable_push
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_push_curve_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_lintegral_patchOp_curve_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_patchOp_curve_net
