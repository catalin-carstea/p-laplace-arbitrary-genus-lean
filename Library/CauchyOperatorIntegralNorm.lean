import CauchyOperatorIntegralPlanar
import CauchyOperatorIntegralChart
import CauchyParametrixDel

/-!
# The patched Cauchy operators `P` and `Q` from `L¹` to `L^{3/2}` (Lemma 3, part 2, first step)

Integral norms of coefficient families are measured chartwise on the core slices:
`HolChartFamily.lpNormOn X r a = ∑ i, ‖a i‖_{L^r(coreSlice X i)}`.

* `PlanarL1Compact Φ` : a planar operator `Φ` on data supported in closed balls is measurable,
  bounded `L¹ → L^{3/2}(B)` and compact in the form of total boundedness of the image of every
  `L¹`-ball. `planarL1Compact_cauchyTransform` and `planarL1Compact_cauchyTransformConj` : the
  Cauchy transforms `L` and `L̄` qualify (`exists_cauchyOp_net`, truncated kernel plus
  Arzelà–Ascoli).
* `ParametrixData.patchOp p q Φ f = ∑ i, push p q i (χ_i · Φ (1_{coreSlice} ρ̃_i f_i))`; the
  operators `P` (`P_eq_patchOp`) and `Q` (`Q_eq_patchOp`) are of this form.
* `ParametrixData.exists_lpNormOn_patchOp_le` : `‖patchOp f‖_{3/2} ≤ C ‖f‖_1`.
* `ParametrixData.exists_patchOp_net` : **compactness**: for every `M, δ` there are finitely many
  coefficient families `g` such that every `patchOp f` with `‖f‖_1 ≤ M` is within `δ` of one of
  them in the chartwise `L^{3/2}` norm.
* Specializations `exists_lpNormOn_P_le`, `exists_P_net`, `exists_lpNormOn_Q_le`, `exists_Q_net`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

/-! ### Planar operators that are compact `L¹ → L^{3/2}` on balls -/

/-- A planar operator which is measurable, bounded `L¹ → L^{3/2}(B)` on every centred closed ball
`B`, and maps `L¹`-bounded data supported in `B` to a totally bounded subset of `L^{3/2}(B)`. -/
structure PlanarL1Compact (Φ : (ℂ → ℂ) → ℂ → ℂ) : Prop where
  measurable : ∀ h, Measurable h → Measurable (Φ h)
  bound : ∀ R : ℝ, 0 < R → ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ h, Measurable h →
    eLpNorm (Φ h) (3 / 2) (volume.restrict (closedBall 0 R)) ≤ A * ∫⁻ w, ‖h w‖ₑ
  net : ∀ R M δ : ℝ, 0 < M → 0 < δ → ∃ N : Finset (ℂ → ℂ), (∀ g ∈ N, Measurable g) ∧
    ∀ h, Integrable h → (∀ w ∉ closedBall 0 R, h w = 0) → ∫ w, ‖h w‖ ≤ M →
      ∃ g ∈ N, eLpNorm (fun z => Φ h z - g z) (3 / 2) (volume.restrict (closedBall 0 R)) ≤
        ENNReal.ofReal δ

theorem planarL1Compact_cauchyOp : PlanarL1Compact cauchyOp where
  measurable _ hh := measurable_cauchyOp hh
  bound _ hR := ⟨_, ENNReal.ofReal_ne_top, fun _ hh =>
    eLpNorm_cauchyOp_le 0 hR hh.aestronglyMeasurable⟩
  net R _ _ hM hδ := exists_cauchyOp_net_of_le 0 R hM hδ

theorem PlanarL1Compact.const_mul {Φ : (ℂ → ℂ) → ℂ → ℂ} (hΦ : PlanarL1Compact Φ) (c : ℂ) :
    PlanarL1Compact fun h z => c * Φ h z where
  measurable h hh := measurable_const.mul (hΦ.measurable h hh)
  bound R hR := by
    obtain ⟨A, hA, hb⟩ := hΦ.bound R hR
    refine ⟨‖c‖ₑ * A, ENNReal.mul_ne_top eNorm_ne_top hA, fun h hh => ?_⟩
    have h1 : (fun z => c * Φ h z) = c • Φ h := rfl
    rw [h1, eLpNorm_const_smul, mul_assoc]
    gcongr
    exact hb h hh
  net R M δ hM hδ := by
    obtain ⟨N, hNm, hN⟩ := hΦ.net R M (δ / (‖c‖ + 1)) hM (by positivity)
    classical
    refine ⟨N.image fun g z => c * g z, ?_, fun h hh hs hM' => ?_⟩
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
      exact measurable_const.mul (hNm g' hg')
    · obtain ⟨g, hgN, hg⟩ := hN h hh hs hM'
      refine ⟨fun z => c * g z, Finset.mem_image.2 ⟨g, hgN, rfl⟩, ?_⟩
      have h1 : (fun z => c * Φ h z - c * g z) = c • fun z => Φ h z - g z := by
        funext z; simp [mul_sub]
      rw [h1, eLpNorm_const_smul]
      calc ‖c‖ₑ * eLpNorm (fun z => Φ h z - g z) (3 / 2) (volume.restrict (closedBall 0 R))
          ≤ ENNReal.ofReal ‖c‖ * ENNReal.ofReal (δ / (‖c‖ + 1)) := by
            rw [ofReal_norm]; gcongr
        _ ≤ ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg c]

theorem eLpNorm_conj_eq {μ : Measure ℂ} {u : ℂ → ℂ} (hu : AEStronglyMeasurable u μ) (r : ℝ≥0∞) :
    eLpNorm (fun z => conj (u z)) r μ = eLpNorm u r μ :=
  eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hu) hu
    (Eventually.of_forall fun _ => RCLike.norm_conj _)

theorem PlanarL1Compact.conj {Φ : (ℂ → ℂ) → ℂ → ℂ} (hΦ : PlanarL1Compact Φ) :
    PlanarL1Compact fun h z => conj (Φ (fun w => conj (h w)) z) where
  measurable h hh := Complex.continuous_conj.measurable.comp
    (hΦ.measurable _ (Complex.continuous_conj.measurable.comp hh))
  bound R hR := by
    obtain ⟨A, hA, hb⟩ := hΦ.bound R hR
    refine ⟨A, hA, fun h hh => ?_⟩
    have hm : Measurable (Φ (fun w => conj (h w))) :=
      hΦ.measurable _ (Complex.continuous_conj.measurable.comp hh)
    rw [eLpNorm_conj_eq hm.aestronglyMeasurable]
    refine (hb _ (Complex.continuous_conj.measurable.comp hh)).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun w => ?_
    simp only [← ofReal_norm, Function.comp_apply, RCLike.norm_conj]
  net R M δ hM hδ := by
    obtain ⟨N, hNm, hN⟩ := hΦ.net R M δ hM hδ
    classical
    refine ⟨N.image fun g z => conj (g z), ?_, fun h hh hs hM' => ?_⟩
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
      exact Complex.continuous_conj.measurable.comp (hNm g' hg')
    · obtain ⟨g, hgN, hg⟩ := hN (fun w => conj (h w))
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp hh)
        (fun w hw => by simp [hs w hw]) (by simpa using hM')
      refine ⟨fun z => conj (g z), Finset.mem_image.2 ⟨g, hgN, rfl⟩, ?_⟩
      have h1 : (fun z => conj (Φ (fun w => conj (h w)) z) - conj (g z)) =
          fun z => conj (Φ (fun w => conj (h w)) z - g z) := by
        funext z; simp
      rw [h1]
      refine le_trans (le_of_eq ?_) hg
      by_cases hm : AEStronglyMeasurable (fun z => Φ (fun w => conj (h w)) z - g z)
        (volume.restrict (closedBall 0 R))
      · exact eLpNorm_conj_eq hm _
      · have hm' : ¬ AEStronglyMeasurable
            (fun z => conj (Φ (fun w => conj (h w)) z - g z)) (volume.restrict (closedBall 0 R)) :=
          fun h' => hm (by simpa using Complex.continuous_conj.comp_aestronglyMeasurable h')
        rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable hm']

theorem cauchyTransform_eq_mul_cauchyOp :
    (TauCeti.cauchyTransform : (ℂ → ℂ) → ℂ → ℂ) = fun h z => (Real.pi : ℂ)⁻¹ * cauchyOp h z := by
  funext h z
  simp [TauCeti.cauchyTransform_apply, cauchyOp, smul_eq_mul]

theorem planarL1Compact_cauchyTransform :
    PlanarL1Compact (TauCeti.cauchyTransform : (ℂ → ℂ) → ℂ → ℂ) := by
  rw [cauchyTransform_eq_mul_cauchyOp]
  exact planarL1Compact_cauchyOp.const_mul _

theorem planarL1Compact_cauchyTransformConj : PlanarL1Compact cauchyTransformConj :=
  planarL1Compact_cauchyTransform.conj

/-! ### Chartwise integral norms and the patched operators -/

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  (F : HolChartFamily Y ι)

/-- **Chartwise `L^r` norm over `X`**: `∑ i, ‖a i‖_{L^r(coreSlice X i)}`. -/
def lpNormOn (X : Set Y) (r : ℝ≥0∞) (a : ι → ℂ → ℂ) : ℝ≥0∞ :=
  ∑ i, eLpNorm (a i) r (volume.restrict (F.coreSlice X i))

variable {F}

theorem eLpNorm_le_lpNormOn (X : Set Y) (r : ℝ≥0∞) (a : ι → ℂ → ℂ) (i : ι) :
    eLpNorm (a i) r (volume.restrict (F.coreSlice X i)) ≤ F.lpNormOn X r a :=
  Finset.single_le_sum (f := fun i => eLpNorm (a i) r (volume.restrict (F.coreSlice X i)))
    (fun _ _ => bot_le) (Finset.mem_univ i)

theorem exists_radius_core : ∃ R > 0, ∀ i, F.core i ⊆ closedBall (0 : ℂ) R := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun i => F.isCompact_core i).isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun i => ?_⟩
  exact (subset_iUnion (fun i => F.core i) i).trans
    (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))

omit [Fintype ι] in
theorem push_sub_apply (p q : ℕ) (i : ι) (g h : ℂ → ℂ) (j : ι) (z : ℂ) :
    F.push p q i g j z - F.push p q i h j z = F.push p q i (fun w => g w - h w) j z := by
  by_cases hz : z ∈ F.overlap j i
  · simp only [F.push_of_mem p q _ hz]
    ring
  · simp [F.push_of_notMem p q _ hz]

namespace ParametrixData

variable {X : Set Y} (D : F.ParametrixData X)

/-- The generic patched operator `∑ i, push p q i (χ_i · Φ (1_{coreSlice X i} ρ̃_i f_i))`. -/
def patchOp (p q : ℕ) (Φ : (ℂ → ℂ) → ℂ → ℂ) (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  ∑ i, F.push p q i fun w => D.χ i w * Φ (D.data f i) w

theorem P_eq_patchOp : D.P = D.patchOp 0 0 TauCeti.cauchyTransform := rfl

theorem Q_eq_patchOp : D.Q = D.patchOp 0 1 cauchyTransformConj := rfl

theorem patchOp_apply (p q : ℕ) (Φ : (ℂ → ℂ) → ℂ → ℂ) (f : ι → ℂ → ℂ) (j : ι) :
    D.patchOp p q Φ f j = ∑ i, F.push p q i (fun w => D.χ i w * Φ (D.data f i) w) j := by
  simp [patchOp, Finset.sum_apply]

theorem exists_loc_bound [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i w, ‖D.loc i w‖ ≤ L := by
  have h : ∀ i, ∃ L : ℝ, ∀ w, ‖D.loc i w‖ ≤ L := fun i =>
    (D.contDiff_loc i).continuous.bounded_above_of_compact_support
      (hasCompactSupport_localPartition D.subordinate i)
  choose L hL using h
  refine ⟨∑ i, max (L i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun i w => ?_⟩
  exact (hL i w).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (L i) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ i)))

variable [T2Space Y]

omit [Fintype ι] in
theorem measurable_data [IsManifold 𝓘(ℂ, ℂ) ∞ Y] (hX : IsCompact X) {f : ι → ℂ → ℂ} {i : ι}
    (hf : Measurable (f i)) : Measurable (D.data f i) :=
  (((D.contDiff_loc i).continuous.measurable.mul hf)).indicator
    (F.isCompact_coreSlice hX i).measurableSet

omit [Fintype ι] [T2Space Y] in
theorem data_eq_zero_of_notMem {R : ℝ} (hR : ∀ i, F.core i ⊆ closedBall (0 : ℂ) R)
    (f : ι → ℂ → ℂ) (i : ι) {w : ℂ} (hw : w ∉ closedBall (0 : ℂ) R) : D.data f i w = 0 :=
  indicator_of_notMem (fun (h : w ∈ F.coreSlice X i) => hw (hR i h.1)) _

omit [Fintype ι] in
theorem lintegral_data_le (hX : IsCompact X) {L : ℝ} (hL : ∀ i w, ‖D.loc i w‖ ≤ L)
    {f : ι → ℂ → ℂ} {i : ι} (hf : Measurable (f i)) :
    ∫⁻ w, ‖D.data f i w‖ₑ ≤
      ENNReal.ofReal L * eLpNorm (f i) 1 (volume.restrict (F.coreSlice X i)) := by
  have hs := (F.isCompact_coreSlice hX i).measurableSet
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable.restrict,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [data, eNorm_indicator_eq_indicator_eNorm]
  rw [lintegral_indicator hs]
  refine lintegral_mono fun w => ?_
  rw [eNorm_mul, ← ofReal_norm (D.loc i w)]
  gcongr
  exact hL i w

omit [Fintype ι] [T2Space Y] in
theorem tsupport_χ_subset_ball {R : ℝ} (hR : ∀ i, F.core i ⊆ closedBall (0 : ℂ) R) (i : ι) :
    tsupport (D.χ i) ⊆ closedBall 0 R :=
  (D.tsupport_χ i).trans (interior_subset.trans (hR i))

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

omit [Fintype ι] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- The chart transfer constants for the pushed cutoff terms. -/
theorem exists_push_consts (hX : IsCompact X) (p q : ℕ) :
    ∃ C : ι → ι → ℝ≥0∞, (∀ i j, C i j ≠ ⊤) ∧ ∀ i j (u : ℂ → ℂ), Measurable u →
      eLpNorm (F.push p q i (fun w => D.χ i w * u w) j) (3 / 2)
          (volume.restrict (F.coreSlice X j)) ≤
        C i j * eLpNorm u (3 / 2) (volume.restrict (tsupport (D.χ i))) := by
  have h : ∀ i j, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : ℂ → ℂ, Measurable u →
      eLpNorm (F.push p q i (fun w => D.χ i w * u w) j) (3 / 2)
          (volume.restrict (F.coreSlice X j)) ≤
        C * eLpNorm u (3 / 2) (volume.restrict (tsupport (D.χ i))) := fun i j =>
    exists_eLpNorm_push_le hX p q i j (D.hasCompactSupport_χ i) (D.tsupport_χ_subset_target i)
      (D.contDiff_χ i).continuous (by norm_num) (ENNReal.div_ne_top (by simp) (by simp))
  choose C hC hb using h
  exact ⟨C, hC, hb⟩

/-- **Boundedness `L¹ → L^{3/2}`** of the patched operators. -/
theorem exists_lpNormOn_patchOp_le (hX : IsCompact X) (p q : ℕ) {Φ : (ℂ → ℂ) → ℂ → ℂ}
    (hΦ : PlanarL1Compact Φ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) (D.patchOp p q Φ f) ≤ C * F.lpNormOn X 1 f := by
  obtain ⟨R, hR0, hR⟩ := exists_radius_core (F := F)
  obtain ⟨L, -, hL⟩ := D.exists_loc_bound
  obtain ⟨A, hA, hAb⟩ := hΦ.bound R hR0
  obtain ⟨C, hC, hCb⟩ := D.exists_push_consts hX p q
  refine ⟨∑ j, ∑ i, C i j * A * ENNReal.ofReal L, ?_, fun f hf => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (hC i j) hA) ENNReal.ofReal_ne_top
  rw [lpNormOn, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [D.patchOp_apply, Finset.sum_mul]
  refine (eLpNorm_sum_le one_le_three_halves).trans (Finset.sum_le_sum fun i _ => ?_)
  have hm : Measurable (Φ (D.data f i)) := hΦ.measurable _ (D.measurable_data hX (hf i))
  calc eLpNorm (F.push p q i (fun w => D.χ i w * Φ (D.data f i) w) j) (3 / 2)
        (volume.restrict (F.coreSlice X j))
      ≤ C i j * eLpNorm (Φ (D.data f i)) (3 / 2) (volume.restrict (tsupport (D.χ i))) :=
        hCb i j _ hm
    _ ≤ C i j * eLpNorm (Φ (D.data f i)) (3 / 2) (volume.restrict (closedBall 0 R)) := by
        gcongr
        exact D.tsupport_χ_subset_ball hR i
    _ ≤ C i j * (A * (ENNReal.ofReal L * eLpNorm (f i) 1 (volume.restrict (F.coreSlice X i)))) := by
        gcongr
        refine (hAb _ (D.measurable_data hX (hf i))).trans ?_
        gcongr
        exact D.lintegral_data_le hX hL (hf i)
    _ ≤ C i j * A * ENNReal.ofReal L * F.lpNormOn X 1 f := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr
        exact eLpNorm_le_lpNormOn X 1 f i

/-- **Compactness `L¹ → L^{3/2}`** of the patched operators: the image of every `L¹`-ball is
totally bounded for the chartwise `L^{3/2}` norm. -/
theorem exists_patchOp_net (hX : IsCompact X) (p q : ℕ) {Φ : (ℂ → ℂ) → ℂ → ℂ}
    (hΦ : PlanarL1Compact Φ) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ι → ℂ → ℂ), ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, F.lpNormOn X (3 / 2) (D.patchOp p q Φ f - g) ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨R, hR0, hR⟩ := exists_radius_core (F := F)
  obtain ⟨L, hL0, hL⟩ := D.exists_loc_bound
  obtain ⟨C, hC, hCb⟩ := D.exists_push_consts hX p q
  set Ct : ℝ≥0∞ := ∑ j, ∑ i, C i j with hCt
  have hCtt : Ct ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => ENNReal.sum_ne_top.2 fun i _ => hC i j
  set M' : ℝ := L * max M 0 + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  set δ' : ℝ := δ / (Ct.toReal + 1) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨N₀, hN₀m, hN₀⟩ := hΦ.net R M' δ' hM'0 hδ'0
  refine ⟨(Fintype.piFinset fun _ : ι => N₀).image
    (fun g => ∑ i, F.push p q i fun w => D.χ i w * g i w), fun f hf hfM => ?_⟩
  have hfin : ∀ i, eLpNorm (f i) 1 (volume.restrict (F.coreSlice X i)) ≤ ENNReal.ofReal M :=
    fun i => (eLpNorm_le_lpNormOn X 1 f i).trans hfM
  have hsel : ∀ i, ∃ g ∈ N₀, eLpNorm (fun z => Φ (D.data f i) z - g z) (3 / 2)
      (volume.restrict (closedBall 0 R)) ≤ ENNReal.ofReal δ' := by
    intro i
    have hdm := D.measurable_data hX (hf i)
    have hlin := D.lintegral_data_le hX hL (hf i)
    have hlin' : ∫⁻ w, ‖D.data f i w‖ₑ ≤ ENNReal.ofReal (L * max M 0) := by
      refine hlin.trans ?_
      rw [ENNReal.ofReal_mul hL0]
      gcongr
      exact (hfin i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hint : Integrable (D.data f i) :=
      ⟨hdm.aestronglyMeasurable, lt_of_le_of_lt hlin' ENNReal.ofReal_lt_top⟩
    refine hN₀ _ hint (fun w hw => D.data_eq_zero_of_notMem hR f i hw) ?_
    rw [integral_norm_eq_lintegral_eNorm hdm.aestronglyMeasurable]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hlin').trans ?_
    linarith
  choose g hgN hg using hsel
  refine ⟨∑ i, F.push p q i fun w => D.χ i w * g i w,
    Finset.mem_image.2 ⟨g, Fintype.mem_piFinset.2 hgN, rfl⟩, ?_⟩
  have hdiff : ∀ j, (D.patchOp p q Φ f - ∑ i, F.push p q i fun w => D.χ i w * g i w) j =
      ∑ i, F.push p q i (fun w => D.χ i w * (Φ (D.data f i) w - g i w)) j := by
    intro j
    funext z
    simp only [Pi.sub_apply, patchOp, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [push_sub_apply]
    congr 1
    funext w
    ring
  have hterm : ∀ i j, eLpNorm (F.push p q i (fun w => D.χ i w * (Φ (D.data f i) w - g i w)) j)
      (3 / 2) (volume.restrict (F.coreSlice X j)) ≤ C i j * ENNReal.ofReal δ' := by
    intro i j
    have hm : Measurable fun w => Φ (D.data f i) w - g i w :=
      (hΦ.measurable _ (D.measurable_data hX (hf i))).sub (hN₀m _ (hgN i))
    refine (hCb i j _ hm).trans ?_
    gcongr
    exact (eLpNorm_mono_measure _
      (Measure.restrict_mono (D.tsupport_χ_subset_ball hR i) le_rfl)).trans (hg i)
  calc F.lpNormOn X (3 / 2) (D.patchOp p q Φ f - ∑ i, F.push p q i fun w => D.χ i w * g i w)
      ≤ ∑ j, ∑ i, C i j * ENNReal.ofReal δ' := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hdiff j]
        exact (eLpNorm_sum_le one_le_three_halves).trans
          (Finset.sum_le_sum fun i _ => hterm i j)
    _ = Ct * ENNReal.ofReal δ' := by simp only [hCt, Finset.sum_mul]
    _ ≤ ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_toReal hCtt, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hδ', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := Ct)]

/-! ### `P` and `Q` -/

/-- **`P : L¹ → L^{3/2}` is bounded.** -/
theorem exists_lpNormOn_P_le (hX : IsCompact X) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) (D.P f) ≤ C * F.lpNormOn X 1 f :=
  D.exists_lpNormOn_patchOp_le hX 0 0 planarL1Compact_cauchyTransform

/-- **`P : L¹ → L^{3/2}` is compact**: images of `L¹`-balls are totally bounded. -/
theorem exists_P_net (hX : IsCompact X) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ι → ℂ → ℂ), ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, F.lpNormOn X (3 / 2) (D.P f - g) ≤ ENNReal.ofReal δ :=
  D.exists_patchOp_net hX 0 0 planarL1Compact_cauchyTransform M hδ

/-- **`Q : L¹ → L^{3/2}` is bounded.** -/
theorem exists_lpNormOn_Q_le (hX : IsCompact X) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) (D.Q f) ≤ C * F.lpNormOn X 1 f :=
  D.exists_lpNormOn_patchOp_le hX 0 1 planarL1Compact_cauchyTransformConj

/-- **`Q : L¹ → L^{3/2}` is compact**: images of `L¹`-balls are totally bounded. -/
theorem exists_Q_net (hX : IsCompact X) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ι → ℂ → ℂ), ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, F.lpNormOn X (3 / 2) (D.Q f - g) ≤ ENNReal.ofReal δ :=
  D.exists_patchOp_net hX 0 1 planarL1Compact_cauchyTransformConj M hδ

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.planarL1Compact_cauchyTransform
#print axioms PLaplaceGenus.planarL1Compact_cauchyTransformConj
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_lpNormOn_patchOp_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_patchOp_net
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_lpNormOn_P_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_P_net
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_lpNormOn_Q_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_Q_net
