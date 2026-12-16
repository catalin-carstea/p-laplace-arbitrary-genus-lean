import DegeneratePhaseSurfaceLinear
import DegeneratePhaseRemainderAssembly
import SurfaceOscillationSurface

/-!
# Lemma 12, surface part: continuity in `k` on bounded annuli

For a phase `Φ` continuous on the core slices and data `f` measurable and bounded on the core
slices, put `E_k f = 1_{coreSlice} · phaseFactor Φ k · f` (`HolChartFamily.phaseMul`).

* `norm_phaseFactor_sub_le` : `|E_{k'} - E_k| ≤ 2 |k' - k| |Φ|`;
* `lpNormOn_phaseMul_sub_le` : `‖E_{k'} f - E_k f‖_r ≤ 2 |k' - k| M ‖f‖_r` for `|Φ| ≤ M`;
* `finNets_smul_image` : for a bounded operator `T₁ : L¹ → L^{3/2}` that is additive on bounded
  data, `k ↦ s k • T₁ (e k)` has finite nets on a compact parameter set when `s` is continuous and
  `k ↦ e k` is `L¹`-continuous there;
* `finNets_annulus_phaseMul` : **bounded parameter annuli have compact image**:
  `{δ^{-2} T₁ (E_k f) : t₀ ≤ |k| ≤ t₁}`, `δ = |k|^{-1/D}`, `t₀ > 0`, has finite nets in the
  chartwise `L^{3/2}` norm;
* `finNets_degenerate_phaseMul` : (precompact) of Lemma 12 for `u k = δ^{-2} T₁ (E_k f)` in the
  chartwise norm, with the annulus hypothesis discharged (the outer/inner split remains a
  hypothesis).
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Manifold Topology ComplexConjugate ENNReal

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

open DegeneratePhase

/-! ### The phase multiplication -/

variable (F X) in
/-- `E_k f` on the core slices, extended by zero. -/
def phaseMul (Φ : Y → ℂ) (k : ℂ) (f : ι → ℂ → ℂ) : ι → ℂ → ℂ := fun i =>
  (F.coreSlice X i).indicator fun z => F.phaseFactor Φ k i z * f i z

omit [Fintype ι] in
theorem norm_exp_sub_conj_sub_one_le (a : ℂ) : ‖cexp (a - conj a) - 1‖ ≤ 2 * ‖a‖ := by
  rw [Complex.sub_conj, mul_comm]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm a) zero_le_two

omit [Fintype ι] in
/-- **Lipschitz dependence of the phase factor on `k`.** -/
theorem norm_phaseFactor_sub_le (Φ : Y → ℂ) (k k' : ℂ) (i : ι) (z : ℂ) :
    ‖F.phaseFactor Φ k' i z - F.phaseFactor Φ k i z‖ ≤ 2 * ‖k' - k‖ * ‖F.phaseChart Φ i z‖ := by
  set w := F.phaseChart Φ i z
  have he : F.phaseFactor Φ k' i z =
      F.phaseFactor Φ k i z * cexp ((k' - k) * w - conj ((k' - k) * w)) := by
    simp only [phaseFactor, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_sub, w]
    ring
  rw [he, ← mul_sub_one, norm_mul, norm_phaseFactor, one_mul]
  refine (norm_exp_sub_conj_sub_one_le _).trans ?_
  rw [norm_mul, mul_assoc]

omit [Fintype ι] in
theorem measurable_phaseMul [T2Space Y] (hX : IsCompact X) {Φ : Y → ℂ}
    (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i)) (k : ℂ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, Measurable (f i)) (i : ι) : Measurable (F.phaseMul X Φ k f i) := by
  classical
  have hs := (F.isCompact_coreSlice hX i).measurableSet
  have h : F.phaseMul X Φ k f i =
      fun z => (F.coreSlice X i).piecewise (F.phaseFactor Φ k i) 0 z * f i z := by
    funext z
    by_cases hz : z ∈ F.coreSlice X i
    · simp [phaseMul, hz]
    · simp [phaseMul, hz]
  rw [h]
  exact ((continuousOn_phaseFactor (hΦ i) k).measurable_piecewise continuousOn_const hs).mul (hf i)

omit [Fintype ι] in
theorem norm_phaseMul_le (Φ : Y → ℂ) (k : ℂ) (f : ι → ℂ → ℂ) (i : ι) (z : ℂ) :
    ‖F.phaseMul X Φ k f i z‖ ≤ ‖f i z‖ := by
  by_cases hz : z ∈ F.coreSlice X i
  · simp [phaseMul, hz, norm_phaseFactor]
  · simp [phaseMul, hz]

omit [Fintype ι] in
theorem BddData.phaseMul [T2Space Y] (hX : IsCompact X) {Φ : Y → ℂ}
    (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i)) {f : ι → ℂ → ℂ}
    (hf : F.BddData X f) (k : ℂ) : F.BddData X (F.phaseMul X Φ k f) := by
  refine ⟨measurable_phaseMul hX hΦ k hf.1, fun i => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 i
  exact ⟨C, fun z hz => (norm_phaseMul_le Φ k f i z).trans (hC z hz)⟩

/-- **`L^r`-Lipschitz dependence of `E_k f` on `k`.** -/
theorem lpNormOn_phaseMul_sub_le [T2Space Y] (hX : IsCompact X) {Φ : Y → ℂ}
    (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i)) {M : ℝ}
    (hM : ∀ i, ∀ z ∈ F.coreSlice X i, ‖F.phaseChart Φ i z‖ ≤ M) {f : ι → ℂ → ℂ}
    (hf : ∀ i, Measurable (f i)) (r : ℝ≥0∞) (k k' : ℂ) :
    F.lpNormOn X r (F.phaseMul X Φ k' f - F.phaseMul X Φ k f) ≤
      ENNReal.ofReal (2 * ‖k' - k‖ * M) * F.lpNormOn X r f := by
  unfold lpNormOn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs := (F.isCompact_coreSlice hX i).measurableSet
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (((measurable_phaseMul hX hΦ k' hf i).sub (measurable_phaseMul hX hΦ k hf i)).aestronglyMeasurable)
    ((ae_restrict_iff' hs).2 (Eventually.of_forall fun z hz => ?_)) r
  simp only [Pi.sub_apply, phaseMul, indicator_of_mem hz, ← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_phaseFactor_sub_le Φ k k' i z).trans
    (mul_le_mul_of_nonneg_left (hM i z hz) (by positivity))) (norm_nonneg _)

/-! ### Continuity in `k` gives finite nets on compact parameter sets -/

theorem lpNormOn_smul_sub_le {T₁ : (ι → ℂ → ℂ) → (ι → ℂ → ℂ)} {C : ℝ≥0∞}
    (hT : ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) (T₁ f) ≤ C * F.lpNormOn X 1 f)
    (hsub : ∀ f g, F.BddData X f → F.BddData X g → T₁ (f - g) = T₁ f - T₁ g)
    {a b : ι → ℂ → ℂ} (ha : F.BddData X a) (hb : F.BddData X b) (s s' : ℂ) :
    F.lpNormOn X (3 / 2) (s' • T₁ a - s • T₁ b) ≤
      ‖s'‖ₑ * (C * F.lpNormOn X 1 (a - b)) + ‖s' - s‖ₑ * F.lpNormOn X (3 / 2) (T₁ b) := by
  have he : s' • T₁ a - s • T₁ b = s' • T₁ (a - b) + (s' - s) • T₁ b := by
    rw [hsub a b ha hb, smul_sub, sub_smul]
    abel
  rw [he]
  refine (lpNormOn_add_le one_le_three_halves _ _).trans ?_
  rw [lpNormOn_smul, lpNormOn_smul]
  gcongr
  exact hT _ fun i => (ha.1 i).sub (hb.1 i)

/-- **Finite nets on a compact parameter set** for `k ↦ s k • T₁ (e k)`. -/
theorem finNets_smul_image [T2Space Y] (hX : IsCompact X) {T₁ : (ι → ℂ → ℂ) → (ι → ℂ → ℂ)}
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) (T₁ f) ≤ C * F.lpNormOn X 1 f)
    (hsub : ∀ f g, F.BddData X f → F.BddData X g → T₁ (f - g) = T₁ f - T₁ g)
    {e : ℂ → ι → ℂ → ℂ} {s : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (he : ∀ k ∈ K, F.BddData X (e k))
    (hec : ∀ k ∈ K, Tendsto (fun k' => F.lpNormOn X 1 (e k' - e k)) (𝓝[K] k) (𝓝 0))
    (hs : ContinuousOn s K) :
    FinNets (F.lpNormOn X (3 / 2)) (fun _ => True) ((fun k => s k • T₁ (e k)) '' K) := by
  refine finNets_image_of_compact hK (fun _ _ => trivial) fun k hk ε hε => ?_
  have hN : F.lpNormOn X (3 / 2) (T₁ (e k)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hC ((he k hk).lpNormOn_ne_top hX 1))
      (hT _ (he k hk).1)
  have h1 : Tendsto (fun k' => ‖s k'‖ₑ * (C * F.lpNormOn X 1 (e k' - e k))) (𝓝[K] k)
      (𝓝 (‖s k‖ₑ * (C * 0))) :=
    ENNReal.Tendsto.mul (hs k hk).eNorm (Or.inr (by simp))
      (ENNReal.Tendsto.const_mul (hec k hk) (Or.inr hC)) (Or.inr eNorm_ne_top)
  have h2 : Tendsto (fun k' => ‖s k' - s k‖ₑ * F.lpNormOn X (3 / 2) (T₁ (e k))) (𝓝[K] k)
      (𝓝 (‖s k - s k‖ₑ * F.lpNormOn X (3 / 2) (T₁ (e k)))) :=
    ENNReal.Tendsto.mul_const ((hs k hk).sub tendsto_const_nhds).eNorm (Or.inr hN)
  have h3 := h1.add h2
  simp only [mul_zero, sub_self, eNorm_zero, zero_mul, add_zero] at h3
  filter_upwards [h3.eventually (Iic_mem_nhds (ENNReal.ofReal_pos.2 hε)), self_mem_nhdsWithin]
    with k' hk' hk'K
  exact (lpNormOn_smul_sub_le hT hsub (he k' hk'K) (he k hk) (s k) (s k')).trans hk'

/-- The normalization `δ^{-2} = (|k|^{-1/D})^{-2}` as a complex scalar. -/
def normalization (D : ℝ) (k : ℂ) : ℂ := (((‖k‖ ^ (-1 / D)) ^ (-2 : ℝ) : ℝ) : ℂ)

theorem continuousOn_normalization (D : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (normalization D) {k : ℂ | t₀ ≤ ‖k‖} := by
  have h1 : ContinuousOn (fun k : ℂ => ‖k‖ ^ (-1 / D)) {k : ℂ | t₀ ≤ ‖k‖} :=
    continuous_norm.continuousOn.rpow_const fun k hk =>
      Or.inl (ne_of_gt (ht₀.trans_le hk))
  have h2 : ContinuousOn (fun k : ℂ => (‖k‖ ^ (-1 / D)) ^ (-2 : ℝ)) {k : ℂ | t₀ ≤ ‖k‖} :=
    h1.rpow_const fun k hk =>
      Or.inl (ne_of_gt (Real.rpow_pos_of_pos (ht₀.trans_le hk) _))
  exact continuous_ofReal.comp_continuousOn h2

theorem isCompact_annulus (t₀ t₁ : ℝ) : IsCompact {k : ℂ | t₀ ≤ ‖k‖ ∧ ‖k‖ ≤ t₁} := by
  have : {k : ℂ | t₀ ≤ ‖k‖ ∧ ‖k‖ ≤ t₁} = closedBall 0 t₁ ∩ {k | t₀ ≤ ‖k‖} := by
    ext k
    simp [and_comm]
  rw [this]
  exact (isCompact_closedBall 0 t₁).inter_right (isClosed_le continuous_const continuous_norm)

/-- **Bounded parameter annuli have compact image**: for `T₁` bounded `L¹ → L^{3/2}` and additive
on bounded data, `Φ` continuous on the core slices and `f` measurable and bounded on the core
slices, `{δ^{-2} T₁ (E_k f) : t₀ ≤ |k| ≤ t₁}` has finite nets (`t₀ > 0`). -/
theorem finNets_annulus_phaseMul [T2Space Y] (hX : IsCompact X)
    {T₁ : (ι → ℂ → ℂ) → (ι → ℂ → ℂ)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) (T₁ f) ≤ C * F.lpNormOn X 1 f)
    (hsub : ∀ f g, F.BddData X f → F.BddData X g → T₁ (f - g) = T₁ f - T₁ g)
    {Φ : Y → ℂ} (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i))
    {f : ι → ℂ → ℂ} (hf : F.BddData X f) (D : ℝ) {t₀ : ℝ} (ht₀ : 0 < t₀) (t₁ : ℝ) :
    FinNets (F.lpNormOn X (3 / 2)) (fun _ => True)
      ((fun k => normalization D k • T₁ (F.phaseMul X Φ k f)) ''
        {k : ℂ | t₀ ≤ ‖k‖ ∧ ‖k‖ ≤ t₁}) := by
  have hb : ∀ i, ∃ M, ∀ z ∈ F.coreSlice X i, ‖F.phaseChart Φ i z‖ ≤ M := fun i =>
    (F.isCompact_coreSlice hX i).exists_bound_of_continuousOn (hΦ i)
  choose M hM using hb
  set M' := ∑ i, max (M i) 0
  have hM' : ∀ i, ∀ z ∈ F.coreSlice X i, ‖F.phaseChart Φ i z‖ ≤ M' := fun i z hz =>
    (hM i z hz).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (f := fun i => max (M i) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_univ i)))
  refine finNets_smul_image hX hC hT hsub (isCompact_annulus t₀ t₁)
    (fun k _ => hf.phaseMul hX hΦ k) (fun k _ => ?_)
    ((continuousOn_normalization D ht₀).mono fun k hk => hk.1)
  have hfin := hf.lpNormOn_ne_top hX 1
  have hlim : Tendsto (fun k' : ℂ => ENNReal.ofReal (2 * ‖k' - k‖ * M') * F.lpNormOn X 1 f)
      (𝓝 k) (𝓝 0) := by
    have h : Tendsto (fun k' : ℂ => ENNReal.ofReal (2 * ‖k' - k‖ * M')) (𝓝 k)
        (𝓝 (ENNReal.ofReal (2 * ‖k - k‖ * M'))) :=
      ENNReal.tendsto_ofReal (((continuous_id.sub continuous_const).norm.const_mul 2).mul
        continuous_const).continuousAt
    simp only [sub_self, norm_zero, mul_zero, zero_mul, ENNReal.ofReal_zero] at h
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hlim.mono_left nhdsWithin_le_nhds) (fun _ => bot_le)
    (fun k' => lpNormOn_phaseMul_sub_le hX hΦ hM' hf.1 1 k k')

/-- **(precompact) of Lemma 12 on the surface**, with the annulus hypothesis discharged: if for
every `A ≥ 1` and large `|k|`, `δ^{-2} T₁ (E_k f) = T₁ (h k) + b k` with measurable `h k` of `L¹`
norm `≤ c₀ A²` and `‖b k‖_{3/2} ≤ C' (δ^{1/3} A^{7/3-D} + A^{2-D})`, then
`{δ^{-2} T₁ (E_k f) : |k| ≥ t₀}` has finite nets in the chartwise `L^{3/2}` norm. -/
theorem finNets_degenerate_phaseMul [T2Space Y] (hX : IsCompact X)
    {T₁ : (ι → ℂ → ℂ) → (ι → ℂ → ℂ)} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hT : ∀ f : ι → ℂ → ℂ, (∀ i, Measurable (f i)) →
      F.lpNormOn X (3 / 2) (T₁ f) ≤ C * F.lpNormOn X 1 f)
    (hnet : ∀ (M : ℝ) {δ : ℝ}, 0 < δ → ∃ N : Finset (ι → ℂ → ℂ), ∀ f : ι → ℂ → ℂ,
      (∀ i, Measurable (f i)) → F.lpNormOn X 1 f ≤ ENNReal.ofReal M →
        ∃ g ∈ N, F.lpNormOn X (3 / 2) (T₁ f - g) ≤ ENNReal.ofReal δ)
    (hsub : ∀ f g, F.BddData X f → F.BddData X g → T₁ (f - g) = T₁ f - T₁ g)
    {Φ : Y → ℂ} (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i))
    {f : ι → ℂ → ℂ} (hf : F.BddData X f) {C' D t₀ c₀ : ℝ} (hD : 2 < D) (ht₀ : 0 < t₀)
    (hsplit : ∀ A : ℝ, 1 ≤ A → ∃ tA : ℝ, ∃ h b : ℂ → ι → ℂ → ℂ,
      ∀ k : ℂ, max tA t₀ ≤ ‖k‖ →
        normalization D k • T₁ (F.phaseMul X Φ k f) = T₁ (h k) + b k ∧
        (∀ i, Measurable (h k i)) ∧
        F.lpNormOn X 1 (h k) ≤ ENNReal.ofReal (c₀ * A ^ 2) ∧
        F.lpNormOn X (3 / 2) (b k) ≤ ENNReal.ofReal
          (C' * ((‖k‖ ^ (-1 / D)) ^ (1 / 3 : ℝ) * A ^ (7 / 3 - D) + A ^ (2 - D)))) :
    FinNets (F.lpNormOn X (3 / 2)) (fun _ => True)
      ((fun k => normalization D k • T₁ (F.phaseMul X Φ k f)) '' {k : ℂ | t₀ ≤ ‖k‖}) := by
  refine finNets_of_degenerate_split (fun a b _ _ => lpNormOn_add_le one_le_three_halves a b)
    (fun _ _ _ _ => trivial) (C := C') hD (fun A hA => ?_)
    (finNets_annulus_phaseMul hX hC hT hsub hΦ hf D ht₀)
  obtain ⟨tA, h, b, hhb⟩ := hsplit A hA
  refine ⟨tA, fun k => T₁ (h k), b, fun k hk => ?_, ?_⟩
  · obtain ⟨hu, -, -, hb⟩ := hhb k hk
    exact ⟨hu, trivial, trivial, hb⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := hnet (c₀ * A ^ 2) hε
    refine ⟨N, fun _ _ => trivial, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hN (h k) (hhb k hk).2.1 (hhb k hk).2.2.1

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.norm_phaseFactor_sub_le
#print axioms PLaplaceGenus.HolChartFamily.lpNormOn_phaseMul_sub_le
#print axioms PLaplaceGenus.HolChartFamily.finNets_smul_image
#print axioms PLaplaceGenus.HolChartFamily.finNets_annulus_phaseMul
#print axioms PLaplaceGenus.HolChartFamily.finNets_degenerate_phaseMul
