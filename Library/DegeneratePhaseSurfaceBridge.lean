import DegeneratePhaseSurfaceAnnulus
import ExponentialSolutionsFixed

/-!
# Lemma 12, surface part: the norm bridge and the interior conclusion

On the slice space `V = F.SliceSpace X` (continuous families on the core slices), use the chartwise
integral seminorms `n_p u = lpNormOn X p (sliceExt u)`.

* `lpNormOn_congr` : the chartwise norms only see the core slices.
* `lpNormOn_one_le` : `‖a‖_1 ≤ V ‖a‖_{3/2}` (finite area).
* `FiniteRankCorrection.exists_lpNormOn_Sop_le`, `FiniteRankCorrectionDel.exists_lpNormOn_Sop_le` :
  the operators `S`, `T` on continuous data satisfy `n_{3/2} (R u) ≤ C n_1 u`.
* `lpNormOn_sliceExt_mulPhase_le` : `n_p (E_k u) ≤ n_p u`.
* `DegeneratePhase.eventually_uniform_of_nets` : abstract principle — pointwise decay, a uniform
  bound and linearity give uniform decay on sets with finite nets.
* `FiniteRankCorrection.eventually_uniform_lpNormOn_Sop_mulPhase_neg` : **the norm bridge** —
  `n_1 (S (E_k⁻¹ u)) → 0` uniformly on every set with finite `n_{3/2}`-nets (Lemma 5 with input
  in `L^{3/2}` and output in `L¹`).
* `eventually_lpNormOn_expKernel_le` : `n_1 (K_k v) ≤ (1/4) n_1 v` for `|k|` large (the
  `L¹` operator bound of `K_k = S ∘ E_k⁻¹ ∘ T ∘ E_k ∘ (q ·)`).
* `tendsto_lpNormOn_remainder_div_sq` : **interior conclusion of Lemma 12** — for the fixed
  points `r_k = K_k (a + r_k)` of Lemma 6, if `{δ^{-2} T (E_k (q a)) : |k| ≥ t₀}` has finite
  `n_{3/2}`-nets (the statement (precompact)), then `n_1 (r_k) / δ² → 0`.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology
open scoped Manifold Topology ComplexConjugate ENNReal ContDiff

noncomputable section

namespace PLaplaceGenus

namespace DegeneratePhase

variable {V : Type*} [AddCommGroup V]

theorem FinNets.mono_nrm {nrm nrm' : V → ℝ≥0∞} {P : V → Prop} {S : Set V}
    (h : FinNets nrm P S) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hle : ∀ x, nrm' x ≤ c * nrm x) :
    FinNets nrm' P S := by
  intro ε hε
  obtain ⟨N, hN, hS⟩ := h (ε / (c.toReal + 1)) (by positivity)
  refine ⟨N, hN, fun x hx => ?_⟩
  obtain ⟨g, hg, hxg⟩ := hS x hx
  refine ⟨g, hg, (hle _).trans ?_⟩
  calc c * nrm (x - g) ≤ ENNReal.ofReal c.toReal * ENNReal.ofReal (ε / (c.toReal + 1)) := by
        rw [ENNReal.ofReal_toReal hc]
        gcongr
    _ = ENNReal.ofReal (c.toReal * (ε / (c.toReal + 1))) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := c)]

/-- **Pulling nets back along an additive map**: if the image `e '' S` is covered by finite
`ε`-nets of arbitrary elements of `W`, then `S` has finite nets for `nrm ∘ e` (nets inside `S`). -/
theorem finNets_comp_of_nets {W : Type*} [AddCommGroup W] (e : V → W)
    (he : ∀ x y, e (x - y) = e x - e y) (nrm : W → ℝ≥0∞)
    (htri : ∀ a b, nrm (a + b) ≤ nrm a + nrm b) (hneg : ∀ a, nrm (-a) = nrm a) {S : Set V}
    (hS : ∀ ε : ℝ, 0 < ε → ∃ N : Finset W, ∀ x ∈ S, ∃ g ∈ N, nrm (e x - g) ≤ ENNReal.ofReal ε) :
    FinNets (fun x => nrm (e x)) (fun _ => True) S := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := hS (ε / 2) (half_pos hε)
  let pick : W → V := fun g =>
    if h : ∃ x ∈ S, nrm (e x - g) ≤ ENNReal.ofReal (ε / 2) then h.choose else 0
  refine ⟨N.image pick, fun _ _ => trivial, fun x hx => ?_⟩
  obtain ⟨g, hg, hxg⟩ := hN x hx
  have hex : ∃ x ∈ S, nrm (e x - g) ≤ ENNReal.ofReal (ε / 2) := ⟨x, hx, hxg⟩
  have hpick : pick g = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨-, hx'g⟩ := hex.choose_spec
  refine ⟨pick g, Finset.mem_image_of_mem _ hg, ?_⟩
  show nrm (e (x - pick g)) ≤ _
  rw [hpick, he]
  have hsplit : e x - e hex.choose = (e x - g) + -(e hex.choose - g) := by abel
  rw [hsplit]
  refine (htri _ _).trans ?_
  rw [hneg]
  calc nrm (e x - g) + nrm (e hex.choose - g) ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add hxg hx'g
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **Uniform decay on sets with finite nets.** Let `A k` be additive maps with a uniform bound
`n_out (A k x) ≤ C n_in x`, decaying pointwise (`n_out (A k g) → 0` for every `g`). Then
`n_out (A k u) → 0` uniformly for `u` in any set with finite `n_in`-nets. -/
theorem eventually_uniform_of_nets {W κ : Type*} [AddCommGroup W] {l : Filter κ}
    (A : κ → V →+ W) {nin : V → ℝ≥0∞} {nout : W → ℝ≥0∞}
    (htri : ∀ a b, nout (a + b) ≤ nout a + nout b) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hbd : ∀ k x, nout (A k x) ≤ C * nin x)
    (hpt : ∀ g, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, nout (A k g) ≤ ENNReal.ofReal ε)
    {P : V → Prop} {U : Set V} (hU : FinNets nin P U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ u ∈ U, nout (A k u) ≤ ENNReal.ofReal ε := by
  set η : ℝ := ε / 2 / (C.toReal + 1)
  have hη : 0 < η := by positivity
  obtain ⟨N, -, hN⟩ := hU η hη
  filter_upwards [(Finset.eventually_all N).2 fun g _ => hpt g (ε / 2) (half_pos hε)] with k hk
    u hu
  obtain ⟨g, hg, hug⟩ := hN u hu
  have hsplit : A k u = A k g + A k (u - g) := by rw [map_sub, add_sub_cancel]
  rw [hsplit]
  refine (htri _ _).trans ?_
  have h2 : nout (A k (u - g)) ≤ ENNReal.ofReal (ε / 2) := by
    refine (hbd k _).trans ?_
    calc C * nin (u - g) ≤ ENNReal.ofReal C.toReal * ENNReal.ofReal η := by
          rw [ENNReal.ofReal_toReal hC]
          gcongr
      _ = ENNReal.ofReal (C.toReal * η) := (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
      _ ≤ ENNReal.ofReal (ε / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [η]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [ENNReal.toReal_nonneg (a := C)]
  calc nout (A k g) + nout (A k (u - g)) ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        add_le_add (hk g hg) h2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end DegeneratePhase

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

open DegeneratePhase

/-! ### Elementary facts on the chartwise norms -/

theorem lpNormOn_congr [T2Space Y] (hX : IsCompact X) (r : ℝ≥0∞) {a b : ι → ℂ → ℂ}
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, a i z = b i z) : F.lpNormOn X r a = F.lpNormOn X r b := by
  unfold lpNormOn
  refine Finset.sum_congr rfl fun i _ => eLpNorm_congr_ae ?_
  exact ae_restrict_of_forall_mem (F.isCompact_coreSlice hX i).measurableSet (h i)

theorem lpNormOn_neg (r : ℝ≥0∞) (a : ι → ℂ → ℂ) : F.lpNormOn X r (-a) = F.lpNormOn X r a := by
  rw [show -a = (-1 : ℂ) • a by simp, lpNormOn_smul]
  simp

variable (F X) in
/-- The finite-area constant comparing `L¹` and `L^{3/2}`. -/
def volConst : ℝ≥0∞ := ∑ i, volume (F.coreSlice X i) ^ (1 - 1 / (3 / 2 : ℝ≥0∞).toReal)

theorem volConst_ne_top [T2Space Y] (hX : IsCompact X) : F.volConst X ≠ ⊤ := by
  refine ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg ?_
    (F.isCompact_coreSlice hX i).measure_ne_top
  have : (3 / 2 : ℝ≥0∞).toReal = 3 / 2 := by norm_num
  rw [this]
  norm_num

/-- **`L¹ ≤ V · L^{3/2}`** on the core slices. -/
theorem lpNormOn_one_le (a : ι → ℂ → ℂ) :
    F.lpNormOn X 1 a ≤ F.volConst X * F.lpNormOn X (3 / 2) a := by
  unfold lpNormOn volConst
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := a i)
    (μ := volume.restrict (F.coreSlice X i)) one_le_three_halves one_pos
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h
  refine h.trans ?_
  rw [mul_comm]
  gcongr
  exact Finset.single_le_sum (f := fun j => volume (F.coreSlice X j) ^
    (1 - 1 / (3 / 2 : ℝ≥0∞).toReal)) (fun _ _ => bot_le) (Finset.mem_univ i)

theorem lpNormOn_sliceExt_ne_top [T2Space Y] (hX : IsCompact X) (r : ℝ≥0∞) (w : F.SliceSpace X) :
    F.lpNormOn X r (sliceExt w) ≠ ⊤ :=
  lpNormOn_ne_top_of_continuousOn hX r (continuousOn_sliceExt w)

theorem lpNormOn_sliceExt_add_le (r : ℝ≥0∞) (hr : 1 ≤ r) (u v : F.SliceSpace X) :
    F.lpNormOn X r (sliceExt (u + v)) ≤ F.lpNormOn X r (sliceExt u) + F.lpNormOn X r (sliceExt v) := by
  rw [sliceExt_add]
  exact lpNormOn_add_le hr _ _

theorem lpNormOn_sliceExt_smul (r : ℝ≥0∞) (c : ℂ) (u : F.SliceSpace X) :
    F.lpNormOn X r (sliceExt (c • u)) = ‖c‖ₑ * F.lpNormOn X r (sliceExt u) := by
  rw [sliceExt_smul, lpNormOn_smul]

omit [Fintype ι] in
theorem sliceRestr_sliceExt [T2Space Y] (hX : IsCompact X) (w : F.SliceSpace X) :
    sliceRestr hX (sliceExt w) (continuousOn_sliceExt w) = w := by
  funext j
  ext z
  rw [sliceRestr_apply, sliceExt_of_mem _ z.2]

/-- Multiplication by the unimodular `E_k` does not increase the chartwise norms. -/
theorem lpNormOn_sliceExt_mulPhase_le [T2Space Y] (hX : IsCompact X) {Φ : Y → ℂ}
    (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i)) (k : ℂ) (w : F.SliceSpace X)
    (r : ℝ≥0∞) :
    F.lpNormOn X r (sliceExt (F.mulPhase hX Φ k w)) ≤ F.lpNormOn X r (sliceExt w) := by
  unfold lpNormOn
  refine Finset.sum_le_sum fun i _ => eLpNorm_mono_ae
    (measurable_sliceExt hX _ i).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem (F.isCompact_coreSlice hX i).measurableSet fun z hz => ?_
  rw [sliceExt_of_mem _ hz, sliceExt_of_mem _ hz, mulPhase_apply, phaseSlice_apply hX hΦ, norm_mul,
    norm_phaseFactor, one_mul]

/-- Multiplication by a slice-space element `q`. -/
theorem lpNormOn_sliceExt_mul_le [T2Space Y] (hX : IsCompact X) (q w : F.SliceSpace X)
    (r : ℝ≥0∞) :
    F.lpNormOn X r (sliceExt (q * w)) ≤ ENNReal.ofReal ‖q‖ * F.lpNormOn X r (sliceExt w) := by
  unfold lpNormOn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (measurable_sliceExt hX _ i).aestronglyMeasurable ?_ r
  refine ae_restrict_of_forall_mem (F.isCompact_coreSlice hX i).measurableSet fun z hz => ?_
  rw [sliceExt_of_mem _ hz, sliceExt_of_mem _ hz, Pi.mul_apply, mul_apply,
    norm_mul]
  exact mul_le_mul_of_nonneg_right (((q i).norm_coe_le_norm _).trans (norm_le_pi_norm q i))
    (norm_nonneg _)

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

namespace FiniteRankCorrection

variable {D : F.ParametrixData X} (R : D.FiniteRankCorrection)

theorem sliceExt_Sop_eq (hX : IsCompact X) (w : F.SliceSpace X) {i : ι} {z : ℂ}
    (hz : z ∈ F.coreSlice X i) : sliceExt (R.Sop hX w) i z = R.S1 hX (sliceExt w) i z := by
  rw [sliceExt_of_mem _ hz, ← R.S_eq_S1 hX (continuousOn_sliceExt w)]
  conv_lhs => rw [← sliceRestr_sliceExt hX w]
  rw [R.Sop_sliceRestr hX]
  rfl

/-- **`S : L¹ → L^{3/2}`** on continuous data, in the slice-space form. -/
theorem exists_lpNormOn_Sop_le (hX : IsCompact X) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : F.SliceSpace X,
      F.lpNormOn X (3 / 2) (sliceExt (R.Sop hX w)) ≤ C * F.lpNormOn X 1 (sliceExt w) := by
  obtain ⟨C, hC, h⟩ := R.exists_lpNormOn_S1_le hX
  refine ⟨C, hC, fun w => ?_⟩
  rw [lpNormOn_congr hX _ fun i z hz => R.sliceExt_Sop_eq hX w hz]
  exact h _ (measurable_sliceExt hX w)

end FiniteRankCorrection

namespace FiniteRankCorrectionDel

variable {D : F.ParametrixData X} (R : D.FiniteRankCorrectionDel)

theorem sliceExt_Sop_eq (hX : IsCompact X) (w : F.SliceSpace X) {i : ι} {z : ℂ}
    (hz : z ∈ F.coreSlice X i) : sliceExt (R.Sop hX w) i z = R.S1 hX (sliceExt w) i z := by
  rw [sliceExt_of_mem _ hz, ← R.S_eq_S1 hX (continuousOn_sliceExt w)]
  conv_lhs => rw [← sliceRestr_sliceExt hX w]
  rw [R.Sop_sliceRestr hX]
  rfl

theorem exists_lpNormOn_Sop_le (hX : IsCompact X) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : F.SliceSpace X,
      F.lpNormOn X (3 / 2) (sliceExt (R.Sop hX w)) ≤ C * F.lpNormOn X 1 (sliceExt w) := by
  obtain ⟨C, hC, h⟩ := R.exists_lpNormOn_S1_le hX
  refine ⟨C, hC, fun w => ?_⟩
  rw [lpNormOn_congr hX _ fun i z hz => R.sliceExt_Sop_eq hX w hz]
  exact h _ (measurable_sliceExt hX w)

/-- **`T : L¹ → L^{3/2}` is compact** on continuous data, in the slice-space form. -/
theorem exists_Sop_net (hX : IsCompact X) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ι → ℂ → ℂ), ∀ w : F.SliceSpace X, F.lpNormOn X 1 (sliceExt w) ≤ ENNReal.ofReal M →
      ∃ g ∈ N, F.lpNormOn X (3 / 2) (sliceExt (R.Sop hX w) - g) ≤ ENNReal.ofReal δ := by
  obtain ⟨N, hN⟩ := R.exists_S1_net hX M hδ
  refine ⟨N, fun w hw => ?_⟩
  obtain ⟨g, hg, h⟩ := hN _ (measurable_sliceExt hX w) hw
  refine ⟨g, hg, ?_⟩
  rw [lpNormOn_congr hX _ (b := R.S1 hX (sliceExt w) - g) fun i z hz => by
    simp only [Pi.sub_apply, R.sliceExt_Sop_eq hX w hz]]
  exact h

end FiniteRankCorrectionDel

/-! ### The norm bridge: Lemma 5 with input in `L^{3/2}` and output in `L¹` -/

namespace FiniteRankCorrection

variable {D : F.ParametrixData X} (R : D.FiniteRankCorrection) {Φ : Y → ℂ}

/-- Pointwise: `n_1 (S (E_k⁻¹ g)) → 0` for every fixed `g` (from the sup-norm statement). -/
theorem eventually_lpNormOn_Sop_mulPhase_neg (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (g : F.SliceSpace X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cobounded ℂ,
      F.lpNormOn X 1 (sliceExt (R.Sop hX (F.mulPhase hX Φ (-k) g))) ≤ ENNReal.ofReal ε := by
  set V1 := ∑ i, volume (F.coreSlice X i) ^ (1 : ℝ≥0∞).toReal⁻¹
  have hV : V1 ≠ ⊤ := sliceVol_ne_top hX 1
  have ht := (R.tendsto_Sop_mulPhase_neg hX hΦ g).norm
  rw [norm_zero] at ht
  have hpos : 0 < ε / (V1.toReal + 1) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hpos)] with k hk
  refine (lpNormOn_sliceExt_le hX 1 _).trans ?_
  calc V1 * ENNReal.ofReal ‖R.Sop hX (F.mulPhase hX Φ (-k) g)‖
      ≤ ENNReal.ofReal V1.toReal * ENNReal.ofReal (ε / (V1.toReal + 1)) := by
        rw [ENNReal.ofReal_toReal hV]
        gcongr
    _ = ENNReal.ofReal (V1.toReal * (ε / (V1.toReal + 1))) :=
        (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := V1)]

/-- **The norm bridge (Lemma 5, `L^{3/2} → L¹` form, uniform version).** `n_1 (S (E_k⁻¹ u)) → 0`
uniformly for `u` in any set of the slice space with finite `n_{3/2}`-nets. -/
theorem eventually_uniform_lpNormOn_Sop_mulPhase_neg (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) {P : F.SliceSpace X → Prop} {U : Set (F.SliceSpace X)}
    (hU : FinNets (fun u => F.lpNormOn X (3 / 2) (sliceExt u)) P U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cobounded ℂ, ∀ u ∈ U,
      F.lpNormOn X 1 (sliceExt (R.Sop hX (F.mulPhase hX Φ (-k) u))) ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, hS⟩ := R.exists_lpNormOn_Sop_le hX
  exact eventually_uniform_of_nets (l := cobounded ℂ)
    (fun k => ((R.Sop hX).comp (F.mulPhase hX Φ (-k))).toLinearMap.toAddMonoidHom)
    (nin := fun u => F.lpNormOn X 1 (sliceExt u)) (nout := fun u => F.lpNormOn X 1 (sliceExt u))
    (fun a b => lpNormOn_sliceExt_add_le 1 le_rfl a b) (C := F.volConst X * C)
    (ENNReal.mul_ne_top (volConst_ne_top hX) hC) (fun k x => by
      change F.lpNormOn X 1 (sliceExt (R.Sop hX (F.mulPhase hX Φ (-k) x))) ≤ _
      calc F.lpNormOn X 1 (sliceExt (R.Sop hX (F.mulPhase hX Φ (-k) x)))
          ≤ F.volConst X * F.lpNormOn X (3 / 2) (sliceExt (R.Sop hX (F.mulPhase hX Φ (-k) x))) :=
            lpNormOn_one_le _
        _ ≤ F.volConst X * (C * F.lpNormOn X 1 (sliceExt (F.mulPhase hX Φ (-k) x))) := by
            gcongr
            exact hS _
        _ ≤ F.volConst X * (C * F.lpNormOn X 1 (sliceExt x)) := by
            gcongr
            exact lpNormOn_sliceExt_mulPhase_le hX hΦ.continuousOn _ _ _
        _ = F.volConst X * C * F.lpNormOn X 1 (sliceExt x) := (mul_assoc _ _ _).symm)
    (fun g _ hε' => R.eventually_lpNormOn_Sop_mulPhase_neg hX hΦ g hε')
    (hU.mono_nrm (volConst_ne_top hX) fun x => lpNormOn_one_le _) hε

end FiniteRankCorrection

/-! ### The `L¹` operator bound of `K_k` and the interior conclusion -/

variable {D D' : F.ParametrixData X} {Φ : Y → ℂ}

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem toReal_lpNormOn_sliceExt_add_le (hX : IsCompact X) (r : ℝ≥0∞) (hr : 1 ≤ r)
    (u v : F.SliceSpace X) :
    (F.lpNormOn X r (sliceExt (u + v))).toReal ≤
      (F.lpNormOn X r (sliceExt u)).toReal + (F.lpNormOn X r (sliceExt v)).toReal := by
  rw [← ENNReal.toReal_add (lpNormOn_sliceExt_ne_top hX r u) (lpNormOn_sliceExt_ne_top hX r v)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨lpNormOn_sliceExt_ne_top hX r u,
    lpNormOn_sliceExt_ne_top hX r v⟩) (lpNormOn_sliceExt_add_le r hr u v)

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem toReal_lpNormOn_sliceExt_smul (r : ℝ≥0∞) (c : ℂ) (u : F.SliceSpace X) :
    (F.lpNormOn X r (sliceExt (c • u))).toReal = ‖c‖ * (F.lpNormOn X r (sliceExt u)).toReal := by
  rw [lpNormOn_sliceExt_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- **The `L¹` operator norm of `K_k = S ∘ E_k⁻¹ ∘ T ∘ E_k ∘ (q ·)` tends to zero**: for every
`ε > 0`, eventually `n_1 (K_k v) ≤ ε n_1 v` for all `v`. -/
theorem eventually_lpNormOn_expKernel_le (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel) (q : F.SliceSpace X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cobounded ℂ, ∀ v : F.SliceSpace X,
      (F.lpNormOn X 1 (sliceExt (expKernel hX Φ RS RT q k v))).toReal ≤
        ε * (F.lpNormOn X 1 (sliceExt v)).toReal := by
  set W : Set (F.SliceSpace X) := {u | ∃ k : ℂ, ∃ v : F.SliceSpace X,
    F.lpNormOn X 1 (sliceExt v) ≤ 1 ∧ u = RT.Sop hX (F.mulPhase hX Φ k (q * v))}
  have hW : FinNets (fun u => F.lpNormOn X (3 / 2) (sliceExt u)) (fun _ => True) W := by
    refine finNets_comp_of_nets sliceExt sliceExt_sub (F.lpNormOn X (3 / 2))
      (fun a b => lpNormOn_add_le one_le_three_halves a b) (lpNormOn_neg _) fun δ hδ => ?_
    obtain ⟨N, hN⟩ := RT.exists_Sop_net hX ‖q‖ hδ
    refine ⟨N, ?_⟩
    rintro _ ⟨k, v, hv, rfl⟩
    refine hN _ ?_
    calc F.lpNormOn X 1 (sliceExt (F.mulPhase hX Φ k (q * v)))
        ≤ F.lpNormOn X 1 (sliceExt (q * v)) := lpNormOn_sliceExt_mulPhase_le hX hΦ.continuousOn _ _ _
      _ ≤ ENNReal.ofReal ‖q‖ * F.lpNormOn X 1 (sliceExt v) := lpNormOn_sliceExt_mul_le hX q v 1
      _ ≤ ENNReal.ofReal ‖q‖ * 1 := by gcongr
      _ = ENNReal.ofReal ‖q‖ := mul_one _
  filter_upwards [RS.eventually_uniform_lpNormOn_Sop_mulPhase_neg hX hΦ hW hε] with k hk v
  set m := (F.lpNormOn X 1 (sliceExt v)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have key : ∀ η : ℝ, 0 < η →
      (F.lpNormOn X 1 (sliceExt (expKernel hX Φ RS RT q k v))).toReal ≤ ε * (m + η) := by
    intro η hη
    set c : ℝ := (m + η)⁻¹
    have hc : 0 < c := inv_pos.2 (by linarith)
    set v' : F.SliceSpace X := (c : ℂ) • v
    have hv' : F.lpNormOn X 1 (sliceExt v') ≤ 1 := by
      have h1 : (F.lpNormOn X 1 (sliceExt v')).toReal ≤ 1 := by
        rw [toReal_lpNormOn_sliceExt_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, ← hm]
        rw [show c * m = m / (m + η) by simp [c, div_eq_inv_mul]]
        rw [div_le_one (by linarith)]
        linarith
      rw [← ENNReal.ofReal_toReal (lpNormOn_sliceExt_ne_top hX 1 v'), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal h1
    have hmem : RT.Sop hX (F.mulPhase hX Φ k (q * v')) ∈ W := ⟨k, v', hv', rfl⟩
    have h2 := hk _ hmem
    have he : RS.Sop hX (F.mulPhase hX Φ (-k) (RT.Sop hX (F.mulPhase hX Φ k (q * v')))) =
        (c : ℂ) • expKernel hX Φ RS RT q k v := by
      rw [← map_smul]
      rfl
    rw [he] at h2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [toReal_lpNormOn_sliceExt_smul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      ENNReal.toReal_ofReal hε.le] at h3
    have hpos : 0 < m + η := by linarith
    rw [show c = (m + η)⁻¹ from rfl, inv_mul_le_iff₀ hpos] at h3
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  have := key (η / ε) (by positivity)
  rw [mul_add, mul_div_cancel₀ _ hε.ne'] at this
  exact this

/-- **Interior conclusion of Lemma 12**: `‖r_k‖_{L¹(X)} = o(δ²)` (chartwise `L¹` norm on the core
slices), uniformly in the direction of `k`, for the fixed points `r_k = K_k (a + r_k)` of Lemma 6
(`exists_expKernel_fixedPoint`), `δ = |k|^{-1/D}`, provided the statement (precompact):
`{δ^{-2} T (E_k (q a)) : |k| ≥ t₀}` has finite nets in the chartwise `L^{3/2}` norm. -/
theorem tendsto_lpNormOn_remainder_div_sq (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel) (q a : F.SliceSpace X)
    {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {D t₀ : ℝ}
    (hU : FinNets (fun u => F.lpNormOn X (3 / 2) (sliceExt u)) (fun _ => True)
      ((fun k : ℂ => normalization D k • RT.Sop hX (F.mulPhase hX Φ k (q * a))) ''
        {k : ℂ | t₀ ≤ ‖k‖})) :
    Tendsto (fun k : ℂ => (F.lpNormOn X 1 (sliceExt (r k))).toReal / (‖k‖ ^ (-1 / D)) ^ 2)
      (cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfar : ∀ᶠ k : ℂ in cobounded ℂ, max t₀ 1 ≤ ‖k‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hr, eventually_lpNormOn_expKernel_le hX hΦ RS RT q (ε := 1 / 2) (by norm_num),
    RS.eventually_uniform_lpNormOn_Sop_mulPhase_neg hX hΦ hU (ε := ε / 4) (by positivity), hfar]
    with k hrk hK hunif hk
  have hk0 : 0 < ‖k‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hk)
  set δ : ℝ := ‖k‖ ^ (-1 / D)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hk0 _
  have hδ2 : 0 < δ ^ 2 := by positivity
  set N : F.SliceSpace X → ℝ := fun w => (F.lpNormOn X 1 (sliceExt w)).toReal
  set u := normalization D k • RT.Sop hX (F.mulPhase hX Φ k (q * a))
  have hu : u ∈ (fun k : ℂ => normalization D k • RT.Sop hX (F.mulPhase hX Φ k (q * a))) ''
      {k : ℂ | t₀ ≤ ‖k‖} := ⟨k, (le_max_left _ _).trans hk, rfl⟩
  have hnorm : ((δ ^ 2 : ℝ) : ℂ) * normalization D k = 1 := by
    simp only [normalization]
    rw [← Complex.ofReal_mul, Real.rpow_neg hδ.le, Real.rpow_two, mul_inv_cancel₀ hδ2.ne',
      Complex.ofReal_one]
  have hKa : expKernel hX Φ RS RT q k a =
      ((δ ^ 2 : ℝ) : ℂ) • RS.Sop hX (F.mulPhase hX Φ (-k) u) := by
    rw [← map_smul, ← map_smul, smul_smul, hnorm, one_smul]
    rfl
  have hNKa : N (expKernel hX Φ RS RT q k a) ≤ δ ^ 2 * (ε / 4) := by
    simp only [N]
    rw [hKa, toReal_lpNormOn_sliceExt_smul, Complex.norm_real, Real.norm_of_nonneg hδ2.le]
    refine mul_le_mul_of_nonneg_left ?_ hδ2.le
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hunif u hu)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hNr : N (r k) ≤ N (expKernel hX Φ RS RT q k a) + 1 / 2 * N (r k) := by
    calc N (r k) = N (expKernel hX Φ RS RT q k a + expKernel hX Φ RS RT q k (r k)) := by
          simp only [N]
          rw [← map_add, ← hrk]
      _ ≤ N (expKernel hX Φ RS RT q k a) + N (expKernel hX Φ RS RT q k (r k)) :=
          toReal_lpNormOn_sliceExt_add_le hX 1 le_rfl _ _
      _ ≤ N (expKernel hX Φ RS RT q k a) + 1 / 2 * N (r k) := by
          gcongr
          exact hK (r k)
  have hN0 : 0 ≤ N (r k) := ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hδ2]
  nlinarith

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.DegeneratePhase.finNets_comp_of_nets
#print axioms PLaplaceGenus.DegeneratePhase.eventually_uniform_of_nets
#print axioms PLaplaceGenus.HolChartFamily.lpNormOn_one_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.exists_lpNormOn_Sop_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.exists_Sop_net
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.eventually_uniform_lpNormOn_Sop_mulPhase_neg
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.eventually_lpNormOn_expKernel_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_lpNormOn_remainder_div_sq
