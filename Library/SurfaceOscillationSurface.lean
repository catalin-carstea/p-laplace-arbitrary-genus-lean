import SurfaceOscillationPlanar
import CauchyOperatorCompact
import ExponentialSolutionsCoreCompact

/-!
# Oscillation on the surface: the phase `E_k = exp (kΦ - conj (kΦ))` (Lemma "Oscillation and
compactness")

Let `F` be a finite holomorphic chart family of the Riemann surface `Y`, `X ⊆ Y` compact and
`Φ : Y → ℂ`.

* `HolChartFamily.phaseChart F Φ i = Φ ∘ (chart i).symm`, and the unimodular factor
  `HolChartFamily.phaseFactor F Φ k i = exp (k Φ_i - conj (k Φ_i))`, with
  `phaseFactor_neg : E_{-k} = E_k⁻¹`.
* `HolChartFamily.IsOscillatingPhase F X Φ` : `Φ_i` is holomorphic on the target of chart `i` and
  its critical set in the core slice `coreSlice X i` is Lebesgue-null (for a nonconstant
  holomorphic `Φ` the critical set is discrete, hence countable, hence null:
  `IsOscillatingPhase.of_countable`).
* **Part 1** `tendsto_sum_integral_phaseFactor` (and `_neg`) :
  `∑ i, ∫_{coreSlice X i} E_k^{±1} f_i → 0` as `k → ∞` in `cobounded ℂ`, for families integrable on
  the core slices.
* The multiplication operator `mulPhase F hX Φ k : SliceSpace F X →L[ℂ] SliceSpace F X` by `E_k`
  on the core slices, of norm at most `1`.
* Abstract tools: `UnifNull` (uniform convergence to zero on a set), the bound for pushed chart
  coefficients `exists_bound_push`, the resolvent identity `tendsto_comp_resolvent`,
  the uniformity on compacts `eventually_uniform_comp_mulPhase`, and the norm convergence
  `tendsto_opNorm_comp_compact` used for Lemma "Existence and differentiated leading term".
-/

open Set Filter Function Complex MeasureTheory Metric Bornology
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-! ### Uniform convergence to zero -/

/-- `a k → 0` uniformly on `s` along `l`. -/
def UnifNull {κ α : Type*} (l : Filter κ) (a : κ → α → ℂ) (s : Set α) : Prop :=
  ∀ ε > 0, ∀ᶠ k in l, ∀ x ∈ s, ‖a k x‖ ≤ ε

namespace UnifNull

variable {κ α : Type*} {l : Filter κ} {s : Set α}

theorem of_norm_le {a b : κ → α → ℂ} (hb : UnifNull l b s) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ∀ x ∈ s, ‖a k x‖ ≤ C * ‖b k x‖) : UnifNull l a s := by
  intro ε hε
  filter_upwards [hb (ε / (C + 1)) (by positivity)] with k hk x hx
  calc ‖a k x‖ ≤ C * ‖b k x‖ := h k x hx
    _ ≤ C * (ε / (C + 1)) := by gcongr; exact hk x hx
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem sub {a b : κ → α → ℂ} (ha : UnifNull l a s) (hb : UnifNull l b s) :
    UnifNull l (fun k x => a k x - b k x) s := by
  intro ε hε
  filter_upwards [ha (ε / 2) (half_pos hε), hb (ε / 2) (half_pos hε)] with k hka hkb x hx
  calc ‖a k x - b k x‖ ≤ ‖a k x‖ + ‖b k x‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hka x hx) (hkb x hx)
    _ = ε := add_halves ε

theorem sum {ι : Type*} [Fintype ι] {a : ι → κ → α → ℂ} (ha : ∀ i, UnifNull l (a i) s) :
    UnifNull l (fun k x => ∑ i, a i k x) s := by
  intro ε hε
  have hn : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  filter_upwards [eventually_all.2 fun i => ha i (ε / (Fintype.card ι + 1)) (by positivity)]
    with k hk x hx
  calc ‖∑ i, a i k x‖ ≤ ∑ i, ‖a i k x‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ε / (Fintype.card ι + 1) := Finset.sum_le_sum fun i _ => hk i x hx
    _ = Fintype.card ι * (ε / (Fintype.card ι + 1)) := by simp
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ hn]
        nlinarith

theorem const_mul {c : κ → ℂ} (hc : Tendsto c l (𝓝 0)) {b : α → ℂ} {C : ℝ}
    (hb : ∀ x ∈ s, ‖b x‖ ≤ C) : UnifNull l (fun k x => c k * b x) s := by
  intro ε hε
  have hC : 0 < max C 0 + 1 := by positivity
  filter_upwards [Metric.tendsto_nhds.1 hc (ε / (max C 0 + 1)) (by positivity)] with k hk x hx
  rw [dist_zero_right] at hk
  rw [norm_mul]
  calc ‖c k‖ * ‖b x‖ ≤ ε / (max C 0 + 1) * (max C 0 + 1) :=
        mul_le_mul hk.le ((hb x hx).trans (by linarith [le_max_left C 0])) (norm_nonneg _)
          (by positivity)
    _ = ε := by field_simp

end UnifNull

/-! ### Abstract operator lemmas -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : Type*} {l : Filter κ}

/-- **The resolvent is applied last.** If `r (x + H x) = x`, then `Q (r x) = Q x - (Q r) (H x)`;
so `Q (r (v k)) → 0` as soon as `Q (v k) → 0` and `H (v k) → 0`. -/
theorem tendsto_comp_resolvent (Q r H : E →L[ℂ] E) (hr : ∀ x, r (x + H x) = x) {v : κ → E}
    (hQ : Tendsto (fun k => Q (v k)) l (𝓝 0)) (hH : Tendsto (fun k => H (v k)) l (𝓝 0)) :
    Tendsto (fun k => Q (r (v k))) l (𝓝 0) := by
  have hid : ∀ x, Q (r x) = Q x - Q (r (H x)) := fun x => by
    have h := hr x
    rw [map_add] at h
    rw [eq_sub_of_add_eq h, map_sub]
  have h2 : Tendsto (fun k => Q (r (H (v k)))) l (𝓝 0) := by
    have := ((Q.comp r).continuous.tendsto 0).comp hH
    rw [map_zero] at this
    exact this
  have h3 := hQ.sub h2
  rw [sub_zero] at h3
  exact h3.congr fun k => (hid _).symm

/-- **Uniformity on compact sets** for strongly null families of operators of bounded norm. -/
theorem eventually_uniform_comp_of_pointwise (S : E →L[ℂ] E) (M : κ → E →L[ℂ] E)
    (hM : ∀ k, ‖M k‖ ≤ 1) (h : ∀ u, Tendsto (fun k => S (M k u)) l (𝓝 0)) {K : Set E}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in l, ∀ u ∈ K, ‖S (M k u)‖ ≤ ε := by
  have hb : ∀ k, ‖S.comp (M k)‖ ≤ ‖S‖ := fun k =>
    (S.opNorm_comp_le (M k)).trans
      ((mul_le_mul_of_nonneg_left (hM k) (norm_nonneg S)).trans_eq (mul_one _))
  exact ExponentialSolutionsCore.eventually_uniform_small_of_pointwise
    (R := fun k => S.comp (M k)) (C := ‖S‖) (Eventually.of_forall hb) h hK hε

/-- **Norm convergence through a compact operator.** If `R k → 0` uniformly on compact sets, `T` is
compact and `‖B k‖ ≤ C`, then `‖R k ∘ T ∘ B k‖ → 0`. -/
theorem tendsto_opNorm_comp_compact (R : κ → E →L[ℂ] E)
    (hR : ∀ K : Set E, IsCompact K → ∀ ε > 0, ∀ᶠ k in l, ∀ y ∈ K, ‖R k y‖ ≤ ε)
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (B : κ → E →L[ℂ] E) {C : ℝ}
    (hB : ∀ᶠ k in l, ‖B k‖ ≤ C) :
    Tendsto (fun k => ‖(R k).comp (T.comp (B k))‖) l (𝓝 0) := by
  set K := closure (T '' closedBall (0 : E) (max C 0)) with hKdef
  have hK : IsCompact K := hT.isCompact_closure_image_closedBall _
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR K hK (ε / 2) (half_pos hε), hB] with k hk hBk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have : ‖(R k).comp (T.comp (B k))‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
    refine hk _ (subset_closure ⟨B k x, ?_, rfl⟩)
    rw [mem_closedBall_zero_iff]
    calc ‖B k x‖ ≤ ‖B k‖ * ‖x‖ := (B k).le_opNorm x
      _ ≤ max C 0 * 1 := mul_le_mul (hBk.trans (le_max_left _ _)) hx.le (norm_nonneg _)
          (le_max_right _ _)
      _ = max C 0 := mul_one _
  linarith

end Operators

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### The phase -/

/-- The reading `Φ ∘ (chart i).symm` of `Φ : Y → ℂ` in chart `i`. -/
def phaseChart (Φ : Y → ℂ) (i : ι) (z : ℂ) : ℂ := Φ ((F.chart i).symm z)

/-- The unimodular factor `E_k = exp (kΦ - conj (kΦ))`, read in chart `i`. -/
def phaseFactor (Φ : Y → ℂ) (k : ℂ) (i : ι) (z : ℂ) : ℂ :=
  cexp (k * F.phaseChart Φ i z - conj (k * F.phaseChart Φ i z))

/-- **Hypotheses on the phase** over `X`: `Φ` is holomorphic in every chart of the family and its
critical set in every core slice over `X` is Lebesgue-null. -/
structure IsOscillatingPhase (X : Set Y) (Φ : Y → ℂ) : Prop where
  holo : ∀ i, DifferentiableOn ℂ (F.phaseChart Φ i) (F.chart i).target
  crit : ∀ i, volume {z ∈ F.coreSlice X i | deriv (F.phaseChart Φ i) z = 0} = 0

variable {F}

/-- A countable critical set (e.g. the discrete zero set of `Φ'` for nonconstant holomorphic `Φ`)
is null. -/
theorem IsOscillatingPhase.of_countable {X : Set Y} {Φ : Y → ℂ}
    (holo : ∀ i, DifferentiableOn ℂ (F.phaseChart Φ i) (F.chart i).target)
    (crit : ∀ i, {z ∈ (F.chart i).target | deriv (F.phaseChart Φ i) z = 0}.Countable) :
    F.IsOscillatingPhase X Φ :=
  ⟨holo, fun i => measure_mono_null
    (fun z (hz : z ∈ {z ∈ F.coreSlice X i | deriv (F.phaseChart Φ i) z = 0}) =>
      (⟨F.core_subset_target i hz.1.1, hz.2⟩ :
        z ∈ {z ∈ (F.chart i).target | deriv (F.phaseChart Φ i) z = 0}))
    ((crit i).measure_zero volume)⟩

theorem norm_phaseFactor (Φ : Y → ℂ) (k : ℂ) (i : ι) (z : ℂ) : ‖F.phaseFactor Φ k i z‖ = 1 :=
  SurfacePhase.norm_phase_exp _ _

/-- `E_{-k} = E_k⁻¹`. -/
theorem phaseFactor_neg (Φ : Y → ℂ) (k : ℂ) (i : ι) (z : ℂ) :
    F.phaseFactor Φ (-k) i z = (F.phaseFactor Φ k i z)⁻¹ := by
  unfold phaseFactor
  rw [← Complex.exp_neg]
  congr 1
  simp only [neg_mul, map_neg]
  ring

theorem continuousOn_phaseFactor {Φ : Y → ℂ} {i : ι} {s : Set ℂ}
    (h : ContinuousOn (F.phaseChart Φ i) s) (k : ℂ) : ContinuousOn (F.phaseFactor Φ k i) s :=
  ((continuousOn_const.mul h).sub
    (Complex.continuous_conj.comp_continuousOn (continuousOn_const.mul h))).cexp

variable [T2Space Y] {X : Set Y} {Φ : Y → ℂ}

omit [T2Space Y] in
theorem IsOscillatingPhase.continuousOn (hΦ : F.IsOscillatingPhase X Φ) (i : ι) :
    ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i) :=
  (hΦ.holo i).continuousOn.mono (F.coreSlice_subset_target X i)

/-- **Planar oscillation in each chart.** -/
theorem IsOscillatingPhase.oscillatesOn (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (i : ι) : OscillatesOn (cobounded ℂ) (fun k => F.phaseFactor Φ k i) (F.coreSlice X i) :=
  oscillatesOn_holomorphic_phase (F.chart i).open_target (hΦ.holo i)
    (F.coreSlice_subset_target X i) (F.isCompact_coreSlice hX i) (hΦ.crit i)

/-- Oscillation of `E_k⁻¹ = E_{-k}`. -/
theorem IsOscillatingPhase.oscillatesOn_neg (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (i : ι) : OscillatesOn (cobounded ℂ) (fun k => F.phaseFactor Φ (-k) i) (F.coreSlice X i) :=
  fun h hh => (hΦ.oscillatesOn hX i h hh).comp tendsto_neg_cobounded

/-- **Lemma "Oscillation and compactness", first assertion** (chart form): for a family integrable
on the core slices, `∑ i, ∫_{coreSlice X i} E_k f_i → 0` as `k → ∞`. -/
theorem tendsto_sum_integral_phaseFactor [Fintype ι] (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, IntegrableOn (f i) (F.coreSlice X i)) :
    Tendsto (fun k : ℂ => ∑ i, ∫ z in F.coreSlice X i, F.phaseFactor Φ k i z * f i z)
      (cobounded ℂ) (𝓝 0) := by
  rw [show (0 : ℂ) = ∑ _i : ι, (0 : ℂ) by simp]
  refine tendsto_finsetSum _ fun i _ => ((hΦ.oscillatesOn hX i) (f i) (hf i)).congr fun k => ?_
  rw [← integral_indicator (F.isCompact_coreSlice hX i).measurableSet]
  congr 1
  funext z
  exact (indicator_mul_right _ _ _).symm

/-- The same for `E_k⁻¹ = E_{-k}`. -/
theorem tendsto_sum_integral_phaseFactor_neg [Fintype ι] (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) {f : ι → ℂ → ℂ}
    (hf : ∀ i, IntegrableOn (f i) (F.coreSlice X i)) :
    Tendsto (fun k : ℂ => ∑ i, ∫ z in F.coreSlice X i, F.phaseFactor Φ (-k) i z * f i z)
      (cobounded ℂ) (𝓝 0) :=
  (tendsto_sum_integral_phaseFactor hX hΦ hf).comp tendsto_neg_cobounded

/-! ### Multiplication by the phase on the slice space -/

variable [Fintype ι]

variable (F) in
/-- `E_k` restricted to the core slices (junk `0` if `Φ` is not continuous there). -/
def phaseSlice (hX : IsCompact X) (Φ : Y → ℂ) (k : ℂ) : F.SliceSpace X :=
  sliceRestr' F hX fun i => F.phaseFactor Φ k i

variable (F) in
/-- **Multiplication by `E_k`** on the slice space. -/
def mulPhase (hX : IsCompact X) (Φ : Y → ℂ) (k : ℂ) : F.SliceSpace X →L[ℂ] F.SliceSpace X :=
  ContinuousLinearMap.mul ℂ (F.SliceSpace X) (F.phaseSlice hX Φ k)

theorem phaseSlice_apply (hX : IsCompact X) (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i)
    (F.coreSlice X i)) (k : ℂ) (i : ι) (z : F.coreSlice X i) :
    F.phaseSlice hX Φ k i z = F.phaseFactor Φ k i z := by
  rw [phaseSlice, sliceRestr'_eq hX (fun i => continuousOn_phaseFactor (hΦ i) k)]
  rfl

theorem mulPhase_apply (hX : IsCompact X) (k : ℂ) (u : F.SliceSpace X) (i : ι)
    (z : F.coreSlice X i) : F.mulPhase hX Φ k u i z = F.phaseSlice hX Φ k i z * u i z :=
  rfl

omit [T2Space Y] in
theorem norm_slice_le_of_forall {v : F.SliceSpace X} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i (z : F.coreSlice X i), ‖v i z‖ ≤ ε) : ‖v‖ ≤ ε :=
  (pi_norm_le_iff_of_nonneg hε).2 fun i => (BoundedContinuousFunction.norm_le hε).2 (h i)

theorem norm_phaseSlice_le (hX : IsCompact X)
    (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i)) (k : ℂ) :
    ‖F.phaseSlice hX Φ k‖ ≤ 1 :=
  norm_slice_le_of_forall zero_le_one fun i z => by
    rw [phaseSlice_apply hX hΦ, norm_phaseFactor]

/-- Multiplication by the unimodular `E_k` has norm at most `1`. -/
theorem norm_mulPhase_le (hX : IsCompact X)
    (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i)) (k : ℂ) :
    ‖F.mulPhase hX Φ k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
    (norm_mul_le _ _).trans (by
      simpa using mul_le_mul_of_nonneg_right (norm_phaseSlice_le hX hΦ k) (norm_nonneg u))

/-- On the core slices, the extension of `E_k u` is `E_k · sliceExt u`. -/
theorem indicator_sliceExt_mulPhase (hX : IsCompact X)
    (hΦ : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i)) (k : ℂ) (u : F.SliceSpace X)
    (i : ι) : (F.coreSlice X i).indicator (sliceExt (F.mulPhase hX Φ k u) i) =
      (F.coreSlice X i).indicator fun ζ => F.phaseFactor Φ k i ζ * sliceExt u i ζ := by
  funext ζ
  by_cases hζ : ζ ∈ F.coreSlice X i
  · rw [indicator_of_mem hζ, indicator_of_mem hζ, sliceExt_of_mem _ hζ, sliceExt_of_mem _ hζ,
      mulPhase_apply, phaseSlice_apply hX hΦ]
  · rw [indicator_of_notMem hζ, indicator_of_notMem hζ]

omit [T2Space Y] in
/-- **Convergence in the slice space from uniform convergence on each core slice.** -/
theorem tendsto_slice_of_unifNull {κ : Type*} {l : Filter κ} {v : κ → F.SliceSpace X}
    {a : κ → ι → ℂ → ℂ} (hv : ∀ k j (z : F.coreSlice X j), v k j z = a k j z)
    (ha : ∀ j, UnifNull l (fun k => a k j) (F.coreSlice X j)) : Tendsto v l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_all.2 fun j => ha j (ε / 2) (half_pos hε)] with k hk
  rw [dist_zero_right]
  refine lt_of_le_of_lt (norm_slice_le_of_forall (by positivity) fun j z => ?_) (half_lt_self hε)
  rw [hv]
  exact hk j z z.2

/-! ### Pushed chart coefficients -/

omit [Fintype ι] in
/-- **Uniform bound for pushes** of coefficients supported in a fixed compact subset of the target
of chart `i`, on the core slice of chart `j`. -/
theorem exists_bound_push [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X) (p q : ℕ) (i j : ι)
    {C : Set ℂ} (hC : IsCompact C) (hCt : C ⊆ (F.chart i).target) :
    ∃ M, 0 ≤ M ∧ ∀ (g : ℂ → ℂ) (S : ℝ), (∀ w, ‖g w‖ ≤ S) → (∀ w ∉ C, g w = 0) →
      ∀ z ∈ F.coreSlice X j, ‖F.push p q i g j z‖ ≤ M * S := by
  obtain ⟨ψ, hψs, hψc, hψt, U, -, hCU, hψ1⟩ := exists_cutoff hC (F.chart i).open_target hCt
  obtain ⟨M, hM⟩ := (F.isCompact_coreSlice hX j).exists_bound_of_continuousOn
    ((F.contDiffOn_push p q hψc hψt (n := 0)
      (contDiffOn_zero.2 hψs.continuous.continuousOn) j).continuousOn.mono
        (F.coreSlice_subset_target X j))
  refine ⟨max M 0, le_max_right _ _, fun g S hgS hg0 z hz => ?_⟩
  have hS : 0 ≤ S := (norm_nonneg _).trans (hgS 0)
  by_cases hzi : z ∈ F.overlap j i
  · have hψz := hM z hz
    rw [F.push_of_mem p q _ hzi] at hψz
    rw [F.push_of_mem p q _ hzi]
    by_cases hτ : F.transition j i z ∈ C
    · rw [hψ1 (hCU hτ), Pi.one_apply, one_mul] at hψz
      rw [mul_assoc, norm_mul]
      calc _ ≤ S * max M 0 :=
            mul_le_mul (hgS _) (hψz.trans (le_max_left _ _)) (norm_nonneg _) hS
        _ = max M 0 * S := mul_comm _ _
    · rw [hg0 _ hτ]
      simp only [zero_mul, norm_zero]
      exact mul_nonneg (le_max_right _ _) hS
  · rw [F.push_of_notMem p q _ hzi, norm_zero]
    exact mul_nonneg (le_max_right _ _) hS

omit [Fintype ι] in
/-- Uniform convergence of pushes. -/
theorem unifNull_push [IsManifold 𝓘(ℂ, ℂ) 1 Y] (hX : IsCompact X) (p q : ℕ) (i j : ι)
    {C : Set ℂ} (hC : IsCompact C) (hCt : C ⊆ (F.chart i).target) {κ : Type*} {l : Filter κ}
    {g : κ → ℂ → ℂ} (hg : UnifNull l g univ) (hg0 : ∀ k, ∀ w ∉ C, g k w = 0) :
    UnifNull l (fun k z => F.push p q i (g k) j z) (F.coreSlice X j) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_push hX p q i j hC hCt
  intro ε hε
  filter_upwards [hg (ε / (M + 1)) (by positivity)] with k hk z hz
  calc ‖F.push p q i (g k) j z‖ ≤ M * (ε / (M + 1)) :=
        hM (g k) _ (fun w => hk w (mem_univ w)) (hg0 k) z hz
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.tendsto_sum_integral_phaseFactor
#print axioms PLaplaceGenus.HolChartFamily.tendsto_sum_integral_phaseFactor_neg
#print axioms PLaplaceGenus.HolChartFamily.norm_mulPhase_le
#print axioms PLaplaceGenus.HolChartFamily.unifNull_push
#print axioms PLaplaceGenus.tendsto_comp_resolvent
#print axioms PLaplaceGenus.eventually_uniform_comp_of_pointwise
#print axioms PLaplaceGenus.tendsto_opNorm_comp_compact
