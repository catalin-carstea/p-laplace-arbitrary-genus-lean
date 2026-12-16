import GaussianFocus

/-!
# Lemma 13 (Gaussian localization): from the CGO identity to `W p = 0` (measure form)

Abstract measure-space form of the first half of the proof of Lemma 13 of
`inverse-uniqueness.tex` (lines 367–403), feeding `gaussian_focus_weight_zero`.

Setting. `μ` (the area measure on `M`) and `ν` (arclength on `∂M`) are finite measures;
`F` is the phase on `M`, `Fb` its boundary values; `a`, `ab` the amplitude on `M` and on `∂M`.
For `|k| ≥ R` the two CGO solutions have product `E_k (a + r₁ k)(conj a + conj r₂ k)` with
`E_k = gaussPhase F k` (`u₁ = e^{kF}(a + r_{1,k})` for `q₁` and the conjugate of
`u₂ = e^{-kF}(a + r_{2,-k})` for `q₂`), and likewise on the boundary.

* `norm_normSq_sub_mul_conj_le` : `‖|a|² - (a + r₁) conj(a + r₂)‖ ≤ (A + B)(‖r₁‖ + ‖r₂‖)`.
* `gaussCorr_decay_of_cgo` : if the identity `∫ W u₁u₂ dμ = ∫ b u₁u₂ dν` (`eq:measure`) holds
  for these products, the remainders are bounded by `B`, and their `L¹` norms are `o(|k|^{-s})`
  (`eq:small` with `s = 2/D`), then `I(k) = gaussCorr μ F (|a|²W) ν Fb (|a|²b) k` satisfies
  `|k|^s |I(k)| ≤ K` for all `k ≠ 0` and `|k|^s |I(k)| → 0`. No solutions for small `|k|` are used.
* `GaussianLocalizationCore`, `GaussianLocalizationAt` : all data of the proof of Lemma 13 at a
  good point `p`, as fields (without, resp. with, the identity `eq:measure`).
* `GaussianLocalizationAt.weight_eq_zero` : **Lemma 13 at a good point.** `W p = 0`.
-/

open MeasureTheory Filter Topology Set Metric Bornology Function
open scoped ComplexConjugate

namespace PLaplaceGenus

/-- Pointwise algebra of the product of the two CGO solutions. -/
theorem norm_normSq_sub_mul_conj_le {a r₁ r₂ : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hr₂ : ‖r₂‖ ≤ B) :
    ‖(‖a‖ ^ 2 : ℂ) - (a + r₁) * conj (a + r₂)‖ ≤ (A + B) * (‖r₁‖ + ‖r₂‖) := by
  have e : (‖a‖ ^ 2 : ℂ) - (a + r₁) * conj (a + r₂) =
      -(a * conj r₂ + r₁ * conj a + r₁ * conj r₂) := by
    have : (‖a‖ ^ 2 : ℂ) = a * conj a := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    rw [this, map_add]; ring
  rw [e, norm_neg]
  have h1 : ‖a * conj r₂‖ ≤ A * ‖r₂‖ := by
    rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have h2 : ‖r₁ * conj a‖ ≤ A * ‖r₁‖ := by
    rw [norm_mul, Complex.norm_conj, mul_comm]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have h3 : ‖r₁ * conj r₂‖ ≤ B * ‖r₁‖ := by
    rw [norm_mul, Complex.norm_conj, mul_comm]; exact mul_le_mul_of_nonneg_right hr₂ (norm_nonneg _)
  have hB : 0 ≤ B := (norm_nonneg _).trans hr₂
  calc _ ≤ ‖a * conj r₂ + r₁ * conj a‖ + ‖r₁ * conj r₂‖ := norm_add_le _ _
    _ ≤ ‖a * conj r₂‖ + ‖r₁ * conj a‖ + ‖r₁ * conj r₂‖ := by gcongr; exact norm_add_le _ _
    _ ≤ A * ‖r₂‖ + A * ‖r₁‖ + B * ‖r₁‖ := by linarith
    _ ≤ (A + B) * (‖r₁‖ + ‖r₂‖) := by nlinarith [norm_nonneg r₁, norm_nonneg r₂]

theorem integrable_of_measurable_norm_le {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {f : Z → ℂ} (hf : Measurable f) {C : ℝ} (h : ∀ z, ‖f z‖ ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall h)

/-- One side of `I(k)` minus the corresponding side of the identity: the error is controlled by
the `L¹` norms of the remainders. -/
theorem norm_integral_phase_defect_le {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsFiniteMeasure μ] {F a W : Z → ℂ} (hF : Measurable F) (ha : Measurable a)
    (hW : Measurable W) {A B CW : ℝ} (haA : ∀ z, ‖a z‖ ≤ A) (hWC : ∀ z, ‖W z‖ ≤ CW)
    {r₁ r₂ : Z → ℂ} (hr₁ : Measurable r₁) (hr₂ : Measurable r₂) (hr₁B : ∀ z, ‖r₁ z‖ ≤ B)
    (hr₂B : ∀ z, ‖r₂ z‖ ≤ B) (k : ℂ) :
    ‖(∫ z, gaussPhase F k z * ((‖a z‖ ^ 2 : ℂ) * W z) ∂μ) -
        ∫ z, W z * (gaussPhase F k z * ((a z + r₁ z) * conj (a z + r₂ z))) ∂μ‖ ≤
      CW * (A + B) * ((∫ z, ‖r₁ z‖ ∂μ) + ∫ z, ‖r₂ z‖ ∂μ) := by
  have hE : Measurable (gaussPhase F k) := by unfold gaussPhase; fun_prop
  have hA0 : ∀ z, 0 ≤ A := fun z => (norm_nonneg _).trans (haA z)
  have hB0 : ∀ z, 0 ≤ B := fun z => (norm_nonneg _).trans (hr₁B z)
  have hC0 : ∀ z, 0 ≤ CW := fun z => (norm_nonneg _).trans (hWC z)
  have i1 : Integrable (fun z => gaussPhase F k z * ((‖a z‖ ^ 2 : ℂ) * W z)) μ := by
    refine integrable_of_measurable_norm_le (by fun_prop) (C := A ^ 2 * CW) fun z => ?_
    rw [norm_mul, norm_gaussPhase, one_mul, norm_mul, norm_pow, Complex.norm_real, norm_norm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (haA z) 2) (hWC z) (norm_nonneg _)
      (sq_nonneg _)
  have i2 : Integrable (fun z => W z * (gaussPhase F k z * ((a z + r₁ z) * conj (a z + r₂ z))))
      μ := by
    refine integrable_of_measurable_norm_le (by fun_prop) (C := CW * ((A + B) * (A + B)))
      fun z => ?_
    rw [norm_mul, norm_mul, norm_gaussPhase, one_mul, norm_mul, Complex.norm_conj]
    refine mul_le_mul (hWC z) (mul_le_mul ((norm_add_le _ _).trans (add_le_add (haA z) (hr₁B z)))
      ((norm_add_le _ _).trans (add_le_add (haA z) (hr₂B z))) (norm_nonneg _)
      (by linarith [hA0 z, hB0 z])) (by positivity) (hC0 z)
  have ir₁ : Integrable (fun z => ‖r₁ z‖) μ :=
    (integrable_of_measurable_norm_le hr₁ hr₁B).norm
  have ir₂ : Integrable (fun z => ‖r₂ z‖) μ :=
    (integrable_of_measurable_norm_le hr₂ hr₂B).norm
  rw [← integral_sub i1 i2, ← integral_add ir₁ ir₂, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ir₁.add ir₂).const_mul _) (Eventually.of_forall fun z => ?_)
  have e : gaussPhase F k z * ((‖a z‖ ^ 2 : ℂ) * W z) -
      W z * (gaussPhase F k z * ((a z + r₁ z) * conj (a z + r₂ z))) =
      gaussPhase F k z * W z * ((‖a z‖ ^ 2 : ℂ) - (a z + r₁ z) * conj (a z + r₂ z)) := by ring
  rw [e, norm_mul, norm_mul, norm_gaussPhase, one_mul, mul_assoc]
  exact mul_le_mul (hWC z) (norm_normSq_sub_mul_conj_le (haA z) (hr₂B z)) (norm_nonneg _) (hC0 z)

/-- **Decay of the correlation from the CGO identity.** -/
theorem gaussCorr_decay_of_cgo {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {F a W : Z → ℂ} {Fb ab b : Y → ℂ} (hF : Measurable F) (ha : Measurable a)
    (hW : Measurable W) (hFb : Measurable Fb) (hab : Measurable ab) (hb : Measurable b)
    {A B CW Cb R s : ℝ} (hA : 0 ≤ A) (hCW : 0 ≤ CW) (hCb : 0 ≤ Cb) (hs : 0 ≤ s)
    (haA : ∀ z, ‖a z‖ ≤ A) (habA : ∀ y, ‖ab y‖ ≤ A)
    (hWC : ∀ z, ‖W z‖ ≤ CW) (hbC : ∀ y, ‖b y‖ ≤ Cb)
    {r₁ r₂ : ℂ → Z → ℂ} {rb₁ rb₂ : ℂ → Y → ℂ}
    (hr₁ : ∀ k, Measurable (r₁ k)) (hr₂ : ∀ k, Measurable (r₂ k))
    (hrb₁ : ∀ k, Measurable (rb₁ k)) (hrb₂ : ∀ k, Measurable (rb₂ k))
    (hr₁B : ∀ k, R ≤ ‖k‖ → ∀ z, ‖r₁ k z‖ ≤ B) (hr₂B : ∀ k, R ≤ ‖k‖ → ∀ z, ‖r₂ k z‖ ≤ B)
    (hrb₁B : ∀ k, R ≤ ‖k‖ → ∀ y, ‖rb₁ k y‖ ≤ B) (hrb₂B : ∀ k, R ≤ ‖k‖ → ∀ y, ‖rb₂ k y‖ ≤ B)
    (hid : ∀ k, R ≤ ‖k‖ →
      ∫ z, W z * (gaussPhase F k z * ((a z + r₁ k z) * conj (a z + r₂ k z))) ∂μ =
        ∫ y, b y * (gaussPhase Fb k y * ((ab y + rb₁ k y) * conj (ab y + rb₂ k y))) ∂ν)
    (hsmall : Tendsto (fun k : ℂ => ‖k‖ ^ s *
      ((∫ z, ‖r₁ k z‖ ∂μ) + (∫ z, ‖r₂ k z‖ ∂μ) + (∫ y, ‖rb₁ k y‖ ∂ν) + ∫ y, ‖rb₂ k y‖ ∂ν))
      (cobounded ℂ) (𝓝 0)) :
    (∃ K, ∀ k : ℂ, k ≠ 0 → ‖k‖ ^ s *
      ‖gaussCorr μ F (fun z => (‖a z‖ ^ 2 : ℂ) * W z) ν Fb (fun y => (‖ab y‖ ^ 2 : ℂ) * b y) k‖
        ≤ K) ∧
    Tendsto (fun k : ℂ => ‖k‖ ^ s *
      ‖gaussCorr μ F (fun z => (‖a z‖ ^ 2 : ℂ) * W z) ν Fb (fun y => (‖ab y‖ ^ 2 : ℂ) * b y) k‖)
      (cobounded ℂ) (𝓝 0) := by
  set I := gaussCorr μ F (fun z => (‖a z‖ ^ 2 : ℂ) * W z) ν Fb (fun y => (‖ab y‖ ^ 2 : ℂ) * b y)
    with hI
  set S : ℂ → ℝ := fun k => (∫ z, ‖r₁ k z‖ ∂μ) + (∫ z, ‖r₂ k z‖ ∂μ) + (∫ y, ‖rb₁ k y‖ ∂ν) +
    ∫ y, ‖rb₂ k y‖ ∂ν with hS
  set B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  set K₀ := (CW + Cb) * (A + B')
  have hK₀ : 0 ≤ K₀ := by positivity
  -- the main estimate for large `|k|`
  have hmain : ∀ k, R ≤ ‖k‖ → ‖I k‖ ≤ K₀ * S k := by
    intro k hk
    have d1 := norm_integral_phase_defect_le μ hF ha hW haA hWC (hr₁ k) (hr₂ k)
      (fun z => (hr₁B k hk z).trans (le_max_left B 0))
      (fun z => (hr₂B k hk z).trans (le_max_left B 0)) k
    have d2 := norm_integral_phase_defect_le ν hFb hab hb habA hbC (hrb₁ k) (hrb₂ k)
      (fun y => (hrb₁B k hk y).trans (le_max_left B 0))
      (fun y => (hrb₂B k hk y).trans (le_max_left B 0)) k
    have e : I k = ((∫ z, gaussPhase F k z * ((‖a z‖ ^ 2 : ℂ) * W z) ∂μ) -
        ∫ z, W z * (gaussPhase F k z * ((a z + r₁ k z) * conj (a z + r₂ k z))) ∂μ) -
        ((∫ y, gaussPhase Fb k y * ((‖ab y‖ ^ 2 : ℂ) * b y) ∂ν) -
        ∫ y, b y * (gaussPhase Fb k y * ((ab y + rb₁ k y) * conj (ab y + rb₂ k y))) ∂ν) := by
      rw [hI, gaussCorr, hid k hk]; ring
    have n1 : 0 ≤ ∫ z, ‖r₁ k z‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have n2 : 0 ≤ ∫ z, ‖r₂ k z‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    have n3 : 0 ≤ ∫ y, ‖rb₁ k y‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
    have n4 : 0 ≤ ∫ y, ‖rb₂ k y‖ ∂ν := integral_nonneg fun _ => norm_nonneg _
    rw [e]
    refine (norm_sub_le _ _).trans ((add_le_add d1 d2).trans ?_)
    simp only [hS, K₀]
    have hAB : 0 ≤ A + B' := by positivity
    nlinarith [mul_nonneg (mul_nonneg hCW hAB) (add_nonneg n3 n4),
      mul_nonneg (mul_nonneg hCb hAB) (add_nonneg n1 n2)]
  have hR : ∀ᶠ k in cobounded ℂ, R ≤ ‖k‖ := tendsto_norm_cobounded_atTop.eventually_ge_atTop R
  have hlim : Tendsto (fun k : ℂ => ‖k‖ ^ s * ‖I k‖) (cobounded ℂ) (𝓝 0) := by
    have h := hsmall.const_mul K₀
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h
    filter_upwards [hR] with k hk
    calc ‖k‖ ^ s * ‖I k‖ ≤ ‖k‖ ^ s * (K₀ * S k) :=
          mul_le_mul_of_nonneg_left (hmain k hk) (by positivity)
      _ = K₀ * (‖k‖ ^ s * S k) := by ring
  refine ⟨?_, hlim⟩
  -- the global bound: large `|k|` from the limit, small `|k|` from boundedness of `I`
  obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1
    (hlim.eventually (gt_mem_nhds one_pos))
  set R₁ := max r 0
  have hbd : ∀ k, ‖I k‖ ≤ A ^ 2 * CW * μ.real univ + A ^ 2 * Cb * ν.real univ := by
    intro k
    have b1 := norm_gaussPhase_integral_le μ F (fun z => (‖a z‖ ^ 2 : ℂ) * W z)
      (C := A ^ 2 * CW) (fun z => by
        rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (haA z) 2) (hWC z) (norm_nonneg _)
          (sq_nonneg _)) k
    have b2 := norm_gaussPhase_integral_le ν Fb (fun y => (‖ab y‖ ^ 2 : ℂ) * b y)
      (C := A ^ 2 * Cb) (fun y => by
        rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (habA y) 2) (hbC y) (norm_nonneg _)
          (sq_nonneg _)) k
    rw [hI, gaussCorr]
    exact (norm_sub_le _ _).trans (add_le_add b1 b2)
  refine ⟨max 1 (R₁ ^ s * (A ^ 2 * CW * μ.real univ + A ^ 2 * Cb * ν.real univ)),
    fun k _ => ?_⟩
  by_cases hk : ‖k‖ ≤ R₁
  · refine le_max_of_le_right ?_
    have h0 : 0 ≤ A ^ 2 * CW * μ.real univ + A ^ 2 * Cb * ν.real univ := by positivity
    exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hk hs) (hbd k) (norm_nonneg _)
      (by positivity)
  · refine le_max_of_le_left ?_
    have hk' : k ∈ (closedBall (0 : ℂ) r)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
      exact lt_of_le_of_lt (le_max_left _ _) (not_le.1 hk)
    exact (hr hk').le

/-- **Data of the proof of Lemma 13 at a good point `p`, except the identity.** `μ` is the
area measure on `M`, `ν` the boundary measure, `W = q₁ - q₂`, `b` the boundary coefficient.

* Phase and amplitude (Lemma 4 choices): `F = (f - f p)^D` with `D ≥ 2`, boundary values `Fb`
  with `|Fb| ≥ mb > 0` `ν`-a.e. (`eq:sep`), amplitude `a` (boundary values `ab`) with `|a p| = 1`
  and `a = 0` at the other fiber points.
* CGO remainders (Lemma 10) and their bound (Lemma 12): remainders `r₁ k, r₂ k` on `M` and
  `rb₁ k, rb₂ k` on `∂M`, uniformly bounded for `|k| ≥ R`, whose `L¹` norms are
  `o(|k|^{-2/D})` (`eq:small`).
* Fiber disks: disjoint coordinate disks `U i = φ i (ball 0 (r i))` around the fiber of `F` over
  `0`, on which `F = w^D`, with area density `J i` (`J i₀ 0 > 0`), and `|F| ≥ m > 0` off them. -/
structure GaussianLocalizationCore {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) (ν : Measure Y) (W : Z → ℂ) (b : Y → ℂ) (p : Z) where
  D : ℕ
  two_le_D : 2 ≤ D
  F : Z → ℂ
  Fb : Y → ℂ
  a : Z → ℂ
  ab : Y → ℂ
  measurable_F : Measurable F
  measurable_Fb : Measurable Fb
  measurable_a : Measurable a
  measurable_ab : Measurable ab
  measurable_W : Measurable W
  measurable_b : Measurable b
  A : ℝ
  CW : ℝ
  Cb : ℝ
  A_nonneg : 0 ≤ A
  CW_nonneg : 0 ≤ CW
  Cb_nonneg : 0 ≤ Cb
  norm_a_le : ∀ z, ‖a z‖ ≤ A
  norm_ab_le : ∀ y, ‖ab y‖ ≤ A
  norm_W_le : ∀ z, ‖W z‖ ≤ CW
  norm_b_le : ∀ y, ‖b y‖ ≤ Cb
  mb : ℝ
  mb_pos : 0 < mb
  sep_boundary : ∀ᵐ y ∂ν, mb ≤ ‖Fb y‖
  R : ℝ
  B : ℝ
  r₁ : ℂ → Z → ℂ
  r₂ : ℂ → Z → ℂ
  rb₁ : ℂ → Y → ℂ
  rb₂ : ℂ → Y → ℂ
  measurable_r₁ : ∀ k, Measurable (r₁ k)
  measurable_r₂ : ∀ k, Measurable (r₂ k)
  measurable_rb₁ : ∀ k, Measurable (rb₁ k)
  measurable_rb₂ : ∀ k, Measurable (rb₂ k)
  norm_r₁_le : ∀ k, R ≤ ‖k‖ → ∀ z, ‖r₁ k z‖ ≤ B
  norm_r₂_le : ∀ k, R ≤ ‖k‖ → ∀ z, ‖r₂ k z‖ ≤ B
  norm_rb₁_le : ∀ k, R ≤ ‖k‖ → ∀ y, ‖rb₁ k y‖ ≤ B
  norm_rb₂_le : ∀ k, R ≤ ‖k‖ → ∀ y, ‖rb₂ k y‖ ≤ B
  small : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) *
    ((∫ z, ‖r₁ k z‖ ∂μ) + (∫ z, ‖r₂ k z‖ ∂μ) + (∫ y, ‖rb₁ k y‖ ∂ν) + ∫ y, ‖rb₂ k y‖ ∂ν))
    (cobounded ℂ) (𝓝 0)
  n : ℕ
  U : Fin n → Set Z
  measurableSet_U : ∀ i, MeasurableSet (U i)
  disjoint_U : Pairwise (Disjoint on U)
  m : ℝ
  m_pos : 0 < m
  sep_off : ∀ z, z ∉ ⋃ i, U i → m ≤ ‖F z‖
  r : Fin n → ℝ
  r_pos : ∀ i, 0 < r i
  φ : Fin n → ℂ → Z
  J : Fin n → ℂ → ℝ
  chart_integral : ∀ i (h : Z → ℂ),
    ∫ z in U i, h z ∂μ = ∫ w in ball (0 : ℂ) (r i), J i w • h (φ i w)
  F_comp : ∀ i, ∀ w ∈ ball (0 : ℂ) (r i), F (φ i w) = w ^ D
  continuousOn_J : ∀ i, ContinuousOn (J i) (closedBall 0 (r i))
  continuousOn_weight : ∀ i,
    ContinuousOn (fun w => (‖a (φ i w)‖ ^ 2 : ℂ) * W (φ i w)) (closedBall 0 (r i))
  i₀ : Fin n
  φ_i₀ : φ i₀ 0 = p
  norm_a_p : ‖a p‖ = 1
  a_fiber : ∀ i, i ≠ i₀ → a (φ i 0) = 0
  J_pos : 0 < J i₀ 0

/-- **Data of the proof of Lemma 13 at a good point `p`.** The core data together with the
identity `eq:measure` (Lemma 11, complex form) for the CGO products
`u₁u₂ = E_k (a + r₁ k) conj(a + r₂ k)` when `|k| ≥ R`. -/
structure GaussianLocalizationAt {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) (ν : Measure Y) (W : Z → ℂ) (b : Y → ℂ) (p : Z)
    extends GaussianLocalizationCore μ ν W b p where
  identity : ∀ k, R ≤ ‖k‖ →
    ∫ z, W z * (gaussPhase F k z * ((a z + r₁ k z) * conj (a z + r₂ k z))) ∂μ =
      ∫ y, b y * (gaussPhase Fb k y * ((ab y + rb₁ k y) * conj (ab y + rb₂ k y))) ∂ν

/-- **Lemma 13 at a good point.** -/
theorem GaussianLocalizationAt.weight_eq_zero {Z Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] {μ : Measure Z} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]
    {W : Z → ℂ} {b : Y → ℂ} {p : Z} (L : GaussianLocalizationAt μ ν W b p) : W p = 0 := by
  obtain ⟨⟨K, hK⟩, hlim⟩ := gaussCorr_decay_of_cgo μ ν L.measurable_F L.measurable_a
    L.measurable_W L.measurable_Fb L.measurable_ab L.measurable_b L.A_nonneg L.CW_nonneg
    L.Cb_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg _) : (0 : ℝ) ≤ 2 / L.D) L.norm_a_le L.norm_ab_le L.norm_W_le
    L.norm_b_le L.measurable_r₁ L.measurable_r₂ L.measurable_rb₁ L.measurable_rb₂ L.norm_r₁_le
    L.norm_r₂_le L.norm_rb₁_le L.norm_rb₂_le L.identity L.small
  have hG : Measurable (fun z => (‖L.a z‖ ^ 2 : ℂ) * W z) := by
    have := L.measurable_a; have := L.measurable_W; fun_prop
  have hGb : Measurable (fun y => (‖L.ab y‖ ^ 2 : ℂ) * b y) := by
    have := L.measurable_ab; have := L.measurable_b; fun_prop
  have hC : ∀ z, ‖(‖L.a z‖ ^ 2 : ℂ) * W z‖ ≤ L.A ^ 2 * L.CW := fun z => by
    rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (L.norm_a_le z) 2) (L.norm_W_le z)
      (norm_nonneg _) (sq_nonneg _)
  have hCb : ∀ y, ‖(‖L.ab y‖ ^ 2 : ℂ) * b y‖ ≤ L.A ^ 2 * L.Cb := fun y => by
    rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (L.norm_ab_le y) 2) (L.norm_b_le y)
      (norm_nonneg _) (sq_nonneg _)
  exact gaussian_focus_weight_zero μ ν L.measurable_F hG L.measurable_Fb hGb hC hCb L.mb_pos
    L.sep_boundary L.D L.two_le_D hK hlim L.U L.measurableSet_U
    L.disjoint_U L.m_pos L.sep_off L.r L.r_pos L.φ L.J L.chart_integral L.F_comp L.continuousOn_J
    L.continuousOn_weight p L.i₀ L.φ_i₀ L.norm_a_p L.a_fiber L.J_pos

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_normSq_sub_mul_conj_le
#print axioms PLaplaceGenus.gaussCorr_decay_of_cgo
#print axioms PLaplaceGenus.GaussianLocalizationAt.weight_eq_zero
