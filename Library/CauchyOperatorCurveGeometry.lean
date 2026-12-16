import CauchyOperatorIntegralCurve
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Omitted Cauchy kernel along chord-arc curves (Lemma 3, part 2, curve assertion, geometry)

For a curve `c : ℝ → ℂ` on a bounded parameter set `E ⊆ [a, b]` which is chord-arc and Lipschitz
on `E` (`ChordArcOn c E κ Λ`: `κ |s - t| ≤ |c s - c t| ≤ Λ |s - t|` for `s, t ∈ E`), and the
omitted kernel `k_ε(z, w) = |z - w|⁻¹ 1_{|z - w| < ε}`:

* `ChordArcOn.volume_near_le` : `|{t ∈ E : |c t - w| < r}| ≤ 4 r / κ`;
* `ChordArcOn.volume_tube_le` : the tube `{w : dist(w, c(E)) < r}` has area `≤ C r` for `r ≤ 1`;
* `omitKernel_le_tsum` : the dyadic decomposition `k_ε(z, w) ≤ ∑ₖ 2^{k+1}/ε · 1_{|z-w| < ε/2^k}`;
* `ChordArcOn.exists_lintegral_omit_mul_le` : **the Hölder bound along the curve**:
  `∫_E ∫ k_ε(c t, w) |f(w)| dA dt ≤ K ε^{1/3} ‖f‖_{3/2}` for `0 < ε ≤ 1`.

The proof uses no nearest-point argument: each dyadic shell contributes `8/κ` on a tube of
radius `ε/2^k`, whose area is `O(ε 2^{-k})`, and Hölder's inequality on each tube gives the
geometric series `∑ₖ (ε 2^{-k})^{1/3}`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

/-- A curve `c` is **chord-arc and Lipschitz on the parameter set `E`** with constants `κ, Λ`. -/
structure ChordArcOn (c : ℝ → ℂ) (E : Set ℝ) (κ Λ : ℝ) : Prop where
  pos : 0 < κ
  lower : ∀ s ∈ E, ∀ t ∈ E, κ * |s - t| ≤ ‖c s - c t‖
  upper : ∀ s ∈ E, ∀ t ∈ E, ‖c s - c t‖ ≤ Λ * |s - t|

theorem ChordArcOn.mono {c : ℝ → ℂ} {E E' : Set ℝ} {κ Λ : ℝ} (h : ChordArcOn c E κ Λ)
    (hE : E' ⊆ E) : ChordArcOn c E' κ Λ :=
  ⟨h.pos, fun s hs t ht => h.lower s (hE hs) t (hE ht),
    fun s hs t ht => h.upper s (hE hs) t (hE ht)⟩

theorem ChordArcOn.congr {c c' : ℝ → ℂ} {E : Set ℝ} {κ Λ : ℝ} (h : ChordArcOn c E κ Λ)
    (hcc : ∀ t ∈ E, c' t = c t) : ChordArcOn c' E κ Λ :=
  ⟨h.pos, fun s hs t ht => by rw [hcc s hs, hcc t ht]; exact h.lower s hs t ht,
    fun s hs t ht => by rw [hcc s hs, hcc t ht]; exact h.upper s hs t ht⟩

/-- A `C¹` chord-arc parametrization of an arc is chord-arc and Lipschitz: the Lipschitz bound
follows from a bound on the derivative by the mean value inequality. -/
theorem ChordArcOn.of_hasDerivWithinAt {c c' : ℝ → ℂ} {a b κ Λ : ℝ} (hκ : 0 < κ)
    (hlow : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, κ * |s - t| ≤ ‖c s - c t‖)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt c (c' t) (Icc a b) t)
    (hder : ∀ t ∈ Icc a b, ‖c' t‖ ≤ Λ) : ChordArcOn c (Icc a b) κ Λ :=
  ⟨hκ, hlow, fun s hs t ht => by
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hder ht hs
    rwa [Real.norm_eq_abs] at h⟩

/-- The tube of radius `r` around `c(E)`. -/
def curveTube (c : ℝ → ℂ) (E : Set ℝ) (r : ℝ) : Set ℂ := ⋃ t ∈ E, ball (c t) r

theorem isOpen_curveTube (c : ℝ → ℂ) (E : Set ℝ) (r : ℝ) : IsOpen (curveTube c E r) :=
  isOpen_biUnion fun _ _ => isOpen_ball

variable {c : ℝ → ℂ} {E : Set ℝ} {κ Λ : ℝ}

/-- **Few parameters near a point**: `|{t ∈ E : |c t - w| < r}| ≤ 4 r / κ`. -/
theorem ChordArcOn.volume_near_le (hc : ChordArcOn c E κ Λ) (w : ℂ) (r : ℝ) :
    volume (c ⁻¹' closedBall w r ∩ E) ≤ ENNReal.ofReal (4 * r / κ) := by
  rcases (c ⁻¹' closedBall w r ∩ E).eq_empty_or_nonempty with he | ⟨s₀, hs₀, hs₀E⟩
  · rw [he, measure_empty]; exact bot_le
  have hsub : c ⁻¹' closedBall w r ∩ E ⊆ Icc (s₀ - 2 * r / κ) (s₀ + 2 * r / κ) := by
    rintro t ⟨ht, htE⟩
    have h1 := hc.lower t htE s₀ hs₀E
    have h2 : ‖c t - c s₀‖ ≤ 2 * r := by
      have ha : ‖c t - w‖ ≤ r := by simpa [dist_eq_norm] using ht
      have hb : ‖c s₀ - w‖ ≤ r := by simpa [dist_eq_norm] using hs₀
      calc ‖c t - c s₀‖ = ‖(c t - w) - (c s₀ - w)‖ := by ring_nf
        _ ≤ ‖c t - w‖ + ‖c s₀ - w‖ := norm_sub_le _ _
        _ ≤ 2 * r := by linarith
    have h3 : |t - s₀| ≤ 2 * r / κ := by
      rw [le_div_iff₀ hc.pos]; linarith
    rw [abs_le] at h3
    exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [Real.volume_Icc]
  congr 1
  ring

/-- **The tube estimate**: for `E ⊆ [a, b]` and `0 < r ≤ 1`, the tube of radius `r` around `c(E)`
has area `≤ 4π ((b - a) max(Λ, 1) + 2) r`. -/
theorem ChordArcOn.volume_tube_le (hc : ChordArcOn c E κ Λ) {a b : ℝ} (hab : a ≤ b)
    (hE : E ⊆ Icc a b) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    volume (curveTube c E r) ≤
      ENNReal.ofReal (4 * Real.pi * ((b - a) * max Λ 1 + 2) * r) := by
  classical
  set Λ₁ := max Λ 1 with hΛ₁
  have hΛ₁0 : 0 < Λ₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set h : ℝ := r / Λ₁ with hh
  have hh0 : 0 < h := div_pos hr hΛ₁0
  set N : ℕ := ⌈(b - a) / h⌉₊ with hN
  -- the grid cells and their chosen centres
  set J : ℕ → Set ℝ := fun k => Icc (a + k * h) (a + (k + 1) * h) with hJ
  set z : ℕ → ℂ := fun k => if hk : (E ∩ J k).Nonempty then c hk.some else 0 with hz
  have hcover : curveTube c E r ⊆ ⋃ k ∈ Finset.range (N + 1), ball (z k) (2 * r) := by
    intro w hw
    obtain ⟨t, htE, hwt⟩ := mem_iUnion₂.1 hw
    have htab := hE htE
    set k : ℕ := ⌊(t - a) / h⌋₊ with hk
    have hta : 0 ≤ (t - a) / h := div_nonneg (by linarith [htab.1]) hh0.le
    have hk1 : (k : ℝ) ≤ (t - a) / h := Nat.floor_le hta
    have hk2 : (t - a) / h < k + 1 := Nat.lt_floor_add_one _
    have htJ : t ∈ J k := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hh0).1 hk1; linarith
      · have := (div_lt_iff₀ hh0).1 hk2; linarith
    have hkN : k ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff, hk]
      refine Nat.floor_le_ceil _ |>.trans' (Nat.floor_le_floor ?_) |>.trans le_rfl
      exact div_le_div_of_nonneg_right (by linarith [htab.2]) hh0.le
    have hne : (E ∩ J k).Nonempty := ⟨t, htE, htJ⟩
    refine mem_iUnion₂.2 ⟨k, hkN, ?_⟩
    have hzk : z k = c hne.some := by simp [hz, hne]
    obtain ⟨hsE, hsJ⟩ := hne.some_mem
    have hts : |t - hne.some| ≤ h := by
      rw [abs_le]
      constructor
      · have := hsJ.2; have := htJ.1; linarith
      · have := hsJ.1; have := htJ.2; linarith
    have hcs : ‖c t - c hne.some‖ ≤ r := by
      calc ‖c t - c hne.some‖ ≤ Λ * |t - hne.some| := hc.upper t htE _ hsE
        _ ≤ Λ₁ * |t - hne.some| := by gcongr; exact le_max_left _ _
        _ ≤ Λ₁ * h := by gcongr
        _ = r := by rw [hh]; field_simp
    rw [mem_ball, hzk, dist_comm, dist_eq_norm]
    have hwt' : ‖c t - w‖ < r := by
      rw [mem_ball, dist_eq_norm] at hwt; rwa [norm_sub_rev]
    calc ‖c hne.some - w‖ = ‖(c t - w) - (c t - c hne.some)‖ := by ring_nf
      _ ≤ ‖c t - w‖ + ‖c t - c hne.some‖ := norm_sub_le _ _
      _ < 2 * r := by linarith
  have hNle : (N : ℝ) + 1 ≤ (b - a) * Λ₁ / r + 2 := by
    have h1 : (N : ℝ) < (b - a) / h + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hh0.le)
    have h2 : (b - a) / h = (b - a) * Λ₁ / r := by rw [hh]; field_simp
    linarith
  calc volume (curveTube c E r)
      ≤ volume (⋃ k ∈ Finset.range (N + 1), ball (z k) (2 * r)) := measure_mono hcover
    _ ≤ ∑ k ∈ Finset.range (N + 1), volume (ball (z k) (2 * r)) := measure_biUnion_finset_le _ _
    _ = ((N : ℝ≥0∞) + 1) * (ENNReal.ofReal (2 * r) ^ 2 * NNReal.pi) := by
        rw [Finset.sum_congr rfl (fun k _ => Complex.volume_ball (z k) (2 * r)), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ = ENNReal.ofReal (((N : ℝ) + 1) * ((2 * r) ^ 2 * Real.pi)) := by
        rw [ENNReal.ofReal_mul (p := (N : ℝ) + 1) (by positivity),
          ENNReal.ofReal_mul (p := (2 * r) ^ 2) (by positivity),
          ENNReal.ofReal_pow (by positivity)]
        congr 1
        · rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
        · congr 1
          rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
    _ ≤ ENNReal.ofReal (4 * Real.pi * ((b - a) * Λ₁ + 2) * r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((N : ℝ) + 1) * ((2 * r) ^ 2 * Real.pi)
            ≤ ((b - a) * Λ₁ / r + 2) * ((2 * r) ^ 2 * Real.pi) := by gcongr
          _ = 4 * Real.pi * ((b - a) * Λ₁ + 2 * r) * r := by field_simp; ring
          _ ≤ 4 * Real.pi * ((b - a) * Λ₁ + 2) * r :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
                (by positivity)) hr.le

/-- **Dyadic decomposition of the omitted kernel**:
`k_ε(z, w) ≤ ∑ₖ 2^{k+1}/ε · 1_{|z - w| ≤ ε/2^k}`. -/
theorem omitKernel_le_tsum {ε : ℝ} (hε : 0 < ε) (z w : ℂ) :
    omitKernel ε z w ≤ ∑' k : ℕ,
      (closedBall w (ε / 2 ^ k)).indicator (fun _ => ENNReal.ofReal (2 ^ (k + 1) / ε)) z := by
  unfold omitKernel
  split_ifs with hd
  · rcases eq_or_lt_of_le (dist_nonneg (x := z) (y := w)) with h0 | hpos
    · rw [← h0, inv_zero, ENNReal.ofReal_zero]; exact bot_le
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hpos).2 hd.le)
      (show (1 : ℝ) < 2 by norm_num)
    refine le_trans ?_ (le_tsum _ n)
    have hn1' : dist z w ≤ ε / 2 ^ n := by
      rw [le_div_iff₀ hpos] at hn1
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [indicator_of_mem (mem_closedBall.2 hn1')]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_lt_iff₀ hpos] at hn2
    rw [inv_le_comm₀ hpos (by positivity), inv_div, div_le_iff₀ (by positivity)]
    linarith
  · exact bot_le

/-- **Dyadic bound for the curve integral of the omitted kernel**: each shell contributes `8/κ`
on the tube of radius `2ε/2^k`. -/
theorem ChordArcOn.lintegral_omit_le_tsum (hc : ChordArcOn c E κ Λ) (hcm : Measurable c)
    {ε : ℝ} (hε : 0 < ε) (w : ℂ) :
    ∫⁻ t in E, omitKernel ε (c t) w ≤ ∑' k : ℕ,
      (curveTube c E (2 * (ε / 2 ^ k))).indicator (fun _ => ENNReal.ofReal (8 / κ)) w := by
  calc ∫⁻ t in E, omitKernel ε (c t) w
      ≤ ∫⁻ t in E, ∑' k : ℕ,
          (closedBall w (ε / 2 ^ k)).indicator (fun _ => ENNReal.ofReal (2 ^ (k + 1) / ε)) (c t) :=
        lintegral_mono fun t => omitKernel_le_tsum hε _ _
    _ = ∑' k : ℕ, ∫⁻ t in E,
          (closedBall w (ε / 2 ^ k)).indicator (fun _ => ENNReal.ofReal (2 ^ (k + 1) / ε)) (c t) :=
        lintegral_tsum fun k =>
          ((measurable_const.indicator measurableSet_closedBall).comp hcm).aemeasurable
    _ ≤ _ := by
        refine tsum_le_tsum fun k => ?_
        set r : ℝ := ε / 2 ^ k with hr
        have hr0 : 0 < r := by positivity
        have h1 : (fun t => (closedBall w r).indicator
            (fun _ => ENNReal.ofReal (2 ^ (k + 1) / ε)) (c t)) =
            (c ⁻¹' closedBall w r).indicator (fun _ => ENNReal.ofReal (2 ^ (k + 1) / ε)) := by
          funext t
          by_cases ht : c t ∈ closedBall w r
          · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ c ⁻¹' closedBall w r from ht)]
          · rw [indicator_of_notMem ht,
              indicator_of_notMem (show t ∉ c ⁻¹' closedBall w r from ht)]
        rw [h1, lintegral_indicator_const (hcm measurableSet_closedBall),
          Measure.restrict_apply (hcm measurableSet_closedBall)]
        by_cases hw : w ∈ curveTube c E (2 * r)
        · rw [indicator_of_mem hw]
          calc ENNReal.ofReal (2 ^ (k + 1) / ε) * volume (c ⁻¹' closedBall w r ∩ E)
              ≤ ENNReal.ofReal (2 ^ (k + 1) / ε) * ENNReal.ofReal (4 * r / κ) := by
                gcongr
                exact hc.volume_near_le w r
            _ = ENNReal.ofReal (8 / κ) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [hr]
                field_simp
                ring
        · rw [indicator_of_notMem hw]
          have he : c ⁻¹' closedBall w r ∩ E = ∅ := by
            refine eq_empty_of_forall_notMem fun t ⟨ht, htE⟩ => hw ?_
            refine mem_iUnion₂.2 ⟨t, htE, ?_⟩
            rw [mem_ball, dist_comm]
            exact lt_of_le_of_lt (mem_closedBall.1 ht) (by linarith)
          rw [he, measure_empty, mul_zero]

/-- Hölder's inequality on a set of finite area: `∫_T |f| ≤ ‖f‖_{3/2} |T|^{1/3}`. -/
theorem setLIntegral_enorm_le_eLpNorm {T : Set ℂ} {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ w in T, ‖f w‖ₑ ≤ eLpNorm f (3 / 2) volume * volume T ^ (1 / 3 : ℝ) := by
  have h1 : ∫⁻ w in T, ‖f w‖ₑ = eLpNorm f 1 (volume.restrict T) :=
    (eLpNorm_one_eq_lintegral_eNorm hf.restrict).symm
  rw [h1]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_three_halves hf.restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  have ht : (1 / (1 : ℝ≥0∞).toReal - 1 / ((3 : ℝ≥0∞) / 2).toReal) = 1 / 3 := by
    rw [ENNReal.toReal_div]
    norm_num
  rw [ht]
  gcongr
  exact Measure.restrict_le_self

/-- **The Hölder bound along a chord-arc curve**: for `E ⊆ [a, b]`, there is `K < ∞` with
`∫_E ∫ k_ε(c t, w) |f(w)| dA dt ≤ K ε^{1/3} ‖f‖_{3/2}` for all `0 < ε ≤ 1/2`. -/
theorem ChordArcOn.exists_lintegral_omit_mul_le (hc : ChordArcOn c E κ Λ) (hcm : Measurable c)
    {a b : ℝ} (hab : a ≤ b) (hE : E ⊆ Icc a b) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ f : ℂ → ℂ, Measurable f →
      ∫⁻ t in E, ∫⁻ w, omitKernel ε (c t) w * ‖f w‖ₑ ≤
        K * ENNReal.ofReal ε ^ (1 / 3 : ℝ) * eLpNorm f (3 / 2) volume := by
  set Ct : ℝ := 4 * Real.pi * ((b - a) * max Λ 1 + 2) with hCt
  have hCt0 : 0 ≤ Ct := by
    have : 0 ≤ (b - a) * max Λ 1 :=
      mul_nonneg (by linarith) (le_trans zero_le_one (le_max_right _ _))
    positivity
  set q : ℝ := (1 / 2 : ℝ) ^ (1 / 3 : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : ENNReal.ofReal q < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  set A : ℝ := (2 * Ct) ^ (1 / 3 : ℝ) with hA
  refine ⟨ENNReal.ofReal (8 / κ) * ENNReal.ofReal A * (1 - ENNReal.ofReal q)⁻¹,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne'), fun ε hε hε1 f hf => ?_⟩
  set T : ℕ → Set ℂ := fun k => curveTube c E (2 * (ε / 2 ^ k)) with hT
  have hTm : ∀ k, MeasurableSet (T k) := fun k => (isOpen_curveTube _ _ _).measurableSet
  have hvol : ∀ k, volume (T k) ^ (1 / 3 : ℝ) ≤
      ENNReal.ofReal A * ENNReal.ofReal ε ^ (1 / 3 : ℝ) * ENNReal.ofReal q ^ k := by
    intro k
    have hr0 : 0 < 2 * (ε / 2 ^ k) := by positivity
    have hr1 : 2 * (ε / 2 ^ k) ≤ 1 := by
      have : ε / 2 ^ k ≤ ε := div_le_self hε.le (one_le_pow₀ (by norm_num))
      linarith
    have h1 := hc.volume_tube_le hab hE hr0 hr1
    calc volume (T k) ^ (1 / 3 : ℝ)
        ≤ ENNReal.ofReal (Ct * (2 * (ε / 2 ^ k))) ^ (1 / 3 : ℝ) := by
          gcongr
      _ = ENNReal.ofReal A * ENNReal.ofReal ε ^ (1 / 3 : ℝ) * ENNReal.ofReal q ^ k := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg hε.le (by norm_num), ← ENNReal.ofReal_pow hq0,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2 : Ct * (2 * (ε / 2 ^ k)) = (2 * Ct) * ε * ((1 / 2 : ℝ) ^ k) := by
            rw [one_div_pow]
            field_simp
          rw [h2, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) hε.le, hA, hq, ← Real.rpow_natCast,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
            mul_comm (k : ℝ)]
  have hk1 : Measurable fun p : ℝ × ℂ => (c p.1, p.2) :=
    (hcm.comp measurable_fst).prodMk measurable_snd
  have hk2 : Measurable fun p : ℝ × ℂ => omitKernel ε (c p.1) p.2 :=
    (measurable_omitKernel ε).comp (f := fun p : ℝ × ℂ => (c p.1, p.2)) hk1
  have hk3 : ∀ w, Measurable fun t => omitKernel ε (c t) w := fun w =>
    (measurable_omitKernel ε).comp (f := fun t => (c t, w)) (hcm.prodMk measurable_const)
  have hmeas : Measurable fun p : ℝ × ℂ => omitKernel ε (c p.1) p.2 * ‖f p.2‖ₑ :=
    hk2.mul (hf.comp measurable_snd).eNorm
  calc ∫⁻ t in E, ∫⁻ w, omitKernel ε (c t) w * ‖f w‖ₑ
      = ∫⁻ w, ∫⁻ t in E, omitKernel ε (c t) w * ‖f w‖ₑ :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ w, (∫⁻ t in E, omitKernel ε (c t) w) * ‖f w‖ₑ := by
        refine lintegral_congr fun w => ?_
        exact lintegral_mul_const _ (hk3 w)
    _ ≤ ∫⁻ w, ∑' k : ℕ, (T k).indicator (fun w => ENNReal.ofReal (8 / κ) * ‖f w‖ₑ) w := by
        refine lintegral_mono fun w => ?_
        refine (mul_le_mul_of_nonneg_right (hc.lintegral_omit_le_tsum hcm hε w)
          (zero_le)).trans (le_of_eq ?_)
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun k => ?_
        by_cases hw : w ∈ T k
        · rw [indicator_of_mem hw, indicator_of_mem hw]
        · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_mul]
    _ = ∑' k : ℕ, ENNReal.ofReal (8 / κ) * ∫⁻ w in T k, ‖f w‖ₑ := by
        rw [lintegral_tsum fun k => ((hf.eNorm.const_mul _).indicator (hTm k)).aemeasurable]
        refine tsum_congr fun k => ?_
        rw [lintegral_indicator (hTm k), lintegral_const_mul _ hf.eNorm]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (8 / κ) * (eLpNorm f (3 / 2) volume *
          (ENNReal.ofReal A * ENNReal.ofReal ε ^ (1 / 3 : ℝ) * ENNReal.ofReal q ^ k)) := by
        refine tsum_le_tsum fun k => ?_
        gcongr
        refine (setLIntegral_enorm_le_eLpNorm hf.aestronglyMeasurable).trans ?_
        gcongr
        exact hvol k
    _ = ENNReal.ofReal (8 / κ) * ENNReal.ofReal A * (1 - ENNReal.ofReal q)⁻¹ *
          ENNReal.ofReal ε ^ (1 / 3 : ℝ) * eLpNorm f (3 / 2) volume := by
        simp_rw [← mul_assoc]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        ring

end PLaplaceGenus

#print axioms PLaplaceGenus.ChordArcOn.of_hasDerivWithinAt
#print axioms PLaplaceGenus.ChordArcOn.volume_near_le
#print axioms PLaplaceGenus.ChordArcOn.volume_tube_le
#print axioms PLaplaceGenus.ChordArcOn.exists_lintegral_omit_mul_le
