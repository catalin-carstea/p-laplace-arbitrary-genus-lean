import DegeneratePhaseRemainderPlanar
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Lemma 12, chart part: the planar inner/outer split with several critical points

In one chart: `Fφ` holomorphic on an open `U`, a smooth datum `w` with compact support in `U`, the
finite set `P` of critical points of `Fφ` in `tsupport w`, and the standard local bounds
`|1/Fφ'| ≤ c ρ^{1-D}`, `|(1/Fφ')'| ≤ c ρ^{-D}` where `ρ = min (1, dist (·, P))` (the paper's "`r`
is the coordinate distance to the centre on the critical disks and `r = 1` off the disks").

* `distP P z = min (1, min_{q ∈ P} |z - q|)`.
* `cutoffP P R = 1 - ∑_{p ∈ P} β((z - p)/R)` with a fixed bump `β` (`1` on the unit ball, `0` off
  the ball of radius `2`): the cutoff `χ` of the proof.
* `planar_split` : for every `A ≥ 1` and `|k|` large, with `R = A |k|^{-1/D}`,
  `g = χ w`, `v = g/(k Fφ')`: `v` is smooth, `E_k g = ∂(E_k v) - E_k ∂v` on `U`,
  `‖v‖_{3/2} ≤ K₁ |k|⁻¹ R^{7/3-D}`, `‖∂v‖_1 ≤ K₂ |k|⁻¹ R^{2-D}`, `‖w - g‖_1 ≤ c₀ R²`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Topology ComplexConjugate ENNReal ContDiff
open TauCeti

noncomputable section

namespace PLaplaceGenus

namespace DegeneratePhase

/-! ### The capped distance to a finite set -/

/-- `min (1, min_{q ∈ P} |z - q|)`. -/
def distP (P : Finset ℂ) (z : ℂ) : ℝ :=
  (insert (1 : ℝ) (P.image fun q => ‖z - q‖)).min' (Finset.insert_nonempty _ _)

theorem distP_le_one (P : Finset ℂ) (z : ℂ) : distP P z ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem distP_le {P : Finset ℂ} {q : ℂ} (hq : q ∈ P) (z : ℂ) : distP P z ≤ ‖z - q‖ :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))

theorem distP_cases (P : Finset ℂ) (z : ℂ) :
    distP P z = 1 ∨ ∃ q ∈ P, distP P z = ‖z - q‖ := by
  have h := Finset.min'_mem (insert (1 : ℝ) (P.image fun q => ‖z - q‖))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.1 h with h | h
  · exact Or.inl h
  · obtain ⟨q, hq, hq'⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨q, hq, hq'.symm⟩

theorem le_distP {P : Finset ℂ} {z : ℂ} {R : ℝ} (hR : R ≤ 1) (h : ∀ q ∈ P, R ≤ ‖z - q‖) :
    R ≤ distP P z := by
  rcases distP_cases P z with h1 | ⟨q, hq, h1⟩
  · rw [h1]; exact hR
  · rw [h1]; exact h q hq

theorem distP_pos {P : Finset ℂ} {z : ℂ} (hz : z ∉ P) : 0 < distP P z := by
  rcases distP_cases P z with h1 | ⟨q, hq, h1⟩
  · rw [h1]; exact one_pos
  · rw [h1]
    exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hq))

/-- **The radial majorant**: on the region where every `|z - q| ≥ R` and `z ∈ S`,
`ρ^s ≤ ∑_q |z - q|^s 1_{|z-q| ≥ R} + 1_S`. -/
theorem distP_rpow_le_tails {P : Finset ℂ} {z : ℂ} {R s : ℝ} (hR : 0 < R)
    {S : Set ℂ} (hzS : z ∈ S) (h : ∀ q ∈ P, R ≤ ‖z - q‖) :
    distP P z ^ s ≤ ∑ q ∈ P, tail s R ‖z - q‖ + S.indicator 1 z := by
  have hnn : 0 ≤ ∑ q ∈ P, tail s R ‖z - q‖ :=
    Finset.sum_nonneg fun q _ => tail_nonneg hR.le _
  rcases distP_cases P z with h1 | ⟨q, hq, h1⟩
  · rw [h1, Real.one_rpow, indicator_of_mem hzS, Pi.one_apply]
    linarith
  · rw [h1, ← tail_of_le (h q hq)]
    have : 0 ≤ S.indicator (1 : ℂ → ℝ) z := indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 := Finset.single_le_sum (f := fun q => tail s R ‖z - q‖)
      (fun q _ => tail_nonneg hR.le _) hq
    linarith

/-! ### The cutoff -/

/-- The fixed bump: `1` on the closed unit ball, support the open ball of radius `2`. -/
def bump : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- **The cutoff** `χ = 1 - ∑_{p ∈ P} β((z - p)/R)`. -/
def cutoffP (P : Finset ℂ) (R : ℝ) (z : ℂ) : ℝ := 1 - ∑ p ∈ P, bump ((z - p) / (R : ℂ))

theorem contDiff_cutoffP (P : Finset ℂ) (R : ℝ) : ContDiff ℝ ∞ (cutoffP P R) := by
  unfold cutoffP
  refine contDiff_const.sub (ContDiff.sum fun p _ => ?_)
  exact bump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem norm_bump_div_le (p z : ℂ) (R : ℝ) :
    bump ((z - p) / (R : ℂ)) ≤ 1 := bump.le_one

theorem bump_div_eq_zero {p z : ℂ} {R : ℝ} (hR : 0 < R) (h : 2 * R ≤ ‖z - p‖) :
    bump ((z - p) / (R : ℂ)) = 0 := by
  refine bump.zero_of_le_dist ?_
  rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
    le_div_iff₀ hR]
  exact h

theorem bump_div_eq_one {p z : ℂ} {R : ℝ} (hR : 0 < R) (h : ‖z - p‖ ≤ R) :
    bump ((z - p) / (R : ℂ)) = 1 := by
  refine bump.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le,
    div_le_iff₀ hR]
  exact h.trans_eq (by simp [bump])

theorem abs_cutoffP_le (P : Finset ℂ) (R : ℝ) (z : ℂ) : |cutoffP P R z| ≤ 1 + P.card := by
  unfold cutoffP
  have h0 : 0 ≤ ∑ p ∈ P, bump ((z - p) / (R : ℂ)) := Finset.sum_nonneg fun p _ => bump.nonneg
  have h1 : ∑ p ∈ P, bump ((z - p) / (R : ℂ)) ≤ P.card := by
    have := Finset.sum_le_sum (s := P) fun p _ => norm_bump_div_le p z R
    simpa using this
  rw [abs_le]
  constructor <;> linarith

/-- `1 - χ` is supported in the disks of radius `2R`. -/
theorem abs_one_sub_cutoffP_le {P : Finset ℂ} {R : ℝ} (hR : 0 < R) (z : ℂ) :
    |1 - cutoffP P R z| ≤ ∑ p ∈ P, (ball p (2 * R)).indicator 1 z := by
  unfold cutoffP
  rw [sub_sub_cancel, abs_of_nonneg (Finset.sum_nonneg fun p _ => bump.nonneg)]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hz : z ∈ ball p (2 * R)
  · rw [indicator_of_mem hz, Pi.one_apply]
    exact bump.le_one
  · rw [indicator_of_notMem hz, bump_div_eq_zero hR]
    rw [mem_ball, dist_eq_norm, not_lt] at hz
    exact hz

/-- `χ` vanishes near the critical points, for `4R` below their separation. -/
theorem cutoffP_eq_zero {P : Finset ℂ} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4 * R ≤ ‖p - q‖) {p z : ℂ} (hp : p ∈ P)
    (hz : ‖z - p‖ ≤ R) : cutoffP P R z = 0 := by
  unfold cutoffP
  rw [Finset.sum_eq_single p (fun q hq hqp => bump_div_eq_zero hR ?_) (fun h => absurd hp h),
    bump_div_eq_one hR hz, sub_self]
  have h1 := hsep p hp q hq (Ne.symm hqp)
  have h2 : ‖p - q‖ ≤ ‖z - q‖ + ‖z - p‖ := by
    calc ‖p - q‖ = ‖(z - q) - (z - p)‖ := by ring_nf
      _ ≤ ‖z - q‖ + ‖z - p‖ := norm_sub_le _ _
  linarith

/-! ### Derivative bounds -/

theorem norm_dz_le_of_hasFDerivAt {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ} (h : HasFDerivAt f L z) :
    ‖dz f z‖ ≤ ‖L‖ := by
  have e : dz f z = (2 : ℂ)⁻¹ * (L 1 - I * L I) := by
    simp [dz, wirtingerDeriv_apply, h.fderiv]
  rw [e, norm_mul, norm_inv, Complex.norm_two]
  have h1 : ‖L 1‖ ≤ ‖L‖ := (L.le_opNorm 1).trans (by simp)
  have h2 : ‖I * L I‖ ≤ ‖L‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact (L.le_opNorm I).trans (by simp)
  have := norm_sub_le (L 1) (I * L I)
  linarith

theorem exists_bound_fderiv_bump : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, ‖fderiv ℝ bump x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (bump.contDiff (n := 1)).continuous_fderiv one_ne_zero |>.bounded_above_of_compact_support
    (bump.hasCompactSupport.fderiv (𝕜 := ℝ))
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

theorem fderiv_bump_eq_zero {x : ℂ} (hx : 2 < ‖x‖) : fderiv ℝ bump x = 0 := by
  have hmem : {y : ℂ | (2 : ℝ) < ‖y‖} ∈ 𝓝 x :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hx
  have hev : (bump : ℂ → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hmem] with y hy
    exact bump.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt (by simpa [bump] using hy))
  rw [hev.fderiv_eq, fderiv_const_apply]

theorem div_eq_smul (z p : ℂ) (R : ℝ) : (z - p) / (R : ℂ) = R⁻¹ • (z - p) := by
  rw [Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]

theorem hasFDerivAt_cutoffP (P : Finset ℂ) (R : ℝ) (z : ℂ) :
    HasFDerivAt (cutoffP P R) (-∑ p ∈ P, (fderiv ℝ bump (R⁻¹ • (z - p))).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
  have h : ∀ p ∈ P, HasFDerivAt (fun z : ℂ => bump ((z - p) / (R : ℂ)))
      ((fderiv ℝ bump (R⁻¹ • (z - p))).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z := by
    intro p _
    have hτ : HasFDerivAt (fun z : ℂ => R⁻¹ • (z - p)) (R⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).sub_const p).const_smul R⁻¹
    have hb := ((bump.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • (z - p))).hasFDerivAt
    have e : (fun z : ℂ => bump ((z - p) / (R : ℂ))) = (⇑bump) ∘ fun z : ℂ => R⁻¹ • (z - p) := by
      funext z; simp only [Function.comp_apply, div_eq_smul]
    rw [e]
    exact hb.comp z hτ
  unfold cutoffP
  exact (HasFDerivAt.fun_sum h).const_sub 1

/-- `|∂χ| ≤ 2 |P| C_β / ρ`. -/
theorem norm_dz_cutoffP_le {P : Finset ℂ} {R Cβ : ℝ} (hR : 0 < R) (hCβ : 0 ≤ Cβ)
    (hb : ∀ x : ℂ, ‖fderiv ℝ bump x‖ ≤ Cβ) {z : ℂ} (hz : z ∉ P) :
    ‖dz (fun u => (cutoffP P R u : ℂ)) z‖ ≤ 2 * P.card * Cβ / distP P z := by
  have hρ := distP_pos hz
  have hd : HasFDerivAt (fun u => (cutoffP P R u : ℂ)) (Complex.ofRealCLM.comp
      (-∑ p ∈ P, (fderiv ℝ bump (R⁻¹ • (z - p))).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hasFDerivAt_cutoffP P R z)
  refine (norm_dz_le_of_hasFDerivAt hd).trans ?_
  have hcomp : ∀ L : ℂ →L[ℝ] ℝ, ‖Complex.ofRealCLM.comp L‖ ≤ ‖L‖ := fun L =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      simpa using L.le_opNorm v
  refine (hcomp _).trans ?_
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ P, ‖(fderiv ℝ bump (R⁻¹ • (z - p))).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖ ≤ 2 * Cβ / distP P z := by
    intro p hp
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hid : ‖R⁻¹ • ContinuousLinearMap.id ℝ ℂ‖ ≤ R⁻¹ := by
      refine (norm_smul_le (R⁻¹) (ContinuousLinearMap.id ℝ ℂ)).trans ?_
      rw [Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
      exact mul_le_of_le_one_right (inv_nonneg.2 hR.le) ContinuousLinearMap.norm_id_le
    by_cases hzp : 2 * R < ‖z - p‖
    · rw [fderiv_bump_eq_zero, norm_zero, zero_mul]
      · positivity
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), ← div_eq_inv_mul,
          lt_div_iff₀ hR]
        linarith
    · push Not at hzp
      have h1 : distP P z ≤ 2 * R := (distP_le hp z).trans hzp
      calc ‖fderiv ℝ bump (R⁻¹ • (z - p))‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ ℂ‖
          ≤ Cβ * R⁻¹ := mul_le_mul (hb _) hid (norm_nonneg _) hCβ
        _ ≤ 2 * Cβ / distP P z := by
            rw [div_eq_mul_inv, mul_comm 2, mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hCβ
            rw [← div_eq_mul_inv, le_div_iff₀ hρ, ← div_eq_inv_mul, div_le_iff₀ hR]
            linarith
  calc ∑ p ∈ P, ‖(fderiv ℝ bump (R⁻¹ • (z - p))).comp (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)‖
      ≤ ∑ _p ∈ P, 2 * Cβ / distP P z := Finset.sum_le_sum hterm
    _ = 2 * P.card * Cβ / distP P z := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ### Translated radial tails -/

theorem eLpNorm_translate {φ : ℂ → ℂ} (hφ : AEStronglyMeasurable φ volume) (q : ℂ) (r : ℝ≥0∞) :
    eLpNorm (fun z => φ (z - q)) r volume = eLpNorm φ r volume :=
  eLpNorm_comp_measurePreserving (f := fun z => z - q) hφ (measurePreserving_sub_right volume q)

theorem eLpNorm_tail_three_halves {D R : ℝ} (hD : 7 / 3 < D) (hR : 0 < R) (q : ℂ) :
    eLpNorm (fun z => ((tail (1 - D) R ‖z - q‖ : ℝ) : ℂ)) (3 / 2) volume ≤
      ENNReal.ofReal ((2 * Real.pi / (-((1 - D) * (3 / 2) + 2))) ^ (2 / 3 : ℝ) *
        R ^ (7 / 3 - D)) := by
  have hm : AEStronglyMeasurable (fun z : ℂ => ((tail (1 - D) R ‖z‖ : ℝ) : ℂ)) volume :=
    (continuous_ofReal.measurable.comp ((measurable_tail _ _).comp measurable_norm)).aestronglyMeasurable
  rw [eLpNorm_translate hm q]
  have h := eLpNorm_three_halves_le_of_tail hm zero_le_one (s := 1 - D) (by linarith) hR
    fun z => by simp [Real.norm_of_nonneg (tail_nonneg hR.le _)]
  rw [one_mul, show 1 - D + 4 / 3 = 7 / 3 - D by ring] at h
  exact h

theorem eLpNorm_tail_one {D R : ℝ} (hD : 2 < D) (hR : 0 < R) (q : ℂ) :
    eLpNorm (fun z => ((tail (-D) R ‖z - q‖ : ℝ) : ℂ)) 1 volume ≤
      ENNReal.ofReal (2 * Real.pi / (D - 2) * R ^ (2 - D)) := by
  have hm : AEStronglyMeasurable (fun z : ℂ => ((tail (-D) R ‖z‖ : ℝ) : ℂ)) volume :=
    (continuous_ofReal.measurable.comp ((measurable_tail _ _).comp measurable_norm)).aestronglyMeasurable
  rw [eLpNorm_translate hm q]
  have h := eLpNorm_one_le_of_tail hm zero_le_one (s := -D) (by linarith) hR
    fun z => by simp [Real.norm_of_nonneg (tail_nonneg hR.le _)]
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [show -D + 2 = 2 - D by ring, show -(2 - D) = D - 2 by ring]
  ring

/-! ### Pointwise bounds at a general radius and measurability -/

/-- `ibpForm_bounds` with the radius `|z|` replaced by an arbitrary `r > 0`. -/
theorem ibpForm_bounds_r {F g : ℂ → ℂ} {k z : ℂ} {M M₁ c D r : ℝ} (hr : 0 < r)
    (hg : DifferentiableAt ℝ g z) (hinv : DifferentiableAt ℂ (fun w => (deriv F w)⁻¹) z)
    (hgM : ‖g z‖ ≤ M) (hgM₁ : ‖dz g z‖ ≤ M₁ * r⁻¹)
    (hc1 : ‖(deriv F z)⁻¹‖ ≤ c * r ^ (1 - D))
    (hc2 : ‖deriv (fun w => (deriv F w)⁻¹) z‖ ≤ c * r ^ (-D)) (hM : 0 ≤ M) (hM₁ : 0 ≤ M₁) :
    DifferentiableAt ℝ (ibpForm F g k) z ∧
    ‖ibpForm F g k z‖ ≤ ‖k‖⁻¹ * (M * c) * r ^ (1 - D) ∧
    ‖dz (ibpForm F g k) z‖ ≤ ‖k‖⁻¹ * ((M₁ + M) * c) * r ^ (-D) := by
  have hinvR : DifferentiableAt ℝ (fun w => (deriv F w)⁻¹) z := hinv.restrictScalars ℝ
  have hcR : DifferentiableAt ℝ (fun w => k⁻¹ * (deriv F w)⁻¹) z :=
    (differentiableAt_const _).mul hinvR
  have hdiff : DifferentiableAt ℝ (ibpForm F g k) z := hg.mul hcR
  refine ⟨hdiff, ?_, ?_⟩
  · unfold ibpForm
    rw [norm_mul, norm_mul, norm_inv]
    calc ‖g z‖ * (‖k‖⁻¹ * ‖(deriv F z)⁻¹‖) ≤ M * (‖k‖⁻¹ * (c * r ^ (1 - D))) := by
          gcongr
      _ = _ := by ring
  · have hd : dz (fun w => k⁻¹ * (deriv F w)⁻¹) z = k⁻¹ * deriv (fun w => (deriv F w)⁻¹) z := by
      rw [dz_of_differentiableAt (hinv.const_mul _), deriv_const_mul _ hinv]
    have hD : dz (ibpForm F g k) z =
        g z * (k⁻¹ * deriv (fun w => (deriv F w)⁻¹) z) + dz g z * (k⁻¹ * (deriv F z)⁻¹) := by
      unfold ibpForm
      rw [dz_mul hg hcR, hd]
    rw [hD]
    have hr' : r ^ (1 - D) * r⁻¹ = r ^ (-D) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr]; ring_nf
    have hc : 0 ≤ c := by
      have := (norm_nonneg _).trans hc1
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hr _)
    calc ‖g z * (k⁻¹ * deriv (fun w => (deriv F w)⁻¹) z) + dz g z * (k⁻¹ * (deriv F z)⁻¹)‖
        ≤ ‖g z‖ * (‖k‖⁻¹ * ‖deriv (fun w => (deriv F w)⁻¹) z‖) +
            ‖dz g z‖ * (‖k‖⁻¹ * ‖(deriv F z)⁻¹‖) := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          simp [norm_inv]
      _ ≤ M * (‖k‖⁻¹ * (c * r ^ (-D))) + M₁ * r⁻¹ * (‖k‖⁻¹ * (c * r ^ (1 - D))) := by
          gcongr
      _ = ‖k‖⁻¹ * ((M₁ + M) * c) * r ^ (-D) := by
          rw [← hr']; ring

theorem measurable_dz' (f : ℂ → ℂ) : Measurable (dz f) := by
  have e : dz f = fun z => (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) :=
    funext fun z => by simp [dz, wirtingerDeriv_apply]
  rw [e]
  exact measurable_const.mul ((measurable_fderiv_apply_const ℝ f 1).sub
    (measurable_const.mul (measurable_fderiv_apply_const ℝ f I)))

theorem measurable_ibpForm {F g : ℂ → ℂ} (hg : Measurable g) (k : ℂ) :
    Measurable (ibpForm F g k) :=
  hg.mul (measurable_const.mul (measurable_deriv F).inv)

/-! ### `L^p` bounds from the radial majorant -/

/-- The majorant `∑_q |z - q|^s 1_{|z-q| ≥ R} + 1_K`. -/
def majorant (P : Finset ℂ) (K : Set ℂ) (s R : ℝ) (z : ℂ) : ℝ :=
  ∑ q ∈ P, tail s R ‖z - q‖ + K.indicator 1 z

theorem majorant_nonneg (P : Finset ℂ) (K : Set ℂ) (s : ℝ) {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    0 ≤ majorant P K s R z :=
  add_nonneg (Finset.sum_nonneg fun _ _ => tail_nonneg hR _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

/-- The constant `‖1_K‖_p`. -/
def indConst (K : Set ℂ) (p : ℝ≥0∞) : ℝ :=
  (eLpNorm (K.indicator fun _ => (1 : ℂ)) p volume).toReal

theorem eLpNorm_le_of_majorant {P : Finset ℂ} {K : Set ℂ} (hK : IsCompact K) {s R a T : ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hR : 0 ≤ R) (ha : 0 ≤ a) (hT : 0 ≤ T) {v : ℂ → ℂ}
    (hvm : AEStronglyMeasurable v volume) (hv : ∀ z, ‖v z‖ ≤ a * majorant P K s R z)
    (htail : ∀ q : ℂ, eLpNorm (fun z => ((tail s R ‖z - q‖ : ℝ) : ℂ)) p volume ≤
      ENNReal.ofReal T) :
    eLpNorm v p volume ≤ ENNReal.ofReal (a * (P.card * T + indConst K p)) := by
  set φ : ℂ → ℂ := (a : ℂ) • ((∑ q ∈ P, fun z => ((tail s R ‖z - q‖ : ℝ) : ℂ)) +
    K.indicator fun _ => (1 : ℂ)) with hφ
  have hφz : ∀ z, φ z = ((a * majorant P K s R z : ℝ) : ℂ) := by
    intro z
    simp only [hφ, majorant, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
    by_cases hz : z ∈ K
    · simp [indicator_of_mem hz]
    · simp [indicator_of_notMem hz]
  have h1 : eLpNorm v p volume ≤ eLpNorm φ p volume := by
    refine eLpNorm_mono hvm fun z => ?_
    rw [hφz, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ha (majorant_nonneg _ _ _ hR _))]
    exact hv z
  have hind : eLpNorm (K.indicator fun _ => (1 : ℂ)) p volume = ENNReal.ofReal (indConst K p) :=
    (ENNReal.ofReal_toReal (memLp_indicator_const p hK.measurableSet.nullMeasurableSet (1 : ℂ)
      (Or.inr hK.measure_lt_top.ne)).eLpNorm_ne_top).symm
  have h2 : eLpNorm φ p volume ≤ ‖(a : ℂ)‖ₑ * (∑ _q ∈ P, ENNReal.ofReal T +
      ENNReal.ofReal (indConst K p)) := by
    rw [hφ, eLpNorm_const_smul]
    gcongr
    refine (eLpNorm_add_le hp).trans ?_
    rw [hind]
    gcongr
    exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun q _ => htail q)
  refine h1.trans (h2.trans (le_of_eq ?_))
  have hI : 0 ≤ indConst K p := ENNReal.toReal_nonneg
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hT) hI,
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ha, ← ENNReal.ofReal_mul ha]

/-! ### The removed part `w - χ w` -/

theorem eLpNorm_sub_cutoff_le {P : Finset ℂ} {w : ℂ → ℂ} {Mw R : ℝ} (hR : 0 < R)
    (hwc : Continuous w) (hMw : ∀ z, ‖w z‖ ≤ Mw) :
    eLpNorm (fun z => w z - (cutoffP P R z : ℂ) * w z) 1 volume ≤
      ENNReal.ofReal (4 * Real.pi * P.card * Mw * R ^ 2) := by
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw 0)
  set ι0 : ℂ → ℝ := (ball (0 : ℂ) (2 * R)).indicator fun _ => Mw with hι0
  have hι0nn : ∀ z, 0 ≤ ι0 z := fun z => indicator_nonneg (fun _ _ => hMw0) z
  have hι0m : Measurable ι0 := measurable_const.indicator measurableSet_ball
  set h0 : ℂ → ℂ := fun z => ((ι0 z : ℝ) : ℂ) with hh0
  have hh0m : Measurable h0 := Complex.measurable_ofReal.comp hι0m
  have hh0b : eLpNorm h0 1 volume ≤ ENNReal.ofReal (4 * Real.pi * Mw * R ^ 2) := by
    refine inner_eLpNorm_one_le hh0m.aestronglyMeasurable hMw0 hR (fun z => ?_) (fun z hz => ?_)
    · rw [hh0, Complex.norm_real, Real.norm_of_nonneg (hι0nn z)]
      by_cases h : z ∈ ball (0 : ℂ) (2 * R)
      · rw [hι0, indicator_of_mem h]
      · rw [hι0, indicator_of_notMem h]; exact hMw0
    · have h : z ∉ ball (0 : ℂ) (2 * R) := by
        rw [mem_ball, dist_zero_right, not_lt]; exact hz.le
      simp [hh0, hι0, indicator_of_notMem h]
  set φ : ℂ → ℂ := ∑ q ∈ P, fun z => h0 (z - q) with hφ
  have hle : ∀ z, ‖w z - (cutoffP P R z : ℂ) * w z‖ ≤ ‖φ z‖ := by
    intro z
    have hφz : φ z = ((∑ q ∈ P, ι0 (z - q) : ℝ) : ℂ) := by
      simp [hφ, hh0, Finset.sum_apply]
    rw [hφz, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun q _ => hι0nn _),
      show w z - (cutoffP P R z : ℂ) * w z = ((1 - cutoffP P R z : ℝ) : ℂ) * w z by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |1 - cutoffP P R z| * ‖w z‖
        ≤ (∑ p ∈ P, (ball p (2 * R)).indicator 1 z) * Mw :=
          mul_le_mul (abs_one_sub_cutoffP_le hR z) (hMw z) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
      _ = ∑ q ∈ P, ι0 (z - q) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases h : z ∈ ball q (2 * R)
          · have h' : z - q ∈ ball (0 : ℂ) (2 * R) := by
              rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
            rw [indicator_of_mem h, hι0, indicator_of_mem h', Pi.one_apply, one_mul]
          · have h' : z - q ∉ ball (0 : ℂ) (2 * R) := by
              rwa [mem_ball, dist_zero_right, ← dist_eq_norm]
            rw [indicator_of_notMem h, hι0, indicator_of_notMem h', zero_mul]
  have hm : AEStronglyMeasurable (fun z => w z - (cutoffP P R z : ℂ) * w z) volume :=
    (hwc.sub ((Complex.continuous_ofReal.comp
      ((contDiff_cutoffP P R).continuous)).mul hwc)).aestronglyMeasurable
  refine (eLpNorm_mono hm hle).trans ((eLpNorm_sum_le le_rfl).trans ?_)
  have ht : ∀ q ∈ P, eLpNorm (fun z => h0 (z - q)) 1 volume ≤
      ENNReal.ofReal (4 * Real.pi * Mw * R ^ 2) := fun q _ => by
    rw [eLpNorm_translate hh0m.aestronglyMeasurable q]; exact hh0b
  refine (Finset.sum_le_sum ht).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]
  congr 1
  ring

/-- Separation radius of a finite set. -/
theorem exists_sep (P : Finset ℂ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4 * s ≤ ‖p - q‖ := by
  rcases P.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun p hp q hq hpq => ?_⟩
    have : (p, q) ∈ P.offDiag := Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩
    rw [h] at this
    simp at this
  · obtain ⟨x, hx, hmin⟩ := P.offDiag.exists_min_image (fun x => ‖x.1 - x.2‖) h
    obtain ⟨-, -, hx12⟩ := Finset.mem_offDiag.1 hx
    have hpos : 0 < ‖x.1 - x.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hx12)
    refine ⟨min 1 (‖x.1 - x.2‖ / 4), lt_min one_pos (by positivity), min_le_left _ _,
      fun p hp q hq hpq => ?_⟩
    have h1 := hmin (p, q) (Finset.mem_offDiag.2 ⟨hp, hq, hpq⟩)
    have h2 := min_le_right 1 (‖x.1 - x.2‖ / 4)
    simp only at h1
    linarith

/-! ### The planar split at a fixed radius -/

theorem one_le_three_halves' : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
  norm_num

/-- The cut-off datum `g = χ w`. -/
def cutData (P : Finset ℂ) (R : ℝ) (w : ℂ → ℂ) (z : ℂ) : ℂ := (cutoffP P R z : ℂ) * w z

/-- **Planar split at a fixed radius `R`.** `F` holomorphic on the open `U`; `w` smooth, vanishing
off the compact `K ⊆ U`, with `|w| ≤ Mw`, `|∂w| ≤ Mw'`; off the finite set `P`, on `K`,
`F' ≠ 0`, `|1/F'| ≤ c ρ^{1-D}`, `|(1/F')'| ≤ c ρ^{-D}` (`ρ = distP P`); `4R` below the separation
of `P`. Then `v = χ w / (k F')` is smooth on `U`, vanishes near every point off `K`, satisfies
(ibp) everywhere, and obeys the explicit `L^{3/2}`, `L¹` and removed-part bounds. -/
theorem planar_split_fixed {F w : ℂ → ℂ} {U K : Set ℂ} {P : Finset ℂ} {D c Mw Mw' Cβ R : ℝ}
    {k : ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hw : ContDiff ℝ ∞ w) (hwK : ∀ z, z ∉ K → w z = 0)
    (hMw : ∀ z, ‖w z‖ ≤ Mw) (hMw' : ∀ z, ‖dz w z‖ ≤ Mw') (hD : 7 / 3 < D) (hc : 0 ≤ c)
    (hcrit : ∀ z ∈ K, z ∉ P → deriv F z ≠ 0 ∧ ‖(deriv F z)⁻¹‖ ≤ c * distP P z ^ (1 - D) ∧
      ‖deriv (fun u => (deriv F u)⁻¹) z‖ ≤ c * distP P z ^ (-D))
    (hCβ : 0 ≤ Cβ) (hb : ∀ x : ℂ, ‖fderiv ℝ bump x‖ ≤ Cβ)
    (hR : 0 < R) (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4 * R ≤ ‖p - q‖) (hk : k ≠ 0) :
    ContDiffOn ℝ ∞ (ibpForm F (cutData P R w) k) U ∧
    (∀ z, z ∉ K → ibpForm F (cutData P R w) k =ᶠ[𝓝 z] 0) ∧
    (∀ z, phase F k z * cutData P R w z =
      dz (fun u => phase F k u * ibpForm F (cutData P R w) k u) z -
        phase F k z * dz (ibpForm F (cutData P R w) k) z) ∧
    eLpNorm (ibpForm F (cutData P R w) k) (3 / 2) volume ≤
      ENNReal.ofReal (‖k‖⁻¹ * ((1 + P.card) * Mw * c) *
        (P.card * ((2 * Real.pi / (-((1 - D) * (3 / 2) + 2))) ^ (2 / 3 : ℝ) * R ^ (7 / 3 - D)) +
          indConst K (3 / 2))) ∧
    eLpNorm (dz (ibpForm F (cutData P R w) k)) 1 volume ≤
      ENNReal.ofReal (‖k‖⁻¹ * ((2 * P.card * Cβ * Mw + (1 + P.card) * Mw' + (1 + P.card) * Mw) * c) *
        (P.card * (2 * Real.pi / (D - 2) * R ^ (2 - D)) + indConst K 1)) ∧
    eLpNorm (fun z => w z - cutData P R w z) 1 volume ≤
      ENNReal.ofReal (4 * Real.pi * P.card * Mw * R ^ 2) := by
  set g := cutData P R w with hgdef
  set v := ibpForm F g k with hvdef
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw 0)
  have hMw'0 : 0 ≤ Mw' := (norm_nonneg _).trans (hMw' 0)
  have hχ : ContDiff ℝ ∞ (fun u => (cutoffP P R u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_cutoffP P R)
  have hg : ContDiff ℝ ∞ g := hχ.mul hw
  set O : Set ℂ := Kᶜ ∪ ⋃ q ∈ P, ball q R with hO
  have hOo : IsOpen O := hK.isClosed.isOpen_compl.union (isOpen_biUnion fun q _ => isOpen_ball)
  have hgO : ∀ z ∈ O, g z = 0 := by
    intro z hz
    rcases hz with hz | hz
    · simp [hgdef, cutData, hwK z hz]
    · obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
      rw [mem_ball, dist_eq_norm] at hzq
      simp [hgdef, cutData, cutoffP_eq_zero hR hsep hq hzq.le]
  have hvO : ∀ z ∈ O, v =ᶠ[𝓝 z] 0 := fun z hz =>
    Filter.eventually_of_mem (hOo.mem_nhds hz) fun u hu => by simp [hvdef, ibpForm, hgO u hu]
  have hdvO : ∀ z ∈ O, dz v z = 0 := fun z hz => by
    rw [dz_congr (hvO z hz)]; simp [dz]
  have hnotO : ∀ z, z ∉ O → z ∈ K ∧ ∀ q ∈ P, R ≤ ‖z - q‖ := by
    intro z hz
    simp only [hO, mem_union, mem_compl_iff, mem_iUnion₂, mem_ball, dist_eq_norm] at hz
    push Not at hz
    exact hz
  set M₁ : ℝ := 2 * P.card * Cβ * Mw + (1 + P.card) * Mw' with hM₁
  have hpt : ∀ z, z ∉ O → DifferentiableAt ℂ F z ∧ deriv F z ≠ 0 ∧ ContDiffAt ℝ ∞ v z ∧
      ‖v z‖ ≤ ‖k‖⁻¹ * ((1 + P.card) * Mw * c) * distP P z ^ (1 - D) ∧
      ‖dz v z‖ ≤ ‖k‖⁻¹ * ((M₁ + (1 + P.card) * Mw) * c) * distP P z ^ (-D) := by
    intro z hz
    obtain ⟨hzK, hzP⟩ := hnotO z hz
    have hzP' : z ∉ P := fun h => by have := hzP z h; simp at this; linarith
    obtain ⟨hne, hc1, hc2⟩ := hcrit z hzK hzP'
    have hρ := distP_pos hzP'
    have hρ1 := distP_le_one P z
    have hFd : DifferentiableAt ℂ F z := hF.differentiableAt (hU.mem_nhds (hKU hzK))
    have han : AnalyticAt ℂ (deriv F) z := ((hF.analyticOnNhd hU) z (hKU hzK)).deriv
    have hinv : DifferentiableAt ℂ (fun u => (deriv F u)⁻¹) z := han.differentiableAt.inv hne
    have hgM : ‖g z‖ ≤ (1 + P.card) * Mw := by
      simp only [hgdef, cutData, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (abs_cutoffP_le P R z) (hMw z) (norm_nonneg _) (by positivity)
    have hχd : DifferentiableAt ℝ (fun u => (cutoffP P R u : ℂ)) z :=
      hχ.differentiable (by simp) z
    have hwd : DifferentiableAt ℝ w z := hw.differentiable (by simp) z
    have hgd : DifferentiableAt ℝ g z := hχd.mul hwd
    have hdg : dz g z = (cutoffP P R z : ℂ) * dz w z +
        dz (fun u => (cutoffP P R u : ℂ)) z * w z := dz_mul hχd hwd
    have hgM₁ : ‖dz g z‖ ≤ M₁ * (distP P z)⁻¹ := by
      rw [hdg]
      have h1 := norm_dz_cutoffP_le hR hCβ hb hzP'
      have h2 : ‖(cutoffP P R z : ℂ)‖ ≤ 1 + P.card := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cutoffP_le P R z
      have hinv1 : 1 ≤ (distP P z)⁻¹ := (one_le_inv₀ hρ).2 hρ1
      have e1 : ‖(cutoffP P R z : ℂ)‖ * ‖dz w z‖ ≤ (1 + P.card) * Mw' * (distP P z)⁻¹ :=
        (mul_le_mul h2 (hMw' z) (norm_nonneg _) (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) hinv1)
      have e2 : ‖dz (fun u => (cutoffP P R u : ℂ)) z‖ * ‖w z‖ ≤
          2 * P.card * Cβ / distP P z * Mw :=
        mul_le_mul h1 (hMw z) (norm_nonneg _) (by positivity)
      calc _ ≤ ‖(cutoffP P R z : ℂ)‖ * ‖dz w z‖ +
            ‖dz (fun u => (cutoffP P R u : ℂ)) z‖ * ‖w z‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
        _ ≤ (1 + P.card) * Mw' * (distP P z)⁻¹ + 2 * P.card * Cβ / distP P z * Mw :=
            add_le_add e1 e2
        _ = M₁ * (distP P z)⁻¹ := by rw [hM₁, div_eq_mul_inv]; ring
    obtain ⟨-, hvb, hdvb⟩ := ibpForm_bounds_r (k := k) hρ hgd hinv hgM hgM₁ hc1 hc2
      (by positivity) (by positivity)
    have hcd : ContDiffAt ℝ ∞ v z := by
      have h3 : ContDiffAt ℝ ∞ (deriv F) z := han.contDiffAt.restrict_scalars ℝ
      exact hg.contDiffAt.mul (contDiffAt_const.mul (h3.inv hne))
    exact ⟨hFd, hne, hcd, hvb, hdvb⟩
  have hkpos : 0 ≤ ‖k‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have ha1 : 0 ≤ ‖k‖⁻¹ * ((1 + P.card) * Mw * c) :=
    mul_nonneg hkpos (mul_nonneg (mul_nonneg (by positivity) hMw0) hc)
  have ha2 : 0 ≤ ‖k‖⁻¹ * ((M₁ + (1 + P.card) * Mw) * c) :=
    mul_nonneg hkpos (mul_nonneg (add_nonneg (by rw [hM₁]; positivity)
      (mul_nonneg (by positivity) hMw0)) hc)
  refine ⟨fun z _ => ?_, fun z hz => hvO z (Or.inl hz), fun z => ?_, ?_, ?_, ?_⟩
  · by_cases hzO : z ∈ O
    · exact (contDiffAt_const.congr_of_eventuallyEq (hvO z hzO)).contDiffWithinAt
    · exact (hpt z hzO).2.2.1.contDiffWithinAt
  · by_cases hzO : z ∈ O
    · have hev' : (fun u => phase F k u * v u) =ᶠ[𝓝 z] fun _ => 0 :=
        (hvO z hzO).mono fun u hu => by simp [hu]
      rw [hgO z hzO, hdvO z hzO, dz_congr hev']
      simp [dz]
    · obtain ⟨hFd, hne, hcd, -, -⟩ := hpt z hzO
      exact phase_mul_eq_ibp hFd (hcd.differentiableAt (by simp)) (mul_ibpForm hk (Or.inl hne))
  · refine eLpNorm_le_of_majorant hK one_le_three_halves' hR.le ha1
      (mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (by linarith)) _) (Real.rpow_nonneg hR.le _))
      (measurable_ibpForm hg.continuous.measurable k).aestronglyMeasurable (fun z => ?_)
      fun q => eLpNorm_tail_three_halves hD hR q
    by_cases hzO : z ∈ O
    · rw [(hvO z hzO).self_of_nhds, Pi.zero_apply, norm_zero]
      exact mul_nonneg ha1 (majorant_nonneg _ _ _ hR.le _)
    · obtain ⟨hzK, hzP⟩ := hnotO z hzO
      exact (hpt z hzO).2.2.2.1.trans (mul_le_mul_of_nonneg_left
        (distP_rpow_le_tails hR hzK hzP) ha1)
  · refine eLpNorm_le_of_majorant hK le_rfl hR.le ha2
      (mul_nonneg (div_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg hR.le _))
      (measurable_dz' _).aestronglyMeasurable (fun z => ?_)
      fun q => eLpNorm_tail_one (by linarith) hR q
    by_cases hzO : z ∈ O
    · rw [hdvO z hzO, norm_zero]
      exact mul_nonneg ha2 (majorant_nonneg _ _ _ hR.le _)
    · obtain ⟨hzK, hzP⟩ := hnotO z hzO
      exact (hpt z hzO).2.2.2.2.trans (mul_le_mul_of_nonneg_left
        (distP_rpow_le_tails hR hzK hzP) ha2)
  · exact eLpNorm_sub_cutoff_le hR hw.continuous hMw

theorem le_sep_of_large {A D s : ℝ} (hA : 0 < A) (hD : 0 < D) (hs : 0 < s) {k : ℂ}
    (hk : max 1 ((s / A) ^ (-D)) ≤ ‖k‖) : A * ‖k‖ ^ (-1 / D) ≤ s := by
  have h0 : 0 < (s / A) ^ (-D) := Real.rpow_pos_of_pos (div_pos hs hA) _
  have h1 : ‖k‖ ^ (-1 / D) ≤ ((s / A) ^ (-D)) ^ (-1 / D) :=
    Real.rpow_le_rpow_of_nonpos h0 ((le_max_right _ _).trans hk)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hD.le)
  rw [← Real.rpow_mul (div_pos hs hA).le, show -D * (-1 / D) = 1 by field_simp,
    Real.rpow_one] at h1
  calc A * ‖k‖ ^ (-1 / D) ≤ A * (s / A) := mul_le_mul_of_nonneg_left h1 hA.le
    _ = s := by field_simp

/-- **The planar split (Lemma 12, one chart, several critical points).** Under the hypotheses of
`planar_split_fixed` (without the cutoff constants), there are `c₀, K₁, K₂ ≥ 0` such that for
every `A ≥ 1` and all large `|k|`, with `R = A |k|^{-1/D}`, `g = χ_R w` and `v = g/(kF')`:
`v` is smooth on `U`, vanishes near every point off `K`, (ibp) holds everywhere,
`‖v‖_{3/2} ≤ K₁ |k|⁻¹ R^{7/3-D}`, `‖∂v‖_1 ≤ K₂ |k|⁻¹ R^{2-D}` and `‖w - g‖_1 ≤ c₀ R²`. -/
theorem planar_split {F w : ℂ → ℂ} {U K : Set ℂ} {P : Finset ℂ} {D c Mw Mw' : ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hw : ContDiff ℝ ∞ w) (hwK : ∀ z, z ∉ K → w z = 0)
    (hMw : ∀ z, ‖w z‖ ≤ Mw) (hMw' : ∀ z, ‖dz w z‖ ≤ Mw') (hD : 7 / 3 < D) (hc : 0 ≤ c)
    (hcrit : ∀ z ∈ K, z ∉ P → deriv F z ≠ 0 ∧ ‖(deriv F z)⁻¹‖ ≤ c * distP P z ^ (1 - D) ∧
      ‖deriv (fun u => (deriv F u)⁻¹) z‖ ≤ c * distP P z ^ (-D)) :
    ∃ c₀ K₁ K₂ : ℝ, 0 ≤ c₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ A : ℝ, 1 ≤ A → ∃ tA : ℝ, ∀ k : ℂ, tA ≤ ‖k‖ →
      ContDiffOn ℝ ∞ (ibpForm F (cutData P (A * ‖k‖ ^ (-1 / D)) w) k) U ∧
      (∀ z, z ∉ K → ibpForm F (cutData P (A * ‖k‖ ^ (-1 / D)) w) k =ᶠ[𝓝 z] 0) ∧
      (∀ z, phase F k z * cutData P (A * ‖k‖ ^ (-1 / D)) w z =
        dz (fun u => phase F k u * ibpForm F (cutData P (A * ‖k‖ ^ (-1 / D)) w) k u) z -
          phase F k z * dz (ibpForm F (cutData P (A * ‖k‖ ^ (-1 / D)) w) k) z) ∧
      eLpNorm (ibpForm F (cutData P (A * ‖k‖ ^ (-1 / D)) w) k) (3 / 2) volume ≤
        ENNReal.ofReal (K₁ * ‖k‖⁻¹ * (A * ‖k‖ ^ (-1 / D)) ^ (7 / 3 - D)) ∧
      eLpNorm (dz (ibpForm F (cutData P (A * ‖k‖ ^ (-1 / D)) w) k)) 1 volume ≤
        ENNReal.ofReal (K₂ * ‖k‖⁻¹ * (A * ‖k‖ ^ (-1 / D)) ^ (2 - D)) ∧
      eLpNorm (fun z => w z - cutData P (A * ‖k‖ ^ (-1 / D)) w z) 1 volume ≤
        ENNReal.ofReal (c₀ * (A * ‖k‖ ^ (-1 / D)) ^ 2) := by
  obtain ⟨Cβ, hCβ, hb⟩ := exists_bound_fderiv_bump
  obtain ⟨s, hs, hs1, hsep⟩ := exists_sep P
  have hMw0 : 0 ≤ Mw := (norm_nonneg _).trans (hMw 0)
  have hMw'0 : 0 ≤ Mw' := (norm_nonneg _).trans (hMw' 0)
  have hD0 : 0 < D := by linarith
  set n : ℝ := (P.card : ℝ) with hndef
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set C3 : ℝ := (2 * Real.pi / (-((1 - D) * (3 / 2) + 2))) ^ (2 / 3 : ℝ)
  have hC3 : 0 ≤ C3 := Real.rpow_nonneg (div_nonneg (by positivity) (by linarith)) _
  set C1 : ℝ := 2 * Real.pi / (D - 2)
  have hC1 : 0 ≤ C1 := div_nonneg (by positivity) (by linarith)
  set I3 := indConst K (3 / 2)
  set I1 := indConst K 1
  have hI3 : 0 ≤ I3 := ENNReal.toReal_nonneg
  have hI1 : 0 ≤ I1 := ENNReal.toReal_nonneg
  set a1 : ℝ := (1 + n) * Mw * c
  set a2 : ℝ := (2 * n * Cβ * Mw + (1 + n) * Mw' + (1 + n) * Mw) * c
  have ha1 : 0 ≤ a1 := mul_nonneg (mul_nonneg (by positivity) hMw0) hc
  have ha2 : 0 ≤ a2 := mul_nonneg (by positivity) hc
  refine ⟨4 * Real.pi * n * Mw, a1 * (n * C3 + I3), a2 * (n * C1 + I1), by positivity,
    mul_nonneg ha1 (by positivity), mul_nonneg ha2 (by positivity), fun A hA => ?_⟩
  refine ⟨max 1 ((s / A) ^ (-D)), fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by
    intro h; rw [h, norm_zero] at hk; linarith [le_max_left 1 ((s / A) ^ (-D))]
  have hkpos : 0 < ‖k‖ := norm_pos_iff.2 hk0
  set R := A * ‖k‖ ^ (-1 / D) with hRdef
  have hR : 0 < R := mul_pos (by linarith) (Real.rpow_pos_of_pos hkpos _)
  have hRs : R ≤ s := le_sep_of_large (by linarith) hD0 hs hk
  have hR1 : R ≤ 1 := hRs.trans hs1
  have hsepR : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 4 * R ≤ ‖p - q‖ := fun p hp q hq hpq =>
    (by linarith : 4 * R ≤ 4 * s).trans (hsep p hp q hq hpq)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := planar_split_fixed hU hK hKU hF hw hwK hMw hMw' hD hc hcrit
    hCβ hb hR hsepR hk0
  have hkinv : 0 ≤ ‖k‖⁻¹ := inv_nonneg.2 hkpos.le
  have hRe3 : 1 ≤ R ^ (7 / 3 - D) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR hR1 (by linarith)
  have hRe1 : 1 ≤ R ^ (2 - D) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR hR1 (by linarith)
  refine ⟨h1, h2, h3, h4.trans (ENNReal.ofReal_le_ofReal ?_),
    h5.trans (ENNReal.ofReal_le_ofReal ?_), h6.trans (le_of_eq (by rw [hndef]))⟩
  · have : I3 ≤ I3 * R ^ (7 / 3 - D) := le_mul_of_one_le_right hI3 hRe3
    calc ‖k‖⁻¹ * a1 * (n * (C3 * R ^ (7 / 3 - D)) + I3)
        ≤ ‖k‖⁻¹ * a1 * (n * (C3 * R ^ (7 / 3 - D)) + I3 * R ^ (7 / 3 - D)) := by gcongr
      _ = a1 * (n * C3 + I3) * ‖k‖⁻¹ * R ^ (7 / 3 - D) := by ring
  · have : I1 ≤ I1 * R ^ (2 - D) := le_mul_of_one_le_right hI1 hRe1
    calc ‖k‖⁻¹ * a2 * (n * (C1 * R ^ (2 - D)) + I1)
        ≤ ‖k‖⁻¹ * a2 * (n * (C1 * R ^ (2 - D)) + I1 * R ^ (2 - D)) := by gcongr
      _ = a2 * (n * C1 + I1) * ‖k‖⁻¹ * R ^ (2 - D) := by ring

end DegeneratePhase

end PLaplaceGenus

#print axioms PLaplaceGenus.DegeneratePhase.cutoffP_eq_zero
#print axioms PLaplaceGenus.DegeneratePhase.norm_dz_cutoffP_le
#print axioms PLaplaceGenus.DegeneratePhase.eLpNorm_sub_cutoff_le
#print axioms PLaplaceGenus.DegeneratePhase.planar_split_fixed
#print axioms PLaplaceGenus.DegeneratePhase.planar_split
