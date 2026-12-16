import HolderPositivePower
import HolderPowerSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential

noncomputable section

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open Set Filter TauCeti
open scoped NNReal Topology BoundedContinuousFunction

namespace PLaplaceGenus

variable {X : Type*} [MetricSpace X] {α : ℝ≥0}
local notation "H" => HolderSpace α X ℝ

/-- A uniform pointwise lower bound persists under a small Hölder-norm change. -/
theorem eventually_holder_half_lower_bound (f₀ : H) {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x, m ≤ f₀ x) :
    ∀ᶠ f in 𝓝 f₀, ∀ x, m / 2 < f x := by
  filter_upwards [Metric.ball_mem_nhds f₀ (half_pos hm)] with f hf x
  rw [Metric.mem_ball, dist_eq_norm] at hf
  have hb := (f - f₀).norm_apply_le x
  rw [HolderSpace.sub_apply, Real.norm_eq_abs] at hb
  linarith [(abs_lt.mp (hb.trans_lt hf)).1, hfm x]

private theorem exists_holder_log (f : H) {m : ℝ} (hm : 0 < m) (hfm : ∀ x, m ≤ f x) :
    ∃ g : H, ∀ x, g x = Real.log (f x) := by
  let M := max m ‖f‖
  let S := Icc m M
  have hS : ∀ x, f x ∈ S := fun x =>
    ⟨hfm x, (le_abs_self _).trans ((f.norm_apply_le x).trans (le_max_right _ _))⟩
  have hpos : ∀ x ∈ S, 0 < x := fun _ hx => hm.trans_le hx.1
  have hd : ∀ x ∈ S, HasDerivAt Real.log x⁻¹ x := fun x hx =>
    Real.hasDerivAt_log (ne_of_gt (hpos x hx))
  have hc : ContinuousOn Real.log S :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hLip : LipschitzOnWith (m⁻¹ : ℝ).toNNReal Real.log S :=
    (convex_Icc m M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx => (hd x hx).hasDerivWithinAt) (by
        intro x hx
        apply NNReal.coe_le_coe.mp
        rw [coe_nnNorm, Real.coe_toNNReal _ (inv_nonneg.mpr hm.le), Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hpos x hx))]
        exact inv_le_inv₀ (hpos x hx) hm |>.mpr hx.1)
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hc.norm
  let g : C(X, ℝ) := ⟨Real.log ∘ f, hc.comp_continuous f.continuous hS⟩
  let gb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound g (2 * D) (by
    intro x y
    exact (dist_le_norm_add_norm _ _).trans (by
      simpa [g, two_mul] using add_le_add (hD (mem_image_of_mem _ (hS x)))
        (hD (mem_image_of_mem _ (hS y)))))
  refine ⟨HolderSpace.ofBoundedContinuousFunction gb ?_, fun _ => rfl⟩
  change MemHolder α (fun x => Real.log (f x))
  simpa only [one_mul, Function.comp_def] using
    (hLip.holderOnWith.comp_holderWith f.holderWith hS).memHolder

private def holderLogSeries : FormalMultilinearSeries ℝ H H :=
  FormalMultilinearSeries.ofScalars H (fun n => -((n : ℝ)⁻¹))

variable [Nonempty X]

private theorem holderLog_radius : 1 ≤ (holderLogSeries (X := X) (α := α)).radius := by
  apply (holderLogSeries (X := X) (α := α)).le_radius_of_bound 1
  intro n
  simp only [holderLogSeries, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one,
    one_pow, mul_one, norm_neg]
  cases n with
  | zero => simp
  | succ n =>
    rw [norm_inv, Real.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

private theorem holderLog_apply (h : H) (hh : ‖h‖ < 1) (x : X) :
    holderLogSeries.sum h x = Real.log (1 - h x) := by
  have hn : ‖h‖ₑ < (holderLogSeries (X := X) (α := α)).radius := by
    apply lt_of_lt_of_le _ holderLog_radius
    rwa [← ofReal_norm, ENNReal.ofReal_lt_one]
  have hs := (holderLogSeries (X := X) (α := α)).hasSum
    (by simpa only [Metric.mem_eball, edist_zero_right] using hn)
  have he := (HolderSpace.evalCLM (α := α) (Y := ℝ) x).hasSum hs
  simp only [HolderSpace.evalCLM_apply, holderLogSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    HolderSpace.smul_apply, HolderSpace.pow_apply, smul_eq_mul] at he
  have hp : |h x| < 1 := (HolderSpace.norm_apply_le h x).trans_lt hh
  have hr : HasSum (fun n : ℕ => (h x)^n / n) (-Real.log (1 - h x)) := by
    let f : ℕ → ℝ := fun n => (h x)^n / (n : ℝ)
    have ht : HasSum (fun n : ℕ => f (n + 1)) (-Real.log (1 - h x)) := by
      simpa only [f, Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one hp
    have hs := (hasSum_nat_add_iff 1 (f := f) (g := -Real.log (1 - h x))).mp ht
    simpa [f] using hs
  apply he.unique
  convert hr.neg using 1
  · funext n
    rw [div_eq_mul_inv, neg_mul, mul_comm]
  · simp

private theorem exists_holder_log_analytic (f₀ : H) {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x, m ≤ f₀ x) :
    ∃ L : H → H, AnalyticAt ℝ L f₀ ∧
      ∀ᶠ f in 𝓝 f₀, ∀ x, 0 < f x ∧ L f x = Real.log (f x) := by
  obtain ⟨g, hg⟩ := exists_holder_rpow_positive f₀ hm hfm (-1)
  obtain ⟨l, hl⟩ := exists_holder_log f₀ hm hfm
  let u : H → H := fun f => g * (f₀ - f)
  have hu : AnalyticAt ℝ u f₀ := by dsimp [u]; fun_prop
  have hu0 : u f₀ = 0 := by simp [u]
  have hs : AnalyticAt ℝ (holderLogSeries (X := X) (α := α)).sum (u f₀) := by
    rw [hu0]
    exact ((holderLogSeries (X := X) (α := α)).hasFPowerSeriesOnBall
      (zero_lt_one.trans_le holderLog_radius)).analyticAt
  refine ⟨fun f => l + holderLogSeries.sum (u f), analyticAt_const.add (hs.comp hu), ?_⟩
  have hnear : ∀ᶠ f in 𝓝 f₀, ‖u f‖ < 1 := by
    apply hu.continuousAt.eventually (p := fun h => ‖h‖ < 1)
    rw [hu0]
    exact (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp)
  filter_upwards [hnear] with f hf x
  have hpos : 0 < f₀ x := hm.trans_le (hfm x)
  have hq : 0 < 1 - u f x := by
    have hsmall : |u f x| < 1 := (HolderSpace.norm_apply_le (u f) x).trans_lt hf
    linarith [le_abs_self (u f x)]
  have heq : f₀ x * (1 - u f x) = f x := by
    simp only [u, HolderSpace.mul_apply, HolderSpace.sub_apply, hg, Real.rpow_neg_one]
    field_simp
    ring
  refine ⟨heq ▸ mul_pos hpos hq, ?_⟩
  rw [HolderSpace.add_apply, hl, holderLog_apply (u f) hf x,
    ← Real.log_mul hpos.ne' hq.ne', heq]

/-- Pointwise real power is jointly analytic in the exponent and the Hölder field
near every uniformly positive field. -/
theorem exists_holder_rpow_joint_analytic (b : ℝ) (f₀ : H) {m : ℝ} (hm : 0 < m)
    (hfm : ∀ x, m ≤ f₀ x) :
    ∃ R : ℝ × H → H, AnalyticAt ℝ R (b, f₀) ∧
      ∀ᶠ y in 𝓝 (b, f₀), ∀ x, R y x = (y.2 x) ^ y.1 := by
  obtain ⟨L, hL, hnear⟩ := exists_holder_log_analytic f₀ hm hfm
  let A : ℝ × H → H := fun y => y.1 • L y.2
  have hA : AnalyticAt ℝ A (b, f₀) :=
    (analyticAt_fst).smul (hL.comp analyticAt_snd)
  refine ⟨NormedSpace.exp ∘ A, (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp hA, ?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually hnear] with y hy x
  obtain ⟨hp, hlog⟩ := hy x
  change HolderSpace.evalA (α := α) (A := ℝ) x (NormedSpace.exp (A y)) = _
  let ev := HolderSpace.evalA (α := α) (A := ℝ) x
  have hball : A y ∈ Metric.eball (0 : H) (NormedSpace.expSeries ℝ H).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  change ev (NormedSpace.exp (A y)) = _
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) ev ev.continuous (A y) hball,
    ← Real.exp_eq_exp_ℝ, Real.rpow_def_of_pos hp]
  simp only [ev, A, HolderSpace.evalA_apply, HolderSpace.smul_apply, hlog, smul_eq_mul, mul_comm]

#print axioms exists_holder_rpow_joint_analytic

end PLaplaceGenus
