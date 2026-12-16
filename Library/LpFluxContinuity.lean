import LpEnergyVariation
import LpSuperposition

open MeasureTheory Filter Matrix
open scoped ENNReal Topology InnerProductSpace

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def fluxField (a : ℝ) (v : Plane) : Plane :=
  ‖v‖ ^ (a - 2) • v

private theorem norm_fluxField {a : ℝ} (ha : 1 < a) (v : Plane) :
    ‖fluxField a v‖ = ‖v‖ ^ (a - 1) := by
  by_cases hv : v = 0
  · simp [hv, fluxField, Real.zero_rpow (sub_pos.mpr ha).ne']
  · rw [fluxField, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    conv_lhs => rhs; rw [← Real.rpow_one ‖v‖]
    rw [← Real.rpow_add (norm_pos_iff.mpr hv)]
    congr 1
    ring

private theorem continuous_fluxField {a : ℝ} (ha : 1 < a) :
    Continuous (fluxField a) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv : v = 0
  · subst v
    have hzero : fluxField a (0 : Plane) = 0 := by simp [fluxField]
    rw [ContinuousAt, hzero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_fluxField ha]
    have hpow : Continuous (fun w : Plane => ‖w‖ ^ (a - 1)) :=
      (Real.continuous_rpow_const (sub_pos.mpr ha).le).comp continuous_norm
    simpa [ContinuousAt, Real.zero_rpow (sub_pos.mpr ha).ne'] using
      hpow.continuousAt (x := (0 : Plane))
  · have hpow : ContinuousAt (fun w : Plane => ‖w‖ ^ (a - 2)) v :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (norm_ne_zero_iff.mpr hv))).comp
        continuous_norm.continuousAt
    exact hpow.smul continuousAt_id

private theorem inner_fluxField (a : ℝ) (v w : Plane) :
    ⟪fluxField a v, w⟫_ℝ = fluxPair a 1 (WithLp.ofLp v) (WithLp.ofLp w) := by
  have hsq : lengthSq 1 (WithLp.ofLp v) = ‖v‖ ^ (2 : ℕ) := by
    rw [lengthSq, inv_one, one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  rw [fluxField, real_inner_smul_left, fluxPair, Matrix.det_one, Real.sqrt_one, one_mul,
    inv_one, one_mulVec, hsq, ← Real.rpow_natCast_mul (norm_nonneg v)]
  norm_num only [Nat.cast_ofNat]
  rw [show 2 * ((a - 2) / 2) = a - 2 by ring, PiLp.inner_apply]
  simp [dotProduct]

private theorem abs_integral_inner_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hc : q.toReal.HolderConjugate p.toReal)
    (z : Lp Plane q μ) (w : Lp Plane p μ) :
    |∫ x, ⟪z x, w x⟫_ℝ ∂μ| ≤ ‖z‖ * ‖w‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have hf : MemLp (fun x => ‖z x‖) (ENNReal.ofReal q.toReal) μ := by
    rw [ENNReal.ofReal_toReal hq]
    exact (Lp.memLp z).norm
  have hg : MemLp (fun x => ‖w x‖) (ENNReal.ofReal p.toReal) μ := by
    rw [ENNReal.ofReal_toReal hp]
    exact (Lp.memLp w).norm
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall fun x => norm_nonneg (z x))
    (Eventually.of_forall fun x => norm_nonneg (w x)) hf hg
  rw [← norm_Lp_rpow_eq_integral z hq0 hq, ← norm_Lp_rpow_eq_integral w hp0 hp,
    ← Real.rpow_mul (norm_nonneg z), ← Real.rpow_mul (norm_nonneg w),
    mul_one_div_cancel (ENNReal.toReal_pos hq0 hq).ne',
    mul_one_div_cancel (ENNReal.toReal_pos hp0 hp).ne', Real.rpow_one, Real.rpow_one] at hholder
  let := hc.ennrealOfReal
  have hint : Integrable (fun x => ‖z x‖ * ‖w x‖) μ := hf.integrable_mul hg
  calc
    _ ≤ ∫ x, |⟪z x, w x⟫_ℝ| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
        (fun x => ⟪z x, w x⟫_ℝ)
    _ ≤ ∫ x, ‖z x‖ * ‖w x‖ ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) hint
      exact Eventually.of_forall fun x => abs_real_inner_le_norm (z x) (w x)
    _ ≤ _ := hholder

/-- The flat flux depends continuously on the background gradient in operator norm. -/
theorem continuous_flatFluxL {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (flatFluxL (μ := μ) hp hp_top) := by
  let a := p.toReal
  let b := a / (a - 1)
  let q := ENNReal.ofReal b
  have ha : 1 < a := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  have hc : b.HolderConjugate a := (Real.HolderConjugate.conjExponent ha).symm
  have hq : 1 ≤ q := by
    change 1 ≤ ENNReal.ofReal b
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hc.lt.le
  let : Fact (1 ≤ q) := ⟨hq⟩
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : q.toReal = b := ENNReal.toReal_ofReal (zero_le_one.trans hc.lt.le)
  have hg (v : Plane) : ‖fluxField a v‖ ^ q.toReal ≤ 1 * ‖v‖ ^ p.toReal := by
    rw [norm_fluxField ha, ← Real.rpow_mul (norm_nonneg v), hq_real, one_mul,
      show (a - 1) * b = a by dsimp [b]; field_simp [ne_of_gt (sub_pos.mpr ha)]]
  let hmem (u : Lp Plane p μ) := memLp_superposition
    (zero_lt_one.trans hp).ne' hp_top (zero_lt_one.trans_le hq).ne'
    hq_top zero_le_one (continuous_fluxField ha) hg (Lp.memLp u)
  let V (u : Lp Plane p μ) : Lp Plane q μ := (hmem u).toLp (fluxField a ∘ u)
  have hV : Continuous V :=
    continuous_toLp_superposition hp_top hq_top zero_le_one (continuous_fluxField ha) hg
  have hdist (u v : Lp Plane p μ) :
      dist (flatFluxL hp hp_top u) (flatFluxL hp hp_top v) ≤ dist (V u) (V v) := by
    simp only [dist_eq_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro w
    have hEq :
        (flatFluxL hp hp_top u - flatFluxL hp hp_top v) w =
          ∫ x, ⟪(V u - V v) x, w x⟫_ℝ ∂μ := by
      rw [_root_.sub_apply, flatFluxL_apply, flatFluxL_apply,
        ← integral_sub (integrable_flatFlux hp hp_top u w) (integrable_flatFlux hp hp_top v w)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (V u) (V v), (hmem u).coeFn_toLp, (hmem v).coeFn_toLp]
        with x hsub hu hv
      simp only [hsub, Pi.sub_apply, show V u x = fluxField a (u x) from hu,
        show V v x = fluxField a (v x) from hv, inner_sub_left, inner_fluxField, a]
    rw [hEq, Real.norm_eq_abs]
    exact abs_integral_inner_le hp_top hq_top (by simpa only [hq_real] using hc) _ _
  apply continuous_iff_continuousAt.mpr
  intro v
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun u => hdist u v)
      (tendsto_iff_dist_tendsto_zero.mp (hV.continuousAt (x := v))))

end PLaplaceGenus

#print axioms PLaplaceGenus.continuous_flatFluxL
