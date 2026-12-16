import MetricSupport.ChartEnergy
import FieldMap
import MetricSupport.MetricFactor
import Mathlib.Algebra.Order.Star.Real

open MeasureTheory Filter Matrix
open scoped ENNReal

namespace PLaplaceGenus

theorem lengthSq_one_eq_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    lengthSq 1 (WithLp.ofLp v) = ‖v‖ ^ (2 : ℕ) := by
  rw [lengthSq, inv_one, one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

private theorem sqrt_lengthSq_one (v : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (lengthSq 1 (WithLp.ofLp v)) = ‖v‖ := by
  rw [lengthSq_one_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]

theorem energyDensity_one_eq_norm_rpow (q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    energyDensity q 1 (WithLp.ofLp v) = ‖v‖ ^ q := by
  rw [energyDensity, Matrix.det_one, Real.sqrt_one, one_mul, lengthSq_one_eq_norm_sq,
    ← Real.rpow_natCast_mul (norm_nonneg v)]
  congr 1
  ring

/-- The factor for the weighted metric transforms both arguments of
the weak flux into those of the Euclidean flux. -/
theorem weighted_fluxPair_eq_factor {p σ : ℝ} (hp : 1 < p) (hσ : 0 ≤ σ)
    {G : Mat₂} (hG : G.PosDef) (v h : EuclideanSpace ℝ (Fin 2)) :
    σ * fluxPair p G (WithLp.ofLp v) (WithLp.ofLp h) =
      fluxPair p 1 (WithLp.ofLp (energyFactorCLM p σ G v))
        (WithLp.ofLp (energyFactorCLM p σ G h)) := by
  let A := energyFactorCLM p σ G
  have hline (t : ℝ) :
      σ * (energyDensity p G (WithLp.ofLp (v + t • h)) / p) =
        energyDensity p 1 (WithLp.ofLp (A (v + t • h))) / p := by
    rw [energyDensity_one_eq_norm_rpow]
    have hfactor : ‖A (v + t • h)‖ ^ p =
        σ * energyDensity p G (WithLp.ofLp (v + t • h)) :=
      norm_energyFactor_rpow_of_nonneg (zero_lt_one.trans hp) hσ hG _
    rw [hfactor, mul_div_assoc]
  have hweighted := (hasDerivAt_normalizedEnergyDensity hp hG (WithLp.ofLp v) (WithLp.ofLp h)).const_mul σ
  have heucl := hasDerivAt_normalizedEnergyDensity hp (Matrix.PosDef.one : (1 : Mat₂).PosDef)
    (WithLp.ofLp (A v)) (WithLp.ofLp (A h))
  have heq : (fun t : ℝ => σ * (energyDensity p G (WithLp.ofLp v + t • WithLp.ofLp h) / p)) =
      (fun t : ℝ => energyDensity p 1 (WithLp.ofLp (A v) + t • WithLp.ofLp (A h)) / p) := by
    funext t
    have hA : A (v + t • h) = A v + t • A h := by simp
    have hof (x y : EuclideanSpace ℝ (Fin 2)) :
        WithLp.ofLp (x + t • y) = WithLp.ofLp x + t • WithLp.ofLp y := rfl
    simpa only [hA, hof] using hline t
  rw [heq] at hweighted
  exact hweighted.unique heucl

private theorem aestronglyMeasurable_flatFlux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (u w : Lp (EuclideanSpace ℝ (Fin 2)) p μ) :
    AEStronglyMeasurable
      (fun x => fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x))) μ := by
  have hcross : AEStronglyMeasurable (fun x => WithLp.ofLp (w x) ⬝ᵥ WithLp.ofLp (u x)) μ := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        WithLp.ofLp z.1 ⬝ᵥ WithLp.ofLp z.2) := by
      unfold dotProduct
      fun_prop
    exact hcont.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable w).prodMk (Lp.aestronglyMeasurable u))
  simp only [fluxPair, Matrix.det_one, Real.sqrt_one, inv_one, one_mulVec, one_mul,
    lengthSq_one_eq_norm_sq]
  have hm := ((Lp.aestronglyMeasurable u).norm.pow 2).aemeasurable.pow_const
    ((p.toReal - 2) / 2)
  exact hm.aestronglyMeasurable.mul hcross

/-- The flat flux pairing of two Lp gradients is integrable. -/
theorem integrable_flatFlux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    (u w : Lp (EuclideanSpace ℝ (Fin 2)) p μ) :
    Integrable (fun x => fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x))) μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpreal : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  have hmem : MemLp (fun x => ‖u x‖ + ‖w x‖) p μ :=
    (Lp.memLp u).norm.add (Lp.memLp w).norm
  refine (hmem.integrable_norm_rpow hp₀ hp_top).mono' (aestronglyMeasurable_flatFlux u w) ?_
  filter_upwards with x
  have hbound := abs_weighted_fluxPair_line_le (σ := 1) hpreal
    (Matrix.PosDef.one : (1 : Mat₂).PosDef) (WithLp.ofLp (u x)) (WithLp.ofLp (w x))
    (t := 0) (by norm_num)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    zero_smul, add_zero, one_mul, abs_one, Matrix.det_one, Real.sqrt_one, sqrt_lengthSq_one] using hbound

/-- Directional derivative of the normalized power of the Lp norm in the
Euclidean gradient space. The right-hand side uses the flat flux. -/
theorem hasDerivAt_Lp_energy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u w : Lp (EuclideanSpace ℝ (Fin 2)) p μ) :
    HasDerivAt (fun t : ℝ => ‖u + t • w‖ ^ p.toReal / p.toReal)
      (∫ x, fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x)) ∂μ) 0 := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpreal : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hpreal
  have hre : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  let G : X → Mat₂ := fun _ => 1
  let v := fun x => WithLp.ofLp (u x)
  let h := fun x => WithLp.ofLp (w x)
  have hmemU : MemLp (fun x => Real.sqrt (lengthSq (G x) (v x))) (ENNReal.ofReal p.toReal) μ := by
    simp only [v, G, sqrt_lengthSq_one, hre]
    exact (Lp.memLp u).norm
  have hmemW : MemLp (fun x => Real.sqrt (lengthSq (G x) (h x))) (ENNReal.ofReal p.toReal) μ := by
    simp only [h, G, sqrt_lengthSq_one, hre]
    exact (Lp.memLp w).norm
  have hv (t : ℝ) : AEStronglyMeasurable (fun x => u x + t • w x) μ :=
    (Lp.aestronglyMeasurable u).add ((Lp.aestronglyMeasurable w).const_smul t)
  have hline (t : ℝ) (x : X) :
      v x + t • h x = WithLp.ofLp (u x + t • w x) := rfl
  have hmeas (t : ℝ) : AEStronglyMeasurable
      (fun x => (1 : ℝ) * (energyDensity p.toReal (G x) (v x + t • h x) / p.toReal)) μ := by
    simp only [G, hline, energyDensity_one_eq_norm_rpow, one_mul]
    simp only [div_eq_mul_inv]
    exact ((Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable
      (hv t).norm).mul aestronglyMeasurable_const
  have hflux : AEStronglyMeasurable (fun x => (1 : ℝ) * fluxPair p.toReal (G x) (v x) (h x)) μ := by
    simpa only [G, v, h, one_mul] using aestronglyMeasurable_flatFlux u w
  have hder := hasDerivAt_weightedEnergyIntegral_of_memLp μ hpreal G (fun _ => 1) v h
    (Filter.Eventually.of_forall fun _ => Matrix.PosDef.one) (bound := 1)
    (Filter.Eventually.of_forall fun x => by simp [G])
    hmemU hmemW (Filter.Eventually.of_forall hmeas) hflux
  have heq (t : ℝ) : (∫ x, (1 : ℝ) *
      (energyDensity p.toReal (G x) (v x + t • h x) / p.toReal) ∂μ) =
        ‖u + t • w‖ ^ p.toReal / p.toReal := by
    rw [norm_Lp_rpow_eq_integral _ hp₀ hp_top, ← integral_div]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u (t • w), Lp.coeFn_smul t w] with x hx hy
    simp only [G, hline, energyDensity_one_eq_norm_rpow, one_mul, hx, hy, Pi.add_apply, Pi.smul_apply]
  rw [funext heq] at hder
  simpa only [G, v, h, one_mul] using hder

/-- Hölder's inequality bounds the integral flux by the background
norm to power p minus one times the test gradient norm. -/
theorem abs_integral_flatFlux_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (u w : Lp (EuclideanSpace ℝ (Fin 2)) p μ) :
    |∫ x, fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x)) ∂μ| ≤
      ‖u‖ ^ (p.toReal - 1) * ‖w‖ := by
  let a : ℝ := p.toReal
  let b : ℝ := a / (a - 1)
  have ha : 1 < a := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  have ham : 0 < a - 1 := sub_pos.mpr ha
  have hc : b.HolderConjugate a := (Real.HolderConjugate.conjExponent ha).symm
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpa : ENNReal.ofReal a = p := ENNReal.ofReal_toReal hp_top
  have hab : ENNReal.ofReal b = p / ENNReal.ofReal (a - 1) := by
    rw [← hpa, ← ENNReal.ofReal_div_of_pos ham]
  have hf : MemLp (fun x => ‖u x‖ ^ (a - 1)) (ENNReal.ofReal b) μ := by
    rw [hab]
    simpa [ENNReal.toReal_ofReal ham.le] using (Lp.memLp u).norm_rpow_div (ENNReal.ofReal (a - 1))
  have hg : MemLp (fun x => ‖w x‖) (ENNReal.ofReal a) μ := by
    rw [hpa]
    exact (Lp.memLp w).norm
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
    (Filter.Eventually.of_forall fun x => norm_nonneg (w x)) hf hg
  have hmul : (a - 1) * b = a := by dsimp [b]; field_simp
  have hinv : a * (1 / b) = a - 1 := by dsimp [b]; field_simp
  have hw : a * (1 / a) = 1 := by field_simp
  simp_rw [← Real.rpow_mul (norm_nonneg _), hmul] at hholder
  rw [← norm_Lp_rpow_eq_integral u hp₀ hp_top, ← norm_Lp_rpow_eq_integral w hp₀ hp_top] at hholder
  rw [← Real.rpow_mul (norm_nonneg u), ← Real.rpow_mul (norm_nonneg w), hinv, hw, Real.rpow_one] at hholder
  let := hc.ennrealOfReal
  have hint : Integrable (fun x => ‖u x‖ ^ (a - 1) * ‖w x‖) μ := hf.integrable_mul hg
  calc
    _ ≤ ∫ x, |fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x))| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
        (fun x => fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x)))
    _ ≤ ∫ x, ‖u x‖ ^ (a - 1) * ‖w x‖ ∂μ := by
      refine integral_mono_ae (integrable_flatFlux hp hp_top u w).abs hint ?_
      filter_upwards with x
      simpa only [Matrix.det_one, Real.sqrt_one, one_mul, sqrt_lengthSq_one] using
        abs_fluxPair_le ha (Matrix.PosDef.one : (1 : Mat₂).PosDef)
          (WithLp.ofLp (u x)) (WithLp.ofLp (w x))
    _ ≤ _ := hholder

section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private noncomputable def flatFluxLinear (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : Lp (EuclideanSpace ℝ (Fin 2)) p μ) :
    Lp (EuclideanSpace ℝ (Fin 2)) p μ →ₗ[ℝ] ℝ where
  toFun w := ∫ x, fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x)) ∂μ
  map_add' w v := by
    rw [← integral_add (integrable_flatFlux hp hp_top u w) (integrable_flatFlux hp hp_top u v)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add w v] with x hx
    rw [hx]
    change fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x) + WithLp.ofLp (v x)) = _
    simp only [fluxPair, add_dotProduct, mul_add]
  map_smul' c w := by
    dsimp only [RingHom.id_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c w] with x hx
    rw [hx]
    change fluxPair p.toReal 1 (WithLp.ofLp (u x)) (c • WithLp.ofLp (w x)) = _
    simp only [fluxPair, smul_dotProduct, smul_eq_mul]
    ring

/-- The flat interior flux at a fixed background, as a continuous
functional on test gradients. -/
noncomputable def flatFluxL (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : Lp (EuclideanSpace ℝ (Fin 2)) p μ) :
    Lp (EuclideanSpace ℝ (Fin 2)) p μ →L[ℝ] ℝ :=
  (flatFluxLinear hp hp_top u).mkContinuous (‖u‖ ^ (p.toReal - 1))
    (fun w => by rw [Real.norm_eq_abs]; exact abs_integral_flatFlux_le hp hp_top u w)

@[simp]
theorem flatFluxL_apply (hp : 1 < p) (hp_top : p ≠ ∞)
    (u w : Lp (EuclideanSpace ℝ (Fin 2)) p μ) :
    flatFluxL hp hp_top u w =
      ∫ x, fluxPair p.toReal 1 (WithLp.ofLp (u x)) (WithLp.ofLp (w x)) ∂μ := rfl

theorem norm_flatFluxL_le (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : Lp (EuclideanSpace ℝ (Fin 2)) p μ) :
    ‖flatFluxL hp hp_top u‖ ≤ ‖u‖ ^ (p.toReal - 1) :=
  (flatFluxLinear hp hp_top u).mkContinuous_norm_le
    (Real.rpow_nonneg (norm_nonneg u) _) (fun w => by rw [Real.norm_eq_abs]; exact abs_integral_flatFlux_le hp hp_top u w)

end

end PLaplaceGenus
