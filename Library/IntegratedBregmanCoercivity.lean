import ScaledBregmanSupport
import LpEnergyVariation
import Mathlib.MeasureTheory.Function.L2Space

open Filter Matrix MeasureTheory
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The flat scaled remainder is integrable for two Lp fields at every scale. -/
theorem integrable_scaledBregman_flat {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (a b : Lp Plane p μ) (t : ℝ) :
    Integrable (fun x => scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t) μ := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hE (w : Lp Plane p μ) :
      Integrable (fun x => energyDensity p.toReal 1 (WithLp.ofLp (w x)) / p.toReal) μ := by
    simp_rw [energyDensity_one_eq_norm_rpow, div_eq_mul_inv]
    exact ((Lp.memLp w).integrable_norm_rpow hp₀ hpTop).mul_const _
  have hF := (integrable_flatFlux hp hpTop a b).const_mul t
  have hE' : Integrable (fun x =>
      energyDensity p.toReal 1 (WithLp.ofLp (a x + t • b x)) / p.toReal) μ := by
    refine (hE (a + t • b)).congr ?_
    filter_upwards [Lp.coeFn_add a (t • b), Lp.coeFn_smul t b] with x h₁ h₂
    simp only [Pi.add_apply, h₂, Pi.smul_apply] at h₁
    simp only [h₁]
  have h : Integrable (fun x => 2 / t^2 *
      (energyDensity p.toReal 1 (WithLp.ofLp (a x + t • b x)) / p.toReal -
        energyDensity p.toReal 1 (WithLp.ofLp (a x)) / p.toReal -
          t * fluxPair p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)))) μ :=
    ((hE'.sub (hE a)).sub hF).const_mul _
  simpa only [scaledBregman, WithLp.ofLp_add, WithLp.ofLp_smul] using h

/-- Integrating the pointwise remainder gives the Lp energy difference
with its linear term subtracted. -/
theorem integral_scaledBregman_flat {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (a b : Lp Plane p μ) (t : ℝ) :
    (∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t ∂μ) =
      2 / t^2 * (‖a + t • b‖ ^ p.toReal / p.toReal - ‖a‖ ^ p.toReal / p.toReal -
        t * flatFluxL hp hpTop a b) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let E (w : Lp Plane p μ) (x : X) := energyDensity p.toReal 1 (WithLp.ofLp (w x)) / p.toReal
  have hE (w : Lp Plane p μ) : Integrable (E w) μ := by
    simp only [E, energyDensity_one_eq_norm_rpow, div_eq_mul_inv]
    exact ((Lp.memLp w).integrable_norm_rpow hp₀ hpTop).mul_const _
  have hnorm (w : Lp Plane p μ) : (∫ x, E w x ∂μ) = ‖w‖ ^ p.toReal / p.toReal := by
    simp only [E, energyDensity_one_eq_norm_rpow, integral_div,
      norm_Lp_rpow_eq_integral w hp₀ hpTop]
  let F (x : X) := fluxPair p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x))
  have hF : Integrable F μ := integrable_flatFlux hp hpTop a b
  have hsplit : (∫ x, E (a + t • b) x - E a x - t * F x ∂μ) =
      ‖a + t • b‖ ^ p.toReal / p.toReal - ‖a‖ ^ p.toReal / p.toReal -
        t * flatFluxL hp hpTop a b := by
    calc
      _ = (∫ x, E (a + t • b) x ∂μ) - (∫ x, E a x ∂μ) - (∫ x, t * F x ∂μ) :=
        (integral_sub ((hE _).sub (hE _)) (hF.const_mul _)).trans
          (congrArg (· - _) (integral_sub (hE _) (hE _)))
      _ = _ := by rw [hnorm, hnorm, integral_const_mul, flatFluxL_apply]
  calc
    _ = ∫ x, 2 / t^2 * (E (a + t • b) x - E a x - t * F x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add a (t • b), Lp.coeFn_smul t b] with x h₁ h₂
      simp only [Pi.add_apply, h₂, Pi.smul_apply] at h₁
      simp only [scaledBregman, E, F, h₁, WithLp.ofLp_add, WithLp.ofLp_smul]
    _ = _ := by rw [integral_const_mul, hsplit]

/-- The integrated conductivity energy is bounded by the scaled remainder
on every finite-exponent flat Lp field, uniformly over all nonzero scales. -/
theorem exists_uniform_integral_scaledBregman_conductivity_bound_flat {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hpTop : p ≠ ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
      (a b : Lp Plane p μ) {t : ℝ}, t ≠ 0 →
        (∫ x, (WithLp.ofLp (b x)) ⬝ᵥ
          conductivity p.toReal 1 (WithLp.ofLp (a x)) *ᵥ (WithLp.ofLp (b x)) ∂μ) ≤
          C * (∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t ∂μ) := by
  have hpR : 2 < p.toReal := by
    simpa using ENNReal.toReal_strict_mono hpTop hp
  obtain ⟨C, hC, h⟩ := exists_uniform_scaledBregman_conductivity_bound hpR
  refine ⟨C, hC, ?_⟩
  intro X _ μ a b t ht
  let Q (x : X) := (WithLp.ofLp (b x)) ⬝ᵥ
    conductivity p.toReal 1 (WithLp.ofLp (a x)) *ᵥ (WithLp.ofLp (b x))
  let R (x : X) := scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t
  have hG : (1 : Mat₂).PosDef := Matrix.PosDef.one
  have hR : Integrable (fun x => C * R x) μ :=
    (integrable_scaledBregman_flat ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp) hpTop a b t).const_mul C
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ Q x := Eventually.of_forall fun x => by
    dsimp only [Q]
    rcases conductivity_posDef_or_zero hpR hG (WithLp.ofLp (a x)) with hpos | hzero
    · exact hpos.posSemidef.dotProduct_mulVec_nonneg _
    · simp only [hzero, zero_mulVec, dotProduct_zero, le_refl]
  have hle : ∀ᵐ x ∂μ, Q x ≤ C * R x :=
    Eventually.of_forall fun x => h hG ht (WithLp.ofLp (a x)) (WithLp.ofLp (b x))
  change (∫ x, Q x ∂μ) ≤ C * (∫ x, R x ∂μ)
  rw [← integral_const_mul C R]
  exact integral_mono_of_nonneg hnonneg hR hle

/-- Integrate a supporting affine Bregman inequality once the directional
flux quotient is represented in the weighted Hilbert pairing. -/
theorem integral_scaledBregman_flat_support {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (a b c : Lp Plane p μ) {t : ℝ} (ht : t ≠ 0)
    (U Y Z : Lp E 2 μ)
    (hpair : ∀ᵐ x ∂μ, ((WithLp.ofLp (b x)) - WithLp.ofLp (c x)) ⬝ᵥ
        (t⁻¹ • (fluxVector p.toReal 1 (WithLp.ofLp (a x) + t • WithLp.ofLp (c x)) -
          fluxVector p.toReal 1 (WithLp.ofLp (a x)))) =
        ⟪U x, Y x - Z x⟫_ℝ) :
    (∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (c x)) t ∂μ) +
      2 * (⟪U, Y⟫_ℝ - ⟪U, Z⟫_ℝ) ≤
    ∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t ∂μ := by
  have hR (v : Lp Plane p μ) := integrable_scaledBregman_flat hp hpTop a v t
  have hinner : Integrable (fun x => ⟪U x, (Y - Z) x⟫_ℝ) μ :=
    L2.integrable_inner U (Y - Z)
  have hpreal : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  have hle : ∀ᵐ x ∂μ, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (c x)) t +
      2 * ⟪U x, (Y - Z) x⟫_ℝ ≤
      scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t := by
    filter_upwards [hpair, Lp.coeFn_sub Y Z] with x hx hsub
    have hsub' : (Y - Z) x = Y x - Z x := hsub
    rw [hsub', ← hx]
    exact scaledBregman_support hpreal ht Matrix.PosDef.one _ _ _
  rw [← inner_sub_right, L2.inner_def, ← integral_const_mul,
    ← integral_add (hR c) (hinner.const_mul _)]
  exact integral_mono_ae ((hR c).add (hinner.const_mul _)) (hR b) hle

#print axioms integral_scaledBregman_flat_support
#print axioms integrable_scaledBregman_flat
#print axioms integral_scaledBregman_flat
#print axioms exists_uniform_integral_scaledBregman_conductivity_bound_flat

end PLaplaceGenus
