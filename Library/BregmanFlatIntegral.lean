import BregmanPointwiseLimit
import BregmanFixedDominance
import IntegratedBregmanCoercivity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem continuous_flatEnergyDensity {p : ℝ} (hp : 0 ≤ p) :
    Continuous (fun a : Plane => energyDensity p 1 (WithLp.ofLp a)) := by
  have h : Continuous (WithLp.ofLp : Plane → Covector) := PiLp.continuous_ofLp 2 _
  have hq : Continuous (fun a : Plane => lengthSq 1 (WithLp.ofLp a)) :=
    h.dotProduct (continuous_const.matrix_mulVec h)
  unfold energyDensity
  exact continuous_const.mul (hq.rpow_const fun _ => Or.inr (by linarith))

private theorem continuous_flatFluxPair {p : ℝ} (hp : 2 ≤ p) :
    Continuous (fun z : Plane × Plane => fluxPair p 1 (WithLp.ofLp z.1) (WithLp.ofLp z.2)) := by
  have h : Continuous (WithLp.ofLp : Plane → Covector) := PiLp.continuous_ofLp 2 _
  have ha := h.comp (continuous_fst : Continuous (Prod.fst : Plane × Plane → Plane))
  have hb := h.comp (continuous_snd : Continuous (Prod.snd : Plane × Plane → Plane))
  have hG : Continuous (fun z : Plane × Plane => (1 : Mat₂)⁻¹ *ᵥ WithLp.ofLp z.1) :=
    continuous_const.matrix_mulVec ha
  have hq : Continuous (fun z : Plane × Plane => lengthSq 1 (WithLp.ofLp z.1)) := ha.dotProduct hG
  unfold fluxPair
  exact (continuous_const.mul (hq.rpow_const fun _ => Or.inr (by linarith))).mul (hb.dotProduct hG)

/-- On a fixed pair of L^p fields, the superquadratic Bregman integrals
converge to the conductivity energy, including the points where the
background field vanishes. -/
theorem tendsto_integral_scaled_bregman_superquadratic
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ} (hp : 2 < p)
    {a b : X → Plane} (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal p) μ) :
    Tendsto (fun t : ℝ => ∫ x, 2 / t ^ 2 *
      (energyDensity p 1 (WithLp.ofLp (a x + t • b x)) / p -
        energyDensity p 1 (WithLp.ofLp (a x)) / p -
        t * fluxPair p 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x))) ∂μ)
      (𝓝[≠] 0) (𝓝 (∫ x, (WithLp.ofLp (b x)) ⬝ᵥ
        conductivity p 1 (WithLp.ofLp (a x)) *ᵥ (WithLp.ofLp (b x)) ∂μ)) := by
  let C := 2 * ((p - 1) * (2 : ℝ) ^ (p - 2))
  have hE := continuous_flatEnergyDensity (by linarith : 0 ≤ p)
  have hflux := continuous_flatFluxPair hp.le
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * (‖a x‖ ^ (p - 2) * ‖b x‖ ^ 2 + ‖b x‖ ^ p)) ?_ ?_
    ((integrable_superquadratic_majorant hp ha hb).const_mul C) ?_
  · refine Eventually.of_forall fun t => ?_
    have hnormalized (w : X → Plane) (hw : AEStronglyMeasurable w μ) :
        AEStronglyMeasurable (fun x => energyDensity p 1 (WithLp.ofLp (w x)) / p) μ := by
      simpa only [div_eq_mul_inv] using (hE.comp_aestronglyMeasurable hw).mul_const p⁻¹
    exact aestronglyMeasurable_const.mul
      (((hnormalized (a + t • b) (ha.aestronglyMeasurable.add (hb.aestronglyMeasurable.const_smul t))).sub
        (hnormalized a ha.aestronglyMeasurable)).sub
        ((hflux.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable)).const_mul t))
  · have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < 1 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
        with t ht
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht hs
    have ht₀ : t ≠ 0 := ht
    exact Eventually.of_forall fun x => by
      obtain ⟨hn, hle⟩ := scaled_bregman_superquadratic_bounds hp ht₀ hs.le (a x) (b x)
      rwa [Real.norm_of_nonneg hn]
  · exact Eventually.of_forall fun x => by
      have hG : (1 : Mat₂).PosDef := Matrix.PosDef.one
      by_cases h : WithLp.ofLp (a x) = 0
      · simpa only [h, WithLp.ofLp_add, WithLp.ofLp_smul] using
          tendsto_bregman_zero hp hG (WithLp.ofLp (b x))
      · simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using
          tendsto_bregman_nonzero (by linarith : 1 < p) hG h (WithLp.ofLp (b x))

/-- The flat Lp energy along a fixed line has the conductivity quadratic
form as its second-order Bregman limit. -/
theorem tendsto_scaled_Lp_energy_superquadratic {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (h₂ : 2 < p) (u v : Lp Plane p μ) :
    Tendsto (fun t : ℝ => 2 / t ^ 2 *
      (‖u + t • v‖ ^ p.toReal / p.toReal - ‖u‖ ^ p.toReal / p.toReal -
        t * flatFluxL hp hpTop u v)) (𝓝[≠] 0)
      (𝓝 (∫ x, (WithLp.ofLp (v x)) ⬝ᵥ
        conductivity p.toReal 1 (WithLp.ofLp (u x)) *ᵥ (WithLp.ofLp (v x)) ∂μ)) := by
  have hR : 2 < p.toReal := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono hpTop h₂
  have hu : MemLp (u : X → Plane) (ENNReal.ofReal p.toReal) μ := by
    rw [ENNReal.ofReal_toReal hpTop]
    exact Lp.memLp u
  have hv : MemLp (v : X → Plane) (ENNReal.ofReal p.toReal) μ := by
    rw [ENNReal.ofReal_toReal hpTop]
    exact Lp.memLp v
  refine (tendsto_integral_scaled_bregman_superquadratic hR hu hv).congr (fun t => ?_)
  simpa only [scaledBregman, WithLp.ofLp_add, WithLp.ofLp_smul] using
    integral_scaledBregman_flat hp hpTop u v t

/-- The metric factor transports the normalized Bregman integrand to its
flat version, with the same scaling parameter. -/
theorem weighted_scaled_bregman_eq_factor {p σ : ℝ} (hp : 1 < p) (hσ : 0 ≤ σ)
    {G : Mat₂} (hG : G.PosDef) (a b : Plane) (t : ℝ) :
    let A := energyFactorCLM p σ G
    σ * (2 / t ^ 2 *
      (energyDensity p G (WithLp.ofLp (a + t • b)) / p -
        energyDensity p G (WithLp.ofLp a) / p -
        t * fluxPair p G (WithLp.ofLp a) (WithLp.ofLp b))) =
    2 / t ^ 2 *
      (energyDensity p 1 (WithLp.ofLp (A a + t • A b)) / p -
        energyDensity p 1 (WithLp.ofLp (A a)) / p -
        t * fluxPair p 1 (WithLp.ofLp (A a)) (WithLp.ofLp (A b))) := by
  intro A
  have hE (v : Plane) : energyDensity p 1 (WithLp.ofLp (A v)) =
      σ * energyDensity p G (WithLp.ofLp v) := by
    rw [energyDensity_one_eq_norm_rpow]
    exact norm_energyFactor_rpow_of_nonneg (zero_lt_one.trans hp) hσ hG v
  rw [← A.map_smul, ← A.map_add, hE, hE, ← weighted_fluxPair_eq_factor hp hσ hG]
  ring

/-- The finite conductivity integrand transforms by the metric factor for
every nonquadratic exponent. At a subquadratic zero the accompanying
admissibility condition is imposed on the variation separately. -/
theorem weighted_conductivity_square_eq_factor_of_ne_two {p σ : ℝ}
    (hp : 1 < p) (hp₂ : p ≠ 2) (hσ : 0 ≤ σ)
    {G : Mat₂} (hG : G.PosDef) (a b : Plane) :
    let A := energyFactorCLM p σ G
    σ * ((WithLp.ofLp b) ⬝ᵥ conductivity p G (WithLp.ofLp a) *ᵥ (WithLp.ofLp b)) =
    (WithLp.ofLp (A b)) ⬝ᵥ conductivity p 1 (WithLp.ofLp (A a)) *ᵥ (WithLp.ofLp (A b)) := by
  intro A
  rcases hσ.eq_or_lt with hzero | hσpos
  · have hAb : A b = 0 := by
      have hpow := norm_energyFactor_rpow_of_nonneg (zero_lt_one.trans hp) hσ hG b
      change ‖A b‖ ^ p = _ at hpow
      rw [← hzero, zero_mul, Real.rpow_eq_zero (norm_nonneg _) (ne_of_gt (zero_lt_one.trans hp)),
        norm_eq_zero] at hpow
      exact hpow
    simp [← hzero, hAb]
  by_cases ha : a = 0
  · simp [ha, conductivity_zero_of_exponent_ne_two hp₂]
  have hAa : A a ≠ 0 := by
    intro hz
    have hnorm := norm_le_energyFactorCLM (p := p) hσpos hG a
    change ‖a‖ ≤ _ * ‖A a‖ at hnorm
    rw [hz, norm_zero, mul_zero, norm_le_zero_iff] at hnorm
    exact ha hnorm
  have hpoint (K : Mat₂) (hK : K.PosDef) {v : Plane} (hv : v ≠ 0) (w : Plane) :
      Tendsto (fun t : ℝ => 2 / t ^ 2 *
        (energyDensity p K (WithLp.ofLp (v + t • w)) / p -
          energyDensity p K (WithLp.ofLp v) / p -
          t * fluxPair p K (WithLp.ofLp v) (WithLp.ofLp w))) (𝓝[≠] 0)
        (𝓝 ((WithLp.ofLp w) ⬝ᵥ conductivity p K (WithLp.ofLp v) *ᵥ (WithLp.ofLp w))) := by
    have hv' : WithLp.ofLp v ≠ 0 := by simpa using hv
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul] using
      tendsto_bregman_nonzero hp hK hv' (WithLp.ofLp w)
  exact tendsto_nhds_unique
    (((hpoint G hG ha b).const_mul σ).congr (weighted_scaled_bregman_eq_factor hp hσ hG a b))
    (hpoint 1 Matrix.PosDef.one hAa (A b))

/-- The conductivity quadratic form transforms by the same metric factor,
even at critical points and where the partition weight vanishes. -/
theorem weighted_conductivity_square_eq_factor {p σ : ℝ} (hp : 2 < p) (hσ : 0 ≤ σ)
    {G : Mat₂} (hG : G.PosDef) (a b : Plane) :
    let A := energyFactorCLM p σ G
    σ * ((WithLp.ofLp b) ⬝ᵥ conductivity p G (WithLp.ofLp a) *ᵥ (WithLp.ofLp b)) =
    (WithLp.ofLp (A b)) ⬝ᵥ conductivity p 1 (WithLp.ofLp (A a)) *ᵥ (WithLp.ofLp (A b)) :=
  weighted_conductivity_square_eq_factor_of_ne_two (by linarith) (ne_of_gt hp) hσ hG a b

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_integral_scaled_bregman_superquadratic
#print axioms PLaplaceGenus.tendsto_scaled_Lp_energy_superquadratic
#print axioms PLaplaceGenus.weighted_conductivity_square_eq_factor
#print axioms PLaplaceGenus.weighted_conductivity_square_eq_factor_of_ne_two
