import IntegratedBregmanCoercivity
import BregmanPointwiseLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- For a bounded background in the subquadratic range, finite conductivity
controls the ordinary quadratic energy of a variation that vanishes where
the background is zero. -/
theorem energyDensity_two_le_conductivity_of_bounded_background
    {p R : ℝ} (hp : 1 < p) (hp₂ : p < 2) {G : Mat₂} (hG : G.PosDef)
    (a b : Covector) (ha : Real.sqrt (lengthSq G a) ≤ R) (hz : a = 0 → b = 0) :
    (R ^ (p - 2) * min 1 (p - 1)) * energyDensity 2 G b ≤
      b ⬝ᵥ conductivity p G a *ᵥ b := by
  by_cases hzero : a = 0
  · simp [hz hzero, energyDensity, lengthSq]
  have hlength : 0 < lengthSq G a := hG.inv.dotProduct_mulVec_pos hzero
  have hlengthb : 0 ≤ lengthSq G b := hG.inv.posSemidef.dotProduct_mulVec_nonneg _
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hlength) ha (sub_nonpos.mpr hp₂.le)
  have hm : 0 ≤ min 1 (p - 1) := le_min zero_le_one (sub_nonneg.mpr hp.le)
  rw [energyDensity, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  calc
    _ = R ^ (p - 2) * (Real.sqrt G.det * (min 1 (p - 1) * lengthSq G b)) := by ring
    _ ≤ Real.sqrt (lengthSq G a) ^ (p - 2) *
        (Real.sqrt G.det * (min 1 (p - 1) * lengthSq G b)) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hm hlengthb))
    _ = (Real.sqrt G.det * Real.sqrt (lengthSq G a) ^ (p - 2)) *
        (min 1 (p - 1) * lengthSq G b) := by ring
    _ ≤ _ := conductivity_coercive p hG hzero _

/-- Away from a zero background, the scaled subquadratic remainder is
controlled by its limiting conductivity quadratic form. -/
theorem exists_scaledBregman_subquadratic_bound {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) :
    ∃ C > 0, ∀ (a b : Plane), (a = 0 → b = 0) → ∀ t : ℝ, t ≠ 0 →
      let u := WithLp.ofLp a
      let v := WithLp.ofLp b
      0 ≤ scaledBregman p 1 u v t ∧
      scaledBregman p 1 u v t ≤ C * (v ⬝ᵥ conductivity p 1 u *ᵥ v) := by
  let K := (1 + (3 : ℝ) ^ p / p + (2 : ℝ) ^ (p - 1)) * (1 / 2 : ℝ) ^ (p - 2)
  let m := min 1 (p - 1)
  have hK : 0 < K := (bregman_upper_constants_pos hp).2
  have hm : 0 < m := lt_min zero_lt_one (by linarith)
  have hG : (1 : Mat₂).PosDef := Matrix.PosDef.one
  refine ⟨(2 * K) / m, div_pos (by positivity) hm, ?_⟩
  intro a b hab t ht u v
  have hsupport := scaledBregman_support hp ht hG u v 0
  have hnonneg : 0 ≤ scaledBregman p 1 u v t := by
    simpa [scaledBregman, fluxPair] using hsupport
  refine ⟨hnonneg, ?_⟩
  by_cases ha : a = 0
  · have hb := hab ha
    have hv : v = 0 := by simp [v, hb]
    simp [hv, scaledBregman, fluxPair]
  · have hu : u ≠ 0 := by
      intro hu
      exact ha ((WithLp.ofLp_injective 2) hu)
    have hc := conductivity_coercive p hG hu v
    change (Real.sqrt ((1 : Mat₂).det) * Real.sqrt (lengthSq 1 (WithLp.ofLp a)) ^ (p - 2)) *
      (m * lengthSq 1 (WithLp.ofLp b)) ≤ _ at hc
    rw [lengthSq_one_eq_norm_sq, lengthSq_one_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
      Matrix.det_one, Real.sqrt_one, one_mul] at hc
    have hnorm : ‖t • b‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * ‖b‖ ^ (2 : ℕ) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have huv : fluxPair p 1 u (WithLp.ofLp (t • b)) = t * fluxPair p 1 u v := by
      change fluxPair p 1 u (t • v) = _
      simp only [fluxPair, smul_dotProduct, smul_eq_mul]
      ring
    have hupper := bregman_upper_subquadratic hp hp₂ a (t • b) ha
    rw [huv, hnorm] at hupper
    have hbound := mul_le_mul_of_nonneg_left hupper (show 0 ≤ 2 / t ^ (2 : ℕ) by positivity)
    have hscaled :
        (2 / t ^ (2 : ℕ)) * (K * ‖a‖ ^ (p - 2) * (t ^ (2 : ℕ) * ‖b‖ ^ (2 : ℕ))) =
          2 * K * (‖a‖ ^ (p - 2) * ‖b‖ ^ (2 : ℕ)) := by
      field_simp [ht]
    rw [hscaled] at hbound
    calc
      _ ≤ 2 * K * (‖a‖ ^ (p - 2) * ‖b‖ ^ (2 : ℕ)) := hbound
      _ = ((2 * K) / m) * (‖a‖ ^ (p - 2) * (m * ‖b‖ ^ (2 : ℕ))) := by
        field_simp [hm.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- For admissible fixed subquadratic directions, the critical set contributes
zero. On the noncritical set, the conductivity energy is an integrable
majorant for the scaled remainders. -/
theorem tendsto_integral_scaledBregman_subquadratic
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp₂ : p < 2) (a b : Lp Plane p μ)
    (hcrit : ∀ᵐ x ∂μ, a x = 0 → b x = 0)
    (hQ : Integrable (fun x => (WithLp.ofLp (b x)) ⬝ᵥ
      conductivity p.toReal 1 (WithLp.ofLp (a x)) *ᵥ (WithLp.ofLp (b x))) μ) :
    Tendsto (fun t : ℝ => ∫ x, scaledBregman p.toReal 1
      (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t ∂μ)
      (𝓝[≠] 0) (𝓝 (∫ x, (WithLp.ofLp (b x)) ⬝ᵥ
      conductivity p.toReal 1 (WithLp.ofLp (a x)) *ᵥ (WithLp.ofLp (b x)) ∂μ)) := by
  have hpTop : p ≠ ⊤ := ne_top_of_lt (hp₂.trans (ENNReal.ofNat_lt_top (n := 2)))
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hp₂
  obtain ⟨C, _, hC⟩ := exists_scaledBregman_subquadratic_bound hpR hp₂R
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ((WithLp.ofLp (b x)) ⬝ᵥ conductivity p.toReal 1
      (WithLp.ofLp (a x)) *ᵥ (WithLp.ofLp (b x)))) ?_ ?_ (hQ.const_mul C) ?_
  · exact Eventually.of_forall fun t => (integrable_scaledBregman_flat hp hpTop a b t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ ({0} : Set ℝ)ᶜ)
    have ht₀ : t ≠ 0 := ht
    filter_upwards [hcrit] with x hx
    obtain ⟨hn, hle⟩ := hC (a x) (b x) hx t ht₀
    simpa only [Real.norm_of_nonneg hn] using hle
  · filter_upwards [hcrit] with x hcritx
    by_cases h : a x = 0
    · simp [h, hcritx h, scaledBregman, fluxPair]
    · have hu : WithLp.ofLp (a x) ≠ 0 := by
        intro hu
        exact h ((WithLp.ofLp_injective 2) hu)
      exact tendsto_bregman_nonzero hpR Matrix.PosDef.one hu _

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_scaledBregman_subquadratic_bound
#print axioms PLaplaceGenus.tendsto_integral_scaledBregman_subquadratic
#print axioms PLaplaceGenus.energyDensity_two_le_conductivity_of_bounded_background
