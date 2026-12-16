import BregmanUpperBound
import EnergyTangent
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory Matrix

namespace PLaplaceGenus

private theorem mixed_pow_bound {p A B : ℝ} (hp : 2 < p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A ^ (p - 2) * B ^ (2 : ℕ) ≤ ((p - 2) / p) * A ^ p + (2 / p) * B ^ p := by
  have hp0 : 0 < p := by linarith
  have hw : (p - 2) / p + 2 / p = 1 := by field_simp; ring
  have h := Real.geom_mean_le_arith_mean2_weighted
    (div_nonneg (sub_nonneg.mpr hp.le) hp0.le) (div_nonneg (by norm_num) hp0.le)
    (Real.rpow_nonneg hA p) (Real.rpow_nonneg hB p) hw
  rw [← Real.rpow_mul hA, ← Real.rpow_mul hB,
    show p * ((p - 2) / p) = p - 2 by field_simp,
    show p * (2 / p) = 2 by field_simp, Real.rpow_two] at h
  exact h

/-- The mixed-power majorant for the superquadratic Bregman remainder is integrable. -/
theorem integrable_superquadratic_majorant {X E : Type*}
    [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {a b : X → E} {p : ℝ}
    (hp : 2 < p) (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖a x‖ ^ (p - 2) * ‖b x‖ ^ (2 : ℕ) + ‖b x‖ ^ p) μ := by
  have hp0 : 0 < p := by linarith
  have hne : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have ia : Integrable (fun x => ‖a x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using ha.integrable_norm_rpow hne ENNReal.ofReal_ne_top
  have ib : Integrable (fun x => ‖b x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using hb.integrable_norm_rpow hne ENNReal.ofReal_ne_top
  have ham : AEStronglyMeasurable (fun x => ‖a x‖ ^ (p - 2)) μ :=
    (Real.continuous_rpow_const (sub_nonneg.mpr hp.le)).comp_aestronglyMeasurable ha.aestronglyMeasurable.norm
  have hbm : AEStronglyMeasurable (fun x => ‖b x‖ ^ (2 : ℕ)) μ := hb.aestronglyMeasurable.norm.pow 2
  have hmix : Integrable (fun x => ‖a x‖ ^ (p - 2) * ‖b x‖ ^ (2 : ℕ)) μ :=
    ((ia.const_mul ((p - 2) / p)).add (ib.const_mul (2 / p))).mono'
      (ham.mul hbm) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
        exact mixed_pow_bound hp (norm_nonneg _) (norm_nonneg _))
  exact hmix.add ib

/-- The scaled Bregman remainder is nonnegative for any nonzero scale, and
admits a single mixed-power bound when the absolute scale is at most one. -/
theorem scaled_bregman_superquadratic_bounds {p t : ℝ} (hp : 2 < p)
    (ht : t ≠ 0) (ht₁ : |t| ≤ 1) (a b : EuclideanSpace ℝ (Fin 2)) :
    let R := 2 / t ^ (2 : ℕ) *
      (energyDensity p 1 (WithLp.ofLp (a + t • b)) / p -
        energyDensity p 1 (WithLp.ofLp a) / p -
        t * fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp b))
    0 ≤ R ∧ R ≤ 2 * ((p - 1) * (2 : ℝ) ^ (p - 2)) *
      (‖a‖ ^ (p - 2) * ‖b‖ ^ (2 : ℕ) + ‖b‖ ^ p) := by
  let A := (p - 1) * (2 : ℝ) ^ (p - 2)
  let F := energyDensity p 1 (WithLp.ofLp (a + t • b)) / p -
    energyDensity p 1 (WithLp.ofLp a) / p - t * fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp b)
  change 0 ≤ 2 / t ^ (2 : ℕ) * F ∧
    2 / t ^ (2 : ℕ) * F ≤ 2 * A * (‖a‖ ^ (p - 2) * ‖b‖ ^ (2 : ℕ) + ‖b‖ ^ p)
  have hflux : fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp (t • b)) =
      t * fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp b) := by
    change fluxPair p 1 (WithLp.ofLp a) (t • WithLp.ofLp b) = _
    simp only [fluxPair, smul_dotProduct, smul_eq_mul]
    ring
  have hF : 0 ≤ F := by
    have h := fluxPair_le_energyDensity_sub (by linarith : (1 : ℝ) < p)
      (Matrix.PosDef.one : (1 : Mat₂).PosDef) (WithLp.ofLp a) (WithLp.ofLp (a + t • b))
    have heq : WithLp.ofLp (a + t • b) - WithLp.ofLp a = WithLp.ofLp (t • b) := by
      change WithLp.ofLp a + WithLp.ofLp (t • b) - WithLp.ofLp a = _
      abel
    rw [heq, hflux] at h
    exact sub_nonneg.mpr h
  have ht₂ : 0 < t ^ (2 : ℕ) := sq_pos_of_ne_zero ht
  refine ⟨mul_nonneg (div_nonneg (by norm_num) ht₂.le) hF, ?_⟩
  have hsq : ‖t • b‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * ‖b‖ ^ (2 : ℕ) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpow : ‖t • b‖ ^ p ≤ t ^ (2 : ℕ) * ‖b‖ ^ p := by
    rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _), ← sq_abs,
      ← Real.rpow_two]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ht₁ (by norm_num) hp.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hA : 0 ≤ A := mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
  have hu := bregman_upper_superquadratic hp a (t • b)
  rw [hflux, hsq] at hu
  have hFub : F ≤ t ^ (2 : ℕ) * (A * (‖a‖ ^ (p - 2) * ‖b‖ ^ (2 : ℕ) + ‖b‖ ^ p)) := by
    calc
      _ ≤ A * (‖a‖ ^ (p - 2) * (t ^ (2 : ℕ) * ‖b‖ ^ (2 : ℕ)) + ‖t • b‖ ^ p) := hu
      _ ≤ A * (‖a‖ ^ (p - 2) * (t ^ (2 : ℕ) * ‖b‖ ^ (2 : ℕ)) + t ^ (2 : ℕ) * ‖b‖ ^ p) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hpow) hA
      _ = _ := by ring
  calc
    _ ≤ (2 / t ^ (2 : ℕ)) *
        (t ^ (2 : ℕ) * (A * (‖a‖ ^ (p - 2) * ‖b‖ ^ (2 : ℕ) + ‖b‖ ^ p))) :=
      mul_le_mul_of_nonneg_left hFub (div_nonneg (by norm_num) ht₂.le)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ ht₂.ne']; ring

end PLaplaceGenus

#print axioms PLaplaceGenus.integrable_superquadratic_majorant
#print axioms PLaplaceGenus.scaled_bregman_superquadratic_bounds
