import BregmanLowerBound
import BregmanUpperBound
import ConductivityCritical
import EnergyTangent
import FluxFrechet

open Matrix

namespace PLaplaceGenus

/-- The twice-normalized Bregman remainder in a fixed metric chart. -/
noncomputable def scaledBregman (p : ℝ) (G : Mat₂) (a b : Covector) (t : ℝ) : ℝ :=
  2 / t^2 * (energyDensity p G (a + t • b) / p -
    energyDensity p G a / p - t * fluxPair p G a b)

private theorem fluxPair_test_smul (p : ℝ) (G : Mat₂) (v w : Covector) (t : ℝ) :
    fluxPair p G v (t • w) = t * fluxPair p G v w := by
  rw [← dotProduct_fluxVector, smul_dotProduct, smul_eq_mul, dotProduct_fluxVector]

private theorem fluxPair_test_sub (p : ℝ) (G : Mat₂) (v w₁ w₂ : Covector) :
    fluxPair p G v (w₁ - w₂) = fluxPair p G v w₁ - fluxPair p G v w₂ := by
  rw [← dotProduct_fluxVector, sub_dotProduct, dotProduct_fluxVector, dotProduct_fluxVector]

private theorem lengthSq_homogeneous (G : Mat₂) (t : ℝ) (b : Covector) :
    lengthSq G (t • b) = t^2 * lengthSq G b := by
  unfold lengthSq
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

/-- The directional flux difference defines an affine support at every
comparison direction for a nonzero scale, of either sign. -/
theorem scaledBregman_support {p t : ℝ} (hp : 1 < p) (ht : t ≠ 0)
    {G : Mat₂} (hG : G.PosDef) (a b c : Covector) :
    scaledBregman p G a c t +
      2 * ((b - c) ⬝ᵥ (t⁻¹ • (fluxVector p G (a + t • c) - fluxVector p G a))) ≤
      scaledBregman p G a b t := by
  have h := fluxPair_le_energyDensity_sub hp hG (a + t • c) (a + t • b)
  have hsub : (a + t • b) - (a + t • c) = t • (b - c) := by
    rw [smul_sub]
    abel
  rw [hsub, fluxPair_test_smul, fluxPair_test_sub] at h
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / t^2 by positivity)
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_fluxVector,
    dotProduct_fluxVector]
  simp only [fluxPair_test_sub]
  unfold scaledBregman
  have hscale : 2 / t^2 * t = 2 * t⁻¹ := by
    field_simp
  calc
    _ = 2 / t^2 * (energyDensity p G (a + t • c) / p -
          energyDensity p G a / p - t * fluxPair p G a b) +
        (2 / t^2) * (t * (fluxPair p G (a + t • c) b - fluxPair p G (a + t • c) c)) := by
      linear_combination (fluxPair p G a b - fluxPair p G a c +
        (fluxPair p G (a + t • c) c - fluxPair p G (a + t • c) b)) * hscale
    _ ≤ 2 / t^2 * (energyDensity p G (a + t • c) / p -
          energyDensity p G a / p - t * fluxPair p G a b) +
        (2 / t^2) * (energyDensity p G (a + t • b) / p -
          energyDensity p G (a + t • c) / p) :=
      add_le_add_right hs _
    _ = _ := by ring

/-- For a superquadratic exponent a single constant controls the conductivity
quadratic form by the scaled Bregman remainder in every metric chart. -/
theorem exists_uniform_scaledBregman_conductivity_bound {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Mat₂}, G.PosDef → ∀ {t : ℝ}, t ≠ 0 → ∀ a b : Covector,
      b ⬝ᵥ conductivity p G a *ᵥ b ≤ C * scaledBregman p G a b t := by
  let k : ℝ := (1/4 : ℝ) ^ (p-2) * min 1 (p-1) / 64
  have hk : 0 < k := by
    dsimp [k]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (lt_min (by norm_num) (by linarith))) (by norm_num)
  have hC : 0 < (p - 1) / (2 * k) := div_pos (by linarith) (by positivity)
  refine ⟨(p - 1) / (2 * k), hC, ?_⟩
  intro G hG t ht a b
  let K : ℝ := Real.sqrt G.det * Real.sqrt (lengthSq G a) ^ (p - 2) * lengthSq G b
  have hlen : 0 ≤ lengthSq G b := hG.inv.posSemidef.dotProduct_mulVec_nonneg b
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hl := bregman_lower_factored (by linarith : 1 < p) hG a (a + t • b)
  dsimp only at hl
  rw [ite_eq_left hp.le] at hl
  have hsub : a + t • b - a = t • b := by abel
  rw [hsub, lengthSq_homogeneous, fluxPair_test_smul] at hl
  have hpow : Real.sqrt (lengthSq G a) ^ (p - 2) ≤
      (Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G (a + t • b))) ^ (p - 2) :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by linarith)
  have hlow : (k * K) * t^2 ≤ energyDensity p G (a + t • b) / p -
      energyDensity p G a / p - t * fluxPair p G a b := by
    refine le_trans ?_ hl
    have hscaled := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ Real.sqrt G.det * k * (t^2 * lengthSq G b) by positivity)
    dsimp only [k, K] at hscaled ⊢
    linarith only [hscaled]
  have hR : 2 * k * K ≤ scaledBregman p G a b t := by
    unfold scaledBregman
    have heq : 2 / t^2 * (k * K * t^2) = 2 * k * K := by
      rw [mul_comm (k * K) (t^2), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ ht), mul_assoc]
    simpa only [heq] using mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2 / t^2 by positivity)
  have hcond : b ⬝ᵥ conductivity p G a *ᵥ b ≤ (p - 1) * K := by
    by_cases ha : a = 0
    · subst a
      rw [conductivity_zero_of_superquadratic hp, zero_mulVec, dotProduct_zero]
      exact mul_nonneg (by linarith) hK
    · have hu := conductivity_upper p hG ha b
      rw [max_eq_right (by linarith : 1 ≤ p - 1)] at hu
      dsimp [K]
      linarith only [hu]
  refine hcond.trans ?_
  convert mul_le_mul_of_nonneg_left hR hC.le using 1
  field_simp

#print axioms scaledBregman_support
#print axioms exists_uniform_scaledBregman_conductivity_bound

end PLaplaceGenus
