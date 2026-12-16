import MetricSupport.Flux
import MetricSupport.FluxBound
import BregmanSegment
import Mathlib.Algebra.Order.Star.Real

noncomputable section

namespace PLaplaceGenus

open Matrix

/-- The linearized conductivity is bounded by the larger eigenvalue. -/
theorem conductivity_upper (p : ℝ) {G : Mat₂} (hG : G.PosDef)
    {v : Covector} (hv : v ≠ 0) (h : Covector) :
    h ⬝ᵥ conductivity p G v *ᵥ h ≤
      (Real.sqrt G.det * Real.sqrt (lengthSq G v) ^ (p - 2)) *
        (max 1 (p - 1) * lengthSq G h) := by
  let q := lengthSq G v
  let d := lengthSq G h
  let b := h ⬝ᵥ G⁻¹ *ᵥ v
  have hq : 0 < q := by simpa [q, lengthSq] using hG.inv.dotProduct_mulVec_pos hv
  have hd : 0 ≤ d := by
    simpa [d, lengthSq] using hG.inv.posSemidef.dotProduct_mulVec_nonneg h
  let normed := G⁻¹.toSeminormedAddCommGroup hG.inv.posSemidef
  let innerSpace := G⁻¹.toInnerProductSpace hG.inv.posSemidef
  have hn (w : Covector) : @norm Covector normed.toNorm w = Real.sqrt (lengthSq G w) := by
    rw [@norm_eq_sqrt_real_inner Covector normed innerSpace]
    change Real.sqrt ((G⁻¹ *ᵥ w) ⬝ᵥ star w) = _
    rw [dotProduct_comm]
    simp [lengthSq]
  have hcs : |b| ≤ Real.sqrt d * Real.sqrt q := by
    have hinner := @abs_real_inner_le_norm Covector normed innerSpace h v
    rw [hn, hn] at hinner
    change |(G⁻¹ *ᵥ v) ⬝ᵥ star h| ≤ _ at hinner
    rw [dotProduct_comm] at hinner
    simpa [b, d, q] using hinner
  have hbsq : b ^ 2 ≤ d * q := by
    have hs := pow_le_pow_left₀ (abs_nonneg b) hcs 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt hq.le] at hs
  have hratio : b ^ 2 / q ≤ d := (div_le_iff₀ hq).mpr hbsq
  have hupper : d + (p - 2) * (b ^ 2 / q) ≤ max 1 (p - 1) * d := by
    by_cases hp : 2 ≤ p
    · rw [max_eq_right (by linarith : 1 ≤ p - 1)]
      have hm := mul_le_mul_of_nonneg_left hratio (by linarith : 0 ≤ p - 2)
      linarith only [hm]
    · rw [max_eq_left (by linarith : p - 1 ≤ 1), one_mul]
      have hm := mul_nonpos_of_nonpos_of_nonneg (by linarith : p - 2 ≤ 0)
        (div_nonneg (sq_nonneg b) hq.le)
      linarith
  simp only [conductivity, smul_mulVec, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (G⁻¹ *ᵥ v) h]
  change Real.sqrt G.det * Real.sqrt q ^ (p - 2) * (d + (p - 2) / q * (b * b)) ≤
    Real.sqrt G.det * Real.sqrt q ^ (p - 2) * (max 1 (p - 1) * d)
  rw [show (p - 2) / q * (b * b) = (p - 2) * (b ^ 2 / q) by ring]
  exact mul_le_mul_of_nonneg_left hupper (by positivity)

open MeasureTheory Set
open scoped Interval

private theorem lengthSq_one (v : EuclideanSpace ℝ (Fin 2)) :
    lengthSq 1 (WithLp.ofLp v) = ‖v‖ ^ (2 : ℕ) := by
  rw [lengthSq, inv_one, one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp only [dotProduct, pow_two]

/-- A nonnegative-exponent upper bound for the Euclidean Bregman remainder. -/
theorem bregman_upper_sum {p : ℝ} (hp : 2 < p)
    (a d : EuclideanSpace ℝ (Fin 2)) :
    energyDensity p 1 (WithLp.ofLp (a + d)) / p -
      energyDensity p 1 (WithLp.ofLp a) / p -
        fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp d) ≤
      (p - 1) * (‖a‖ + ‖d‖) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by
  let ac : Covector := WithLp.ofLp a
  let dc : Covector := WithLp.ofLp d
  let bc : Covector := ac + dc
  let q (t : ℝ) := dc ⬝ᵥ conductivity p 1 (ac + t • dc) *ᵥ dc
  have hG : (1 : Mat₂).PosDef := Matrix.PosDef.one
  have hi := intervalIntegrable_conductivity_along_segment (by linarith : 1 < p) hG ac bc
  have hdiff : bc - ac = dc := by simp [bc]
  rw [hdiff] at hi
  have hwi : IntervalIntegrable (fun t : ℝ => (1 - t) * q t) volume 0 1 :=
    hi.continuousOn_mul (by fun_prop)
  have hi0 : IntervalIntegrable (fun _ : ℝ => (p - 1) * (‖a‖ + ‖d‖) ^ (p - 2) * ‖d‖ ^ (2 : ℕ)) volume 0 1 :=
    intervalIntegrable_const
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - t) * q t ≤ (p - 1) * (‖a‖ + ‖d‖) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by
    have hnorm : ‖a + t • d‖ ≤ ‖a‖ + ‖d‖ := by
      calc
        _ ≤ ‖a‖ + ‖t • d‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg d) ht.2) ‖a‖
    have hpow : ‖a + t • d‖ ^ (p - 2) ≤ (‖a‖ + ‖d‖) ^ (p - 2) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
    have hq : q t ≤ (p - 1) * ‖a + t • d‖ ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by
      by_cases hz : ac + t • dc = 0
      · have hp' : p - 2 ≠ 0 := by linarith
        have hzero : q t = 0 := by
          dsimp [q]
          rw [hz]
          simp [conductivity, lengthSq, Real.zero_rpow hp']
        rw [hzero]
        exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _)
      · have hb := conductivity_upper p hG hz dc
        rw [max_eq_right (by linarith : (1 : ℝ) ≤ p - 1)] at hb
        have hvec : ac + t • dc = WithLp.ofLp (a + t • d) := rfl
        rw [hvec, lengthSq_one, lengthSq_one, Real.sqrt_sq (norm_nonneg _)] at hb
        change q t ≤ _ at hb
        simp only [Matrix.det_one, Real.sqrt_one, one_mul] at hb
        nlinarith
    have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
    have ht1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hp1 : 0 ≤ p - 1 := by linarith
    have hnon : 0 ≤ (p - 1) * (‖a‖ + ‖d‖) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := mul_nonneg (mul_nonneg hp1 (Real.rpow_nonneg (by positivity) _)) (sq_nonneg _)
    calc
      _ ≤ (1 - t) * ((p - 1) * ‖a + t • d‖ ^ (p - 2) * ‖d‖ ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hq ht0
      _ ≤ (p - 1) * (‖a‖ + ‖d‖) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by
        have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hp1) (sq_nonneg ‖d‖)
        exact (mul_le_mul_of_nonneg_left hh ht0).trans (mul_le_of_le_one_left hnon ht1)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 1 by norm_num) hwi hi0 hpoint
  have hident := bregman_integral_of_segment (by linarith : 1 < p) hG ac bc
  rw [hdiff] at hident
  have hid : (∫ _ in (0 : ℝ)..1, (p - 1) * (‖a‖ + ‖d‖) ^ (p - 2) * ‖d‖ ^ (2 : ℕ)) =
      (p - 1) * (‖a‖ + ‖d‖) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by simp
  rw [hid] at hmono
  change energyDensity p 1 bc / p - energyDensity p 1 ac / p - fluxPair p 1 ac dc ≤ _
  rw [hident]
  exact hmono

/-- The Bregman remainder has the separated-power upper bound used for
fixed competitors when p > 2. -/
theorem bregman_upper_superquadratic {p : ℝ} (hp : 2 < p)
    (a d : EuclideanSpace ℝ (Fin 2)) :
    energyDensity p 1 (WithLp.ofLp (a + d)) / p -
      energyDensity p 1 (WithLp.ofLp a) / p -
        fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp d) ≤
      ((p - 1) * (2 : ℝ) ^ (p - 2)) *
        (‖a‖ ^ (p - 2) * ‖d‖ ^ (2 : ℕ) + ‖d‖ ^ p) := by
  let r := p - 2
  let A := ‖a‖
  let D := ‖d‖
  have hr : 0 < r := by dsimp [r]; linarith
  have hA : 0 ≤ A := norm_nonneg _
  have hD : 0 ≤ D := norm_nonneg _
  have hm : 0 ≤ max A D := le_trans hA (le_max_left _ _)
  have hsum : A + D ≤ 2 * max A D := by
    have h1 := le_max_left A D
    have h2 := le_max_right A D
    linarith
  have hpower : (A + D) ^ r ≤ 2 ^ r * (A ^ r + D ^ r) := by
    calc
      _ ≤ (2 * max A D) ^ r := Real.rpow_le_rpow (add_nonneg hA hD) hsum hr.le
      _ = 2 ^ r * (max A D) ^ r := Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) hm
      _ ≤ 2 ^ r * (A ^ r + D ^ r) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
        rcases le_total A D with h | h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (Real.rpow_nonneg hA _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (Real.rpow_nonneg hD _)
  have hd : D ^ r * D ^ (2 : ℕ) = D ^ p := by
    have htwo : D ^ (2 : ℕ) = D ^ (2 : ℝ) := (Real.rpow_two D).symm
    rw [htwo, ← Real.rpow_add_of_nonneg hD hr.le (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
    congr 1
    dsimp [r]
    ring
  have h₁ := bregman_upper_sum hp a d
  have h₂ : (p - 1) * (A + D) ^ r * D ^ (2 : ℕ) ≤
      (p - 1) * (2 ^ r * (A ^ r + D ^ r)) * D ^ (2 : ℕ) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpower (by linarith)) (sq_nonneg _)
  calc
    _ ≤ (p - 1) * (A + D) ^ r * D ^ (2 : ℕ) := h₁
    _ ≤ _ := h₂
    _ = _ := by rw [← hd]; ring

/-- In the singular range, small increments stay away from zero and give
the local quadratic Bregman upper bound. -/
theorem bregman_upper_subquadratic_small {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (a d : EuclideanSpace ℝ (Fin 2)) (ha : a ≠ 0) (hd : ‖d‖ ≤ ‖a‖ / 2) :
    energyDensity p 1 (WithLp.ofLp (a + d)) / p -
      energyDensity p 1 (WithLp.ofLp a) / p -
        fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp d) ≤
      (‖a‖ / 2) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by
  let ac : Covector := WithLp.ofLp a
  let dc : Covector := WithLp.ofLp d
  let bc : Covector := ac + dc
  let q (t : ℝ) := dc ⬝ᵥ conductivity p 1 (ac + t • dc) *ᵥ dc
  have hG : (1 : Mat₂).PosDef := Matrix.PosDef.one
  have hi := intervalIntegrable_conductivity_along_segment hp hG ac bc
  have hdiff : bc - ac = dc := by simp [bc]
  rw [hdiff] at hi
  have hwi : IntervalIntegrable (fun t : ℝ => (1 - t) * q t) volume 0 1 :=
    hi.continuousOn_mul (by fun_prop)
  have hi0 : IntervalIntegrable (fun _ : ℝ => (‖a‖ / 2) ^ (p - 2) * ‖d‖ ^ (2 : ℕ)) volume 0 1 :=
    intervalIntegrable_const
  have ha0 : 0 < ‖a‖ / 2 := half_pos (norm_pos_iff.mpr ha)
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 - t) * q t ≤ (‖a‖ / 2) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by
    have hnorm : ‖a‖ / 2 ≤ ‖a + t • d‖ := by
      have htriangle : ‖a‖ ≤ ‖a + t • d‖ + ‖t • d‖ := by
        have h := norm_add_le (a + t • d) (-(t • d))
        simpa using h
      have htd : ‖t • d‖ ≤ ‖d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      linarith
    have hpow : ‖a + t • d‖ ^ (p - 2) ≤ (‖a‖ / 2) ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos ha0 hnorm (by linarith)
    have hz : ac + t • dc ≠ 0 := by
      intro hz
      have : a + t • d = 0 := WithLp.ofLp_injective 2 hz
      rw [this, norm_zero] at hnorm
      linarith
    have hb := conductivity_upper p hG hz dc
    rw [max_eq_left (by linarith : p - 1 ≤ 1), one_mul] at hb
    have hvec : ac + t • dc = WithLp.ofLp (a + t • d) := rfl
    rw [hvec, lengthSq_one, lengthSq_one, Real.sqrt_sq (norm_nonneg _)] at hb
    change q t ≤ _ at hb
    simp only [Matrix.det_one, Real.sqrt_one, one_mul] at hb
    have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
    have ht1 : 1 - t ≤ 1 := by linarith [ht.1]
    have hnon : 0 ≤ (‖a‖ / 2) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) :=
      mul_nonneg (Real.rpow_nonneg ha0.le _) (sq_nonneg _)
    calc
      _ ≤ (1 - t) * (‖a + t • d‖ ^ (p - 2) * ‖d‖ ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left hb ht0
      _ ≤ _ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) ht0).trans
        (mul_le_of_le_one_left hnon ht1)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (show (0 : ℝ) ≤ 1 by norm_num) hwi hi0 hpoint
  have hident := bregman_integral_of_segment hp hG ac bc
  rw [hdiff] at hident
  have hid : (∫ _ in (0 : ℝ)..1, (‖a‖ / 2) ^ (p - 2) * ‖d‖ ^ (2 : ℕ)) =
      (‖a‖ / 2) ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by simp
  rw [hid] at hmono
  change energyDensity p 1 bc / p - energyDensity p 1 ac / p - fluxPair p 1 ac dc ≤ _
  rw [hident]
  exact hmono

private theorem energyDensity_one (p : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    energyDensity p 1 (WithLp.ofLp v) = ‖v‖ ^ p := by
  rw [energyDensity, Matrix.det_one, Real.sqrt_one, one_mul, lengthSq_one,
    ← Real.rpow_natCast_mul (norm_nonneg v)]
  congr 1
  ring

/-- The singular-range upper bound for increments at least half as large as
the background gradient. -/
theorem bregman_upper_subquadratic_large {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (a d : EuclideanSpace ℝ (Fin 2)) (ha : a ≠ 0) (hd : ‖a‖ / 2 ≤ ‖d‖) :
    energyDensity p 1 (WithLp.ofLp (a + d)) / p -
      energyDensity p 1 (WithLp.ofLp a) / p -
        fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp d) ≤
      (((3 : ℝ) ^ p / p + (2 : ℝ) ^ (p - 1)) * (1 / 2 : ℝ) ^ (p - 2)) *
        ‖a‖ ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by
  let A := ‖a‖
  let D := ‖d‖
  have hA : 0 < A := norm_pos_iff.mpr ha
  have hD : 0 < D := lt_of_lt_of_le (half_pos hA) hd
  have hAr : A ≤ 2 * D := by linarith
  have hsum : ‖a + d‖ ≤ 3 * D := (norm_add_le a d).trans (by dsimp [A, D] at *; linarith)
  have hp0 : 0 < p := by linarith
  have he : ‖a + d‖ ^ p / p ≤ (3 * D) ^ p / p :=
    div_le_div_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hsum hp0.le) hp0.le
  have hf := abs_fluxPair_le hp (Matrix.PosDef.one : (1 : Mat₂).PosDef)
    (WithLp.ofLp a) (WithLp.ofLp d)
  rw [Matrix.det_one, Real.sqrt_one, one_mul, lengthSq_one, lengthSq_one,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hf
  have hf' : |fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp d)| ≤ (2 * D) ^ (p - 1) * D := by
    exact hf.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hA.le hAr (by linarith)) hD.le)
  have hsmall : D ^ (p - 2) ≤ (A / 2) ^ (p - 2) :=
    Real.rpow_le_rpow_of_nonpos (half_pos hA) hd (by linarith)
  have hpower : D ^ p = D ^ (p - 2) * D ^ (2 : ℕ) := by
    rw [← Real.rpow_two, ← Real.rpow_add hD]
    congr 1
    ring
  have hpowmul : (A / 2) ^ (p - 2) = (1 / 2 : ℝ) ^ (p - 2) * A ^ (p - 2) := by
    rw [show A / 2 = (1 / 2 : ℝ) * A by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hA.le]
  have hbig : D ^ p ≤ ((1 / 2 : ℝ) ^ (p - 2) * A ^ (p - 2)) * D ^ (2 : ℕ) := by
    rw [hpower, ← hpowmul]
    exact mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
  have hconst : 0 ≤ (3 : ℝ) ^ p / p + (2 : ℝ) ^ (p - 1) := by positivity
  have hthird : (3 * D) ^ p / p = ((3 : ℝ) ^ p / p) * D ^ p := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hD.le]
    ring
  have htwo : (2 * D) ^ (p - 1) * D = (2 : ℝ) ^ (p - 1) * D ^ p := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD.le]
    have h := Real.rpow_add_one hD.ne' (p - 1)
    have h' : p - 1 + 1 = p := by ring
    rw [h'] at h
    rw [h]
    ring
  rw [hthird] at he
  rw [energyDensity_one, energyDensity_one]
  rw [htwo] at hf'
  calc
    _ ≤ ((3 : ℝ) ^ p / p + (2 : ℝ) ^ (p - 1)) * D ^ p := by
      have haE : 0 ≤ A ^ p / p := div_nonneg (Real.rpow_nonneg hA.le _) hp0.le
      have hflo := neg_le_of_abs_le hf'
      dsimp [A, D] at *
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hbig hconst
    _ = _ := by dsimp [A, D]; ring

/-- In the singular range, the Bregman remainder is bounded by the quadratic
weighted energy whenever the background is nonzero. -/
theorem bregman_upper_subquadratic {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (a d : EuclideanSpace ℝ (Fin 2)) (ha : a ≠ 0) :
    energyDensity p 1 (WithLp.ofLp (a + d)) / p -
      energyDensity p 1 (WithLp.ofLp a) / p -
        fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp d) ≤
      ((1 + (3 : ℝ) ^ p / p + (2 : ℝ) ^ (p - 1)) * (1 / 2 : ℝ) ^ (p - 2)) *
        ‖a‖ ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := by
  have hA : 0 ≤ ‖a‖ := norm_nonneg _
  have hhalf : (‖a‖ / 2) ^ (p - 2) = (1 / 2 : ℝ) ^ (p - 2) * ‖a‖ ^ (p - 2) := by
    rw [show ‖a‖ / 2 = (1 / 2 : ℝ) * ‖a‖ by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hA]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ (p - 2) * ‖a‖ ^ (p - 2) * ‖d‖ ^ (2 : ℕ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hA _)) (sq_nonneg _)
  have hcoef : 0 ≤ (3 : ℝ) ^ p / p + (2 : ℝ) ^ (p - 1) := by positivity
  by_cases hd : ‖d‖ ≤ ‖a‖ / 2
  · have h := bregman_upper_subquadratic_small hp hp₂ a d ha hd
    rw [hhalf] at h
    calc
      _ ≤ ((1 / 2 : ℝ) ^ (p - 2) * ‖a‖ ^ (p - 2)) * ‖d‖ ^ (2 : ℕ) := h
      _ ≤ _ := by nlinarith
  · have h := bregman_upper_subquadratic_large hp hp₂ a d ha (le_of_not_ge hd)
    calc
      _ ≤ (((3 : ℝ) ^ p / p + (2 : ℝ) ^ (p - 1)) * (1 / 2 : ℝ) ^ (p - 2)) *
          ‖a‖ ^ (p - 2) * ‖d‖ ^ (2 : ℕ) := h
      _ ≤ _ := by nlinarith

/-- Both constants are strictly positive throughout their respective ranges. -/
theorem bregman_upper_constants_pos {p : ℝ} (hp : 1 < p) :
    0 < (p - 1) * (2 : ℝ) ^ (p - 2) ∧
    0 < (1 + (3 : ℝ) ^ p / p + (2 : ℝ) ^ (p - 1)) * (1 / 2 : ℝ) ^ (p - 2) := by
  have hp0 : 0 < p := by linarith
  constructor <;> positivity

#print axioms conductivity_upper
#print axioms bregman_upper_sum
#print axioms bregman_upper_superquadratic
#print axioms bregman_upper_subquadratic_small
#print axioms bregman_upper_subquadratic_large
#print axioms bregman_upper_subquadratic
#print axioms bregman_upper_constants_pos
end PLaplaceGenus
