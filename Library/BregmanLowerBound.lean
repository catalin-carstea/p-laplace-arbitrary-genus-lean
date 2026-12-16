import Mathlib.Algebra.Order.Star.Real
import BregmanSegment

open Matrix MeasureTheory Set
open scoped Interval

namespace PLaplaceGenus

/-- Every point of a segment is bounded by the sum of the endpoint norms. -/
private theorem segment_norm_le_endpoints {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖a + t • (b - a)‖ ≤ ‖a‖ + ‖b‖ := by
  have heq : a + t • (b-a) = (1-t) • a + t • b := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  calc
    ‖(1-t) • a + t • b‖ ≤ ‖(1-t) • a‖ + ‖t • b‖ := norm_add_le _ _
    _ = (1-t) * ‖a‖ + t * ‖b‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg (show 0 ≤ 1-t by linarith)]
    _ ≤ ‖a‖ + ‖b‖ := by
      nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg ht (norm_nonneg a),
        mul_nonneg (show 0 ≤ 1-t by linarith) (norm_nonneg b)]

/-- A segment has a substantial near-end interval on which its norm is large
and the Bregman weight is bounded below. -/
private theorem segment_near_endpoint {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 8 →
      (‖a‖ + ‖b‖) / 4 ≤ ‖a + t • (b - a)‖ ∧ 1 / 8 ≤ 1 - t) ∨
    (∀ t : ℝ, 3 / 4 ≤ t → t ≤ 7 / 8 →
      (‖a‖ + ‖b‖) / 4 ≤ ‖a + t • (b - a)‖ ∧ 1 / 8 ≤ 1 - t) := by
  have hd : ‖b - a‖ ≤ ‖a‖ + ‖b‖ := by
    calc
      ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le _ _
      _ = ‖a‖ + ‖b‖ := add_comm _ _
  by_cases h : ‖b‖ ≤ ‖a‖
  · left
    intro t ht ht'
    have hn := norm_add_le (a + t • (b - a)) (-(t • (b - a)))
    have ha : ‖a‖ ≤ ‖a + t • (b - a)‖ + t * (‖a‖ + ‖b‖) := by
      have hmul := mul_le_mul_of_nonneg_left hd ht
      have hn' : ‖a‖ ≤ ‖a + t • (b - a)‖ + t * ‖b - a‖ := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] using hn
      exact le_trans hn' (by linarith)
    constructor <;> nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg (show 0 ≤ 1 / 8 - t by linarith) (show 0 ≤ ‖a‖ + ‖b‖ by positivity)]
  · right
    intro t ht ht'
    have hn := norm_add_le (a + t • (b - a)) ((1-t) • (b - a))
    have hb : ‖b‖ ≤ ‖a + t • (b - a)‖ + (1-t) * (‖a‖ + ‖b‖) := by
      have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 1-t by linarith)
      have heq : a + t • (b-a) + (1-t) • (b-a) = b := by
        rw [add_assoc, ← add_smul]; simp
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1-t by linarith)] at hn
      exact le_trans hn (by linarith)
    constructor <;> nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg (show 0 ≤ t - 3 / 4 by linarith) (show 0 ≤ ‖a‖ + ‖b‖ by positivity)]


/-- Length along a positive definite metric segment is bounded by endpoint lengths. -/
private theorem segment_length_le_endpoints {G : Mat₂} (hG : G.PosDef)
    (a b : Covector) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Real.sqrt (lengthSq G (a + t • (b-a))) ≤
      Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b) := by
  let normed := G⁻¹.toSeminormedAddCommGroup hG.inv.posSemidef
  let innerSpace := G⁻¹.toInnerProductSpace hG.inv.posSemidef
  have hn (w : Covector) : @norm Covector normed.toNorm w = Real.sqrt (lengthSq G w) := by
    rw [@norm_eq_sqrt_real_inner Covector normed innerSpace]
    change Real.sqrt ((G⁻¹ *ᵥ w) ⬝ᵥ star w) = _
    rw [dotProduct_comm]
    simp [lengthSq]
  simpa only [hn] using @segment_norm_le_endpoints Covector normed innerSpace.toNormedSpace a b t ht ht'

/-- Near one endpoint the metric length stays uniformly large. -/
private theorem segment_length_near_endpoint {G : Mat₂} (hG : G.PosDef) (a b : Covector) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 8 →
      (Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b)) / 4 ≤
        Real.sqrt (lengthSq G (a + t • (b-a))) ∧ 1 / 8 ≤ 1-t) ∨
    (∀ t : ℝ, 3 / 4 ≤ t → t ≤ 7 / 8 →
      (Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b)) / 4 ≤
        Real.sqrt (lengthSq G (a + t • (b-a))) ∧ 1 / 8 ≤ 1-t) := by
  let normed := G⁻¹.toSeminormedAddCommGroup hG.inv.posSemidef
  let innerSpace := G⁻¹.toInnerProductSpace hG.inv.posSemidef
  have hn (w : Covector) : @norm Covector normed.toNorm w = Real.sqrt (lengthSq G w) := by
    rw [@norm_eq_sqrt_real_inner Covector normed innerSpace]
    change Real.sqrt ((G⁻¹ *ᵥ w) ⬝ᵥ star w) = _
    rw [dotProduct_comm]
    simp [lengthSq]
  simpa only [hn] using @segment_near_endpoint Covector normed innerSpace.toNormedSpace a b

/-- A positive lower bound on any subinterval yields a lower bound on the
integral of a nonnegative function over the whole unit interval. -/
private theorem integral_lower_on_subinterval (f : ℝ → ℝ) (c l r : ℝ)
    (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hf : IntervalIntegrable f volume 0 1)
    (hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] f)
    (hc : (fun _ => c) ≤ᵐ[volume.restrict (Icc l r)] f) :
    (r-l) * c ≤ ∫ t in (0 : ℝ)..1, f t := by
  have hsmall : IntervalIntegrable f volume l r := hf.mono_set (by
    simp only [uIcc_of_le zero_le_one, uIcc_of_le hlr]
    exact Icc_subset_Icc hl hr)
  have hbound := intervalIntegral.integral_mono_ae_restrict hlr intervalIntegrable_const hsmall hc
  have hlarge := intervalIntegral.integral_mono_interval hl hlr hr hn hf
  simpa using le_trans hbound hlarge


/-- A nonconstant affine segment misses zero almost everywhere. -/
private theorem ae_segment_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b : E) (hab : b ≠ a) : ∀ᵐ t : ℝ ∂volume, a + t • (b-a) ≠ 0 := by
  by_cases h : ∃ t : ℝ, a + t • (b-a) = 0
  · obtain ⟨s, hs⟩ := h
    filter_upwards [Measure.ae_ne volume s] with t ht
    intro hz
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hab
    have hsmul : (t-s) • (b-a) = 0 := by
      rw [sub_smul]
      have : t • (b-a) = -(a) := eq_neg_of_add_eq_zero_right hz
      have : s • (b-a) = -(a) := eq_neg_of_add_eq_zero_right hs
      rw [‹t • (b-a) = -a›, ‹s • (b-a) = -a›, sub_self]
    exact ht (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hd))
  · exact Filter.Eventually.of_forall (by simpa using h)

/-- Coercivity with a lower bound on the metric length, for p at least 2. -/
private theorem conductivity_lower_of_length {p s : ℝ} (hp : 2 ≤ p) (hs : 0 ≤ s)
    {G : Mat₂} (hG : G.PosDef) {v : Covector} (hv : v ≠ 0) (d : Covector)
    (hsv : s ≤ Real.sqrt (lengthSq G v)) :
    (Real.sqrt G.det * s ^ (p-2)) * (min 1 (p-1) * lengthSq G d) ≤
      d ⬝ᵥ conductivity p G v *ᵥ d := by
  have hq : 0 ≤ lengthSq G d := by
    simpa [lengthSq] using hG.inv.posSemidef.dotProduct_mulVec_nonneg d
  have hm : 0 ≤ min 1 (p-1) := le_min (by norm_num) (by linarith)
  have hr : s ^ (p-2) ≤ Real.sqrt (lengthSq G v) ^ (p-2) :=
    Real.rpow_le_rpow hs hsv (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)) (mul_nonneg hm hq))
    (conductivity_coercive p hG hv d)
/-- Coercivity with an upper bound on the metric length, for p at most 2. -/
private theorem conductivity_lower_of_length_le {p s : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2)
    {G : Mat₂} (hG : G.PosDef) {v : Covector} (hv : v ≠ 0) (d : Covector)
    (hvs : Real.sqrt (lengthSq G v) ≤ s) :
    (Real.sqrt G.det * s ^ (p-2)) * (min 1 (p-1) * lengthSq G d) ≤
      d ⬝ᵥ conductivity p G v *ᵥ d := by
  have hvpos : 0 < Real.sqrt (lengthSq G v) := Real.sqrt_pos.mpr (by
    simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv)
  have hq : 0 ≤ lengthSq G d := by
    simpa [lengthSq] using hG.inv.posSemidef.dotProduct_mulVec_nonneg d
  have hm : 0 ≤ min 1 (p-1) := le_min (by norm_num) (by linarith)
  have hr : s ^ (p-2) ≤ Real.sqrt (lengthSq G v) ^ (p-2) :=
    Real.rpow_le_rpow_of_nonpos hvpos hvs (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)) (mul_nonneg hm hq))
    (conductivity_coercive p hG hv d)

private theorem bregman_lower_general {p : ℝ} (hp : 1 < p) {G : Mat₂} (hG : G.PosDef)
    (a b : Covector) (hab : b ≠ a) :
    let S := Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b)
    let s := if 2 ≤ p then S / 4 else S
    (Real.sqrt G.det * s ^ (p-2)) * (min 1 (p-1) * lengthSq G (b-a)) / 64 ≤
      energyDensity p G b / p - energyDensity p G a / p - fluxPair p G a (b-a) := by
  dsimp only
  let S := Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b)
  let s := if 2 ≤ p then S / 4 else S
  let C := (Real.sqrt G.det * s ^ (p-2)) * (min 1 (p-1) * lengthSq G (b-a))
  let q := fun t : ℝ => (b-a) ⬝ᵥ conductivity p G (a + t • (b-a)) *ᵥ (b-a)
  let f := fun t : ℝ => (1-t) * q t
  have hs : 0 ≤ s := by dsimp [s, S]; split <;> positivity
  have hd : 0 ≤ lengthSq G (b-a) := by
    simpa [lengthSq] using hG.inv.posSemidef.dotProduct_mulVec_nonneg (b-a)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hi : IntervalIntegrable f volume 0 1 := by
    apply (intervalIntegrable_conductivity_along_segment hp hG a b).continuousOn_mul
    fun_prop
  have hne : ∀ᵐ t : ℝ ∂volume, a + t • (b-a) ≠ 0 := ae_segment_ne_zero a b hab
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] f := by
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    apply mul_nonneg (by linarith [hmem.2])
    exact ((conductivity_posDef hp hG ht).dotProduct_mulVec_pos (sub_ne_zero.mpr hab)).le
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (htne : a + t • (b-a) ≠ 0)
      (hlow : S / 4 ≤ Real.sqrt (lengthSq G (a + t • (b-a)))) : C ≤ q t := by
    by_cases hp₂ : 2 ≤ p
    · apply conductivity_lower_of_length hp₂ hs hG htne (b-a)
      simpa [s, hp₂] using hlow
    · apply conductivity_lower_of_length_le hp (by linarith) hG htne (b-a)
      simpa [s, hp₂, S] using segment_length_le_endpoints hG a b t ht.1 ht.2
  have main (l r : ℝ) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
      (hlen : r-l = 1/8)
      (hgeo : ∀ t ∈ Icc l r, S / 4 ≤ Real.sqrt (lengthSq G (a + t • (b-a))) ∧ 1/8 ≤ 1-t) :
      C / 64 ≤ ∫ t in (0 : ℝ)..1, f t := by
    have hc : (fun _ : ℝ => C/8) ≤ᵐ[volume.restrict (Icc l r)] f := by
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t ht hmem
      have hg := hgeo t hmem
      have hq := hpoint t ⟨le_trans hl hmem.1, le_trans hmem.2 hr⟩ ht hg.1
      dsimp [f]
      nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith [hg.2]) (sub_nonneg.mpr hq),
        mul_nonneg (show 0 ≤ 1-t-1/8 by linarith [hg.2]) hC]
    have H := integral_lower_on_subinterval f (C/8) l r hl hlr hr hi hn hc
    rw [hlen] at H
    linarith
  rw [bregman_integral_of_segment hp hG]
  change C / 64 ≤ ∫ t in (0 : ℝ)..1, f t
  rcases segment_length_near_endpoint hG a b with h | h
  · apply main 0 (1/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro t ht; exact h t ht.1 ht.2
  · apply main (3/4) (7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    intro t ht; exact h t ht.1 ht.2
/-- A p-only coefficient multiplying the standard endpoint-length weight. -/
theorem bregman_lower_factored {p : ℝ} (hp : 1 < p) {G : Mat₂} (hG : G.PosDef)
    (a b : Covector) :
    let S := Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b)
    (Real.sqrt G.det * (if 2 ≤ p then (1/4 : ℝ) ^ (p-2) else 1) *
      min 1 (p-1) / 64) * S ^ (p-2) * lengthSq G (b-a) ≤
      energyDensity p G b / p - energyDensity p G a / p - fluxPair p G a (b-a) := by
  by_cases hab : b = a
  · subst b
    simp [lengthSq, fluxPair]
  · have H := bregman_lower_general hp hG a b hab
    dsimp only at H ⊢
    have hS : 0 ≤ Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b) := by positivity
    by_cases hp₂ : 2 ≤ p
    · simp only [ite_eq_left hp₂] at H ⊢
      rw [show (Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b)) / 4 =
        (Real.sqrt (lengthSq G a) + Real.sqrt (lengthSq G b)) * (1/4 : ℝ) by ring,
        Real.mul_rpow hS (by norm_num)] at H
      convert H using 1; ring
    · simp only [ite_eq_right hp₂, mul_one] at H ⊢
      convert H using 1; ring

/-- Euclidean form with an explicit strictly positive constant depending only on p. -/
theorem bregman_lower_euclidean {p : ℝ} (hp : 1 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : Covector,
    c * (Real.sqrt (lengthSq 1 a) + Real.sqrt (lengthSq 1 b)) ^ (p-2) *
      lengthSq 1 (b-a) ≤
      energyDensity p 1 b / p - energyDensity p 1 a / p - fluxPair p 1 a (b-a) := by
  let c : ℝ := (if 2 ≤ p then (1/4 : ℝ) ^ (p-2) else 1) * min 1 (p-1) / 64
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    have hm : 0 < min 1 (p-1) := lt_min (by norm_num) (by linarith)
    split <;> positivity
  · intro a b
    have H := bregman_lower_factored hp (G := (1 : Mat₂)) Matrix.PosDef.one a b
    simpa [c] using H

#print axioms bregman_lower_factored
#print axioms bregman_lower_euclidean

end PLaplaceGenus
