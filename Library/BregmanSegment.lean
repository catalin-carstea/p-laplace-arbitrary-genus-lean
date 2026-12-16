import MetricSupport.EnergyVariation
import ConductivityContinuity
import ConductivityEllipticity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set
open scoped Interval

namespace PLaplaceGenus

/-- A second-order integral identity under explicit one-dimensional regularity. -/
private theorem bregman_integral_of_derivatives (f g q : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (q t) t)
    (hgint : IntervalIntegrable g volume 0 1)
    (hqint : IntervalIntegrable q volume 0 1) :
    f 1 - f 0 - g 0 = ∫ t in (0 : ℝ)..1, (1 - t) * q t := by
  have hfc : ContinuousOn f [[(0 : ℝ), 1]] := by
    simp only [uIcc_of_le zero_le_one]
    exact fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g [[(0 : ℝ), 1]] := by
    simp only [uIcc_of_le zero_le_one]
    exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => 1 - t) (u' := fun _ => -1) (v := g) (v' := q)
    (by fun_prop) hgc
    (by intro x hx; have h : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
        simpa using h.const_sub 1)
    (by intro x hx; apply hg x; simpa using Ioo_subset_Icc_self hx)
    (intervalIntegrable_const) hqint
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1)
    (by intro x hx; apply hf x; simpa using hx) hgint
  simp only [sub_self, zero_mul, sub_zero, one_mul] at hparts
  simp only [neg_one_mul, intervalIntegral.integral_neg] at hparts
  linarith

open Matrix

private theorem hasDerivAt_shift_of_zero (F : Covector → ℝ) (a d : Covector)
    (t z : ℝ) (h : HasDerivAt (fun s : ℝ => F ((a + t • d) + s • d)) z 0) :
    HasDerivAt (fun s : ℝ => F (a + s • d)) z t := by
  have ht : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have h' : HasDerivAt (fun s : ℝ => F ((a + t • d) + s • d)) z (t-t) := by
    simpa only [sub_self] using h
  have hh := h'.comp t (h := fun s : ℝ => s - t) ht
  have hshift (s : ℝ) : (a + t • d) + (s - t) • d = a + s • d := by
    rw [add_assoc, ← add_smul, add_sub_cancel]
  simpa only [Function.comp_def, hshift, mul_one] using hh

/-- The normalized Bregman remainder equals the weighted conductivity integral
when the metric is positive definite and the segment avoids zero. -/
private theorem bregman_integral_of_segment_ne_zero {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) (a b : Covector)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ≠ 0) :
    energyDensity p G b / p - energyDensity p G a / p - fluxPair p G a (b - a) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ((b - a) ⬝ᵥ conductivity p G (a + t • (b - a)) *ᵥ (b - a)) := by
  let d := b - a
  let f := fun t : ℝ => energyDensity p G (a + t • d) / p
  let g := fun t : ℝ => fluxPair p G (a + t • d) d
  let q := fun t : ℝ => d ⬝ᵥ conductivity p G (a + t • d) *ᵥ d
  have hf (t : ℝ) : HasDerivAt f (g t) t :=
    hasDerivAt_shift_of_zero (fun v => energyDensity p G v / p) a d t _ (hasDerivAt_normalizedEnergyDensity hp hG _ d)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (q t) t :=
    hasDerivAt_shift_of_zero (fun v => fluxPair p G v d) a d t _ (hasDerivAt_fluxPair p hG (hne t ht) d d)
  have hqc : ContinuousOn q (Icc (0 : ℝ) 1) := by
    have hc := continuousOn_conductivity_comp p (G := fun _ : ℝ => G)
      (v := fun t : ℝ => a + t • d) continuousOn_const
      (show ContinuousOn (fun t : ℝ => a + t • d) _ from by fun_prop)
      (fun _ _ => hG) hne
    exact (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn hc
  have hqi : IntervalIntegrable q volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  have hgi : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have h := bregman_integral_of_derivatives f g q (fun t _ => hf t) hg hgi hqi
  simpa [f, g, q, d] using h


private theorem abs_fluxPair_smul_self {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) (d : Covector) (s : ℝ) :
    |fluxPair p G (s • d) d| =
      (Real.sqrt G.det * lengthSq G d ^ (p / 2)) * |s| ^ (p - 1) := by
  by_cases hs : s = 0
  · simp [hs, fluxPair, Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
  by_cases hd : d = 0
  · simp [hd, fluxPair, lengthSq, Real.zero_rpow (show p / 2 ≠ 0 by linarith)]
  have hq : 0 < lengthSq G d := by simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hd
  have hscale : lengthSq G (s • d) = |s| ^ (2 : ℕ) * lengthSq G d := by
    rw [lengthSq, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, sq_abs]
    unfold lengthSq
    ring
  rw [fluxPair, hscale, Real.mul_rpow (sq_nonneg _) hq.le,
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg s), mulVec_smul,
    dotProduct_smul, smul_eq_mul, ← lengthSq]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg
    (Real.rpow_nonneg (abs_nonneg _) _), abs_of_nonneg (Real.rpow_nonneg hq.le _),
    abs_of_nonneg hq.le, Nat.cast_ofNat]
  rw [show (2 : ℝ) * ((p - 2) / 2) = p - 2 by ring]
  rw [show p - 1 = (p - 2) + 1 by ring, show p / 2 = (p - 2) / 2 + 1 by ring,
    Real.rpow_add_one (abs_ne_zero.mpr hs), Real.rpow_add_one hq.ne']
  ring

private theorem continuousAt_fluxPair_smul_self_zero {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) (d : Covector) :
    ContinuousAt (fun s : ℝ => fluxPair p G (s • d) d) 0 := by
  have habs : ContinuousAt (fun s : ℝ => |fluxPair p G (s • d) d|) 0 := by
    simp_rw [abs_fluxPair_smul_self hp hG]
    exact continuousAt_const.mul (continuous_abs.continuousAt.rpow_const (Or.inr (by linarith)))
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have h0 : fluxPair p G ((0 : ℝ) • d) d = 0 := by simp [fluxPair]
  have hn := (Metric.continuousAt_iff'.mp habs) ε hε
  filter_upwards [hn] with x hx
  simpa only [Real.dist_eq, h0, abs_zero, sub_zero, abs_abs] using hx


private theorem bregman_integral_and_integrability {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) (a b : Covector) :
    (energyDensity p G b / p - energyDensity p G a / p - fluxPair p G a (b - a) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ((b - a) ⬝ᵥ conductivity p G (a + t • (b - a)) *ᵥ (b - a))) ∧
    IntervalIntegrable (fun t : ℝ =>
      (b - a) ⬝ᵥ conductivity p G (a + t • (b - a)) *ᵥ (b - a)) volume 0 1 := by
  by_cases hab : b = a
  · simp [hab, fluxPair, intervalIntegrable_const]
  let d := b - a
  let f := fun t : ℝ => energyDensity p G (a + t • d) / p
  let g := fun t : ℝ => fluxPair p G (a + t • d) d
  let q := fun t : ℝ => d ⬝ᵥ conductivity p G (a + t • d) *ᵥ d
  by_cases hne : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ≠ 0
  · refine ⟨bregman_integral_of_segment_ne_zero hp hG a b hne, ?_⟩
    have hc := continuousOn_conductivity_comp p (G := fun _ : ℝ => G)
      (v := fun t : ℝ => a + t • d) continuousOn_const
      (show ContinuousOn (fun t : ℝ => a + t • d) _ from by fun_prop)
      (fun _ _ => hG) hne
    exact ((continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn hc).intervalIntegrable_of_Icc zero_le_one
  push Not at hne
  obtain ⟨c, hc, hc0⟩ := hne
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  have hline (t : ℝ) : a + t • d = (t - c) • d := by
    rw [sub_smul]
    change a + c • d = 0 at hc0
    rw [eq_neg_of_add_eq_zero_left hc0]
    abel
  have hn (t : ℝ) (ht : t ≠ c) : a + t • d ≠ 0 := by
    rw [hline]
    exact smul_ne_zero (sub_ne_zero.mpr ht) hd
  have hf (t : ℝ) : HasDerivAt f (g t) t :=
    hasDerivAt_shift_of_zero (fun v => energyDensity p G v / p) a d t _
      (hasDerivAt_normalizedEnergyDensity hp hG _ d)
  have hg (t : ℝ) (ht : t ≠ c) : HasDerivAt g (q t) t :=
    hasDerivAt_shift_of_zero (fun v => fluxPair p G v d) a d t _
      (hasDerivAt_fluxPair p hG (hn t ht) d d)
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = c
    · subst t
      dsimp only [g]
      simp_rw [hline]
      have hh : ContinuousAt (fun s : ℝ => fluxPair p G (s • d) d) (c - c) := by
        simpa only [sub_self] using continuousAt_fluxPair_smul_self_zero hp hG d
      exact hh.comp (f := fun t : ℝ => t - c) (by fun_prop)
    · exact (hg t ht).continuousAt
  have hq (t : ℝ) (ht : t ≠ c) : 0 ≤ q t :=
    ((conductivity_posDef hp hG (hn t ht)).dotProduct_mulVec_pos hd).le
  have qintegrable (x y : ℝ) (hxy : x ≤ y)
      (hseg : ∀ t ∈ Ioo x y, t ≠ c) : IntervalIntegrable q volume x y := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hgc.continuousOn
    · simpa only [min_eq_left hxy, max_eq_right hxy] using fun t ht => hg t (hseg t ht)
    · simpa only [min_eq_left hxy, max_eq_right hxy] using fun t ht => hq t (hseg t ht)
  have integrate (x y : ℝ) (hxy : x ≤ y)
      (hseg : ∀ t ∈ Ioo x y, t ≠ c) :
      (∫ t in x..y, (1 - t) * q t) =
        (1 - y) * g y - (1 - x) * g x + ∫ t in x..y, g t := by
    have hint := qintegrable x y hxy hseg
    have hr := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t : ℝ => 1 - t) (u' := fun _ => -1) (v := g) (v' := q)
      (by fun_prop) hgc.continuousOn
      (by intro t _
          have hs : HasDerivAt (fun t : ℝ => t) 1 t := hasDerivAt_id t
          simpa using hs.const_sub 1)
      (by simpa only [min_eq_left hxy, max_eq_right hxy] using fun t ht => hg t (hseg t ht))
      intervalIntegrable_const hint
    simpa only [neg_one_mul, intervalIntegral.integral_neg, sub_neg_eq_add] using hr
  have hl : ∀ t ∈ Ioo (0 : ℝ) c, t ≠ c := fun _ ht => ht.2.ne
  have hr : ∀ t ∈ Ioo c (1 : ℝ), t ≠ c := fun _ ht => ht.1.ne'
  have hlint := (qintegrable 0 c hc.1 hl).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => 1 - t) _ by fun_prop)
  have hrint := (qintegrable c 1 hc.2 hr).continuousOn_mul
    (show ContinuousOn (fun t : ℝ => 1 - t) _ by fun_prop)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hlint hrint
  rw [integrate 0 c hc.1 hl, integrate c 1 hc.2 hr] at hadj
  have hgadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hgc.intervalIntegrable 0 c) (hgc.intervalIntegrable c 1)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ => hf t) (hgc.intervalIntegrable 0 1)
  simp only [sub_self, one_mul, sub_zero, zero_mul] at hadj
  have hfinal : f 1 - f 0 - g 0 = ∫ t in (0 : ℝ)..1, (1 - t) * q t := by
    linarith
  refine ⟨?_, (qintegrable 0 c hc.1 hl).trans (qintegrable c 1 hc.2 hr)⟩
  simpa [f, g, q, d] using hfinal

/-- The normalized Bregman remainder is the weighted conductivity integral,
including when the affine segment crosses zero. -/
theorem bregman_integral_of_segment {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) (a b : Covector) :
    energyDensity p G b / p - energyDensity p G a / p - fluxPair p G a (b - a) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ((b - a) ⬝ᵥ conductivity p G (a + t • (b - a)) *ᵥ (b - a)) :=
  (bregman_integral_and_integrability hp hG a b).1

/-- The conductivity quadratic form is integrable along every segment,
including when its starting covector and endpoint are collinear. -/
theorem intervalIntegrable_conductivity_along_segment {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) (a b : Covector) :
    IntervalIntegrable (fun t : ℝ =>
      (b - a) ⬝ᵥ conductivity p G (a + t • (b - a)) *ᵥ (b - a)) volume 0 1 :=
  (bregman_integral_and_integrability hp hG a b).2

#print axioms bregman_integral_of_segment
#print axioms intervalIntegrable_conductivity_along_segment

end PLaplaceGenus
