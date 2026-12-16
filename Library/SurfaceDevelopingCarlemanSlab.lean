import SurfaceDevelopingAffineMultiplier

noncomputable section

set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace PLaplaceGenus

/-- The two-sided coefficient bound for either drift sign on a slab. The
source condition is `h * L * T₀ ≤ p / 4`. -/
theorem affineCarlemanSlab (p h L T₀ ε x : ℝ)
    (hh : 0 < h) (hp : 0 ≤ p) (hL : 0 ≤ L) (hε : |ε| = 1)
    (hx : |x| ≤ T₀) (hsmall : h * L * T₀ ≤ p / 4) :
    p / 4 ≤ h * |ε * p / (2 * h) - L * x| ∧
      h * |ε * p / (2 * h) - L * x| ≤ 3 * p / 4 := by
  let b := ε * p / (2 * h)
  have h₂ : 0 < 2 * h := mul_pos (by norm_num) hh
  have hbase : h * |b| = p / 2 := by
    rw [show b = ε * p / (2 * h) from rfl, abs_div, abs_mul, hε, abs_of_nonneg hp,
      abs_of_pos h₂, one_mul]
    field_simp
  have herr : h * |L * x| ≤ p / 4 := by
    rw [abs_mul, abs_of_nonneg hL, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hx (mul_nonneg hh.le hL)).trans hsmall
  have hLower := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub b (L * x)) hh.le
  have hUpper := mul_le_mul_of_nonneg_left (abs_sub_le b 0 (L * x)) hh.le
  rw [sub_zero, zero_sub, abs_neg, mul_add, hbase] at hUpper
  rw [mul_sub, hbase] at hLower
  constructor
  · change _ ≤ h * |b - L * x|
    linarith
  · change h * |b - L * x| ≤ _
    linarith

theorem affineCarlemanSpectralScale (p h : ℝ) (hh : 0 < h) :
    h ^ 2 * |(p - 2) ^ 2 / (4 * h ^ 2)| = (p - 2) ^ 2 / 4 := by
  have hd : 0 < 4 * h ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hh)
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le)]
  field_simp

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] {O : Set M}

local notation "V" => (SurfaceCompactSmoothTests O)

/-- A pointwise lower bound on a smooth multiplier throughout the testing
region gives the corresponding lower bound in the induced L² norm. -/
theorem surfaceSmoothMultiplyTestEnd_norm_floor
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hInj : Injective (surfaceCompactSmoothTestsToLp (O := O) μ))
    (a : M → ℝ) (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a)
    (m : ℝ) (hm : 0 ≤ m) (hfloor : ∀ x ∈ O, m ≤ |a x|) (f : V) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    m * ‖f‖ ≤ ‖surfaceSmoothMultiplyTestEnd a ha f‖ := by
  let B := surfaceSmoothMultiplyTestEnd (O := O) a ha
  let J := surfaceCompactSmoothTestsToLp (O := O) μ
  change m * ‖J f‖ ≤ ‖J (B f)‖
  rw [← abs_of_nonneg hm, ← Real.norm_eq_abs, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [surfaceCompactSmoothTestsToLp_ae μ (B f),
    surfaceCompactSmoothTestsToLp_ae μ f, Lp.coeFn_smul m (J f)] with x hx hy hz
  rw [hx, hz]
  change ‖m • (J f : M → ℝ) x‖ ≤ ‖a x * f.val x‖
  rw [hy, norm_mul, norm_smul, Real.norm_eq_abs (a x), Real.norm_eq_abs m, abs_of_nonneg hm]
  by_cases hxO : x ∈ O
  · exact mul_le_mul_of_nonneg_right (hfloor x hxO) (norm_nonneg _)
  · have hxzero : f.val x = 0 := by
      by_contra hn
      exact hxO (f.property.2.2 (subset_tsupport _ hn))
    simp [hxzero]

end PLaplaceGenus

#print axioms PLaplaceGenus.affineCarlemanSlab
#print axioms PLaplaceGenus.affineCarlemanSpectralScale
#print axioms PLaplaceGenus.surfaceSmoothMultiplyTestEnd_norm_floor
