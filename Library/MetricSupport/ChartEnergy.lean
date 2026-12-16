import MetricSupport.FluxBound
import MetricSupport.EnergyVariation
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

open MeasureTheory Filter
open scoped MeasureTheory

namespace PLaplaceGenus

open Matrix

private theorem sqrt_lengthSq_line_le {G : Mat₂} (hG : G.PosDef)
    (v h : Covector) {t : ℝ} (ht : |t| ≤ 1) :
    Real.sqrt (lengthSq G (v + t • h)) ≤
      Real.sqrt (lengthSq G v) + Real.sqrt (lengthSq G h) := by
  let metricNorm := G⁻¹.toSeminormedAddCommGroup hG.inv.posSemidef
  let metricInner := G⁻¹.toInnerProductSpace hG.inv.posSemidef
  have hn (w : Covector) :
      @norm Covector metricNorm.toNorm w = Real.sqrt (lengthSq G w) := by
    rw [@norm_eq_sqrt_real_inner Covector metricNorm metricInner]
    change Real.sqrt ((G⁻¹ *ᵥ w) ⬝ᵥ star w) = _
    rw [dotProduct_comm]
    simp [lengthSq]
  have hscale : lengthSq G (t • h) = t ^ (2 : ℕ) * lengthSq G h := by
    rw [lengthSq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    unfold lengthSq
    ring
  have hm : Real.sqrt (lengthSq G (t • h)) ≤ Real.sqrt (lengthSq G h) := by
    rw [hscale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    simpa using mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (lengthSq G h))
  have htri := @norm_add_le Covector metricNorm.toSeminormedAddGroup v (t • h)
  rw [hn, hn, hn] at htri
  exact htri.trans (add_le_add_right hm _)

/-- A uniform derivative bound on the unit interval used for differentiating
the energy integral. The sum of metric lengths has an integrable p-th power
when both differentials have finite p-energy. -/
theorem abs_weighted_fluxPair_line_le {p σ : ℝ} (hp : 1 < p) {G : Mat₂}
    (hG : G.PosDef) (v h : Covector) {t : ℝ} (ht : |t| ≤ 1) :
    |σ * fluxPair p G (v + t • h) h| ≤
      (|σ| * Real.sqrt G.det) *
        (Real.sqrt (lengthSq G v) + Real.sqrt (lengthSq G h)) ^ p := by
  let a := Real.sqrt (lengthSq G v) + Real.sqrt (lengthSq G h)
  let b := Real.sqrt (lengthSq G h)
  have hb : b ≤ a := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have ha : 0 ≤ a := (Real.sqrt_nonneg (lengthSq G h)).trans hb
  have hr₁ : Real.sqrt (lengthSq G (v + t • h)) ^ (p - 1) ≤ a ^ (p - 1) :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) (sqrt_lengthSq_line_le hG v h ht) (by linarith)
  rw [abs_mul]
  calc
    _ ≤ |σ| * (Real.sqrt G.det *
        Real.sqrt (lengthSq G (v + t • h)) ^ (p - 1) * b) :=
      mul_le_mul_of_nonneg_left (abs_fluxPair_le hp hG _ h) (abs_nonneg σ)
    _ = (|σ| * Real.sqrt G.det) * (Real.sqrt (lengthSq G (v + t • h)) ^ (p - 1) * b) := by ring
    _ ≤ (|σ| * Real.sqrt G.det) * (a ^ (p - 1) * a) := by
      gcongr
    _ = _ := by
      rw [← Real.rpow_add_one' ha (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]

/-- First variation in a chart for two differentials of finite metric
p-energy. The chart coefficient combines the weight and the area density. -/
theorem hasDerivAt_weightedEnergyIntegral_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℝ} (hp : 1 < p)
    (G : Ω → Mat₂) (σ : Ω → ℝ) (v h : Ω → Covector)
    (hG : ∀ᵐ x ∂μ, (G x).PosDef)
    {bound : ℝ} (hweight : ∀ᵐ x ∂μ, |σ x| * Real.sqrt (G x).det ≤ bound)
    (hv : MemLp (fun x => Real.sqrt (lengthSq (G x) (v x))) (ENNReal.ofReal p) μ)
    (hh : MemLp (fun x => Real.sqrt (lengthSq (G x) (h x))) (ENNReal.ofReal p) μ)
    (hmeas : ∀ᶠ t in nhds (0 : ℝ), AEStronglyMeasurable
      (fun x => σ x * (energyDensity p (G x) (v x + t • h x) / p)) μ)
    (hflux : AEStronglyMeasurable (fun x => σ x * fluxPair p (G x) (v x) (h x)) μ) :
    HasDerivAt
      (fun t : ℝ => ∫ x, σ x * (energyDensity p (G x) (v x + t • h x) / p) ∂μ)
      (∫ x, σ x * fluxPair p (G x) (v x) (h x) ∂μ) 0 := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let lv x := Real.sqrt (lengthSq (G x) (v x))
  let lh x := Real.sqrt (lengthSq (G x) (h x))
  have hpow (f : Ω → ℝ) (hf : MemLp f (ENNReal.ofReal p) μ) (hf₀ : ∀ x, 0 ≤ f x) :
      Integrable (fun x => f x ^ p) μ := by
    have key := hf.integrable_norm_rpow (by simp [hp₀]) (by simp)
    rw [ENNReal.toReal_ofReal hp₀.le] at key
    convert key using 1
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₀ x)]
  have hvpow := hpow lv hv (fun _ => Real.sqrt_nonneg _)
  have hsumpow := hpow (lv + lh) (hv.add hh) (fun _ =>
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have henergy : Integrable (fun x => σ x * (energyDensity p (G x) (v x) / p)) μ := by
    apply (hvpow.const_mul (bound / p)).mono'
    · have h₀ : AEStronglyMeasurable
          (fun x => σ x * (energyDensity p (G x) (v x + (0 : ℝ) • h x) / p)) μ :=
        hmeas.self_of_nhds
      simpa only [zero_smul, add_zero] using h₀
    filter_upwards [hG, hweight] with x hx hbx
    have hq : 0 ≤ lengthSq (G x) (v x) := by
      by_cases hz : v x = 0
      · simp [lengthSq, hz]
      · exact (by simpa [lengthSq] using hx.inv.dotProduct_mulVec_pos hz :
          0 < lengthSq (G x) (v x)).le
    have hpow_eq : lv x ^ p = lengthSq (G x) (v x) ^ (p / 2) := by
      dsimp only [lv]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq]
      congr 1
      ring
    rw [Real.norm_eq_abs, energyDensity, abs_mul, abs_div, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.rpow_nonneg hq _),
      abs_of_pos hp₀, hpow_eq]
    calc
      _ = (|σ x| * Real.sqrt (G x).det) / p * lengthSq (G x) (v x) ^ (p / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbx hp₀.le)
        (Real.rpow_nonneg hq _)
  refine hasDerivAt_weightedEnergyIntegral μ hp G σ v h hG hmeas henergy hflux
    (hsumpow.const_mul bound) ?_
  filter_upwards [hG, hweight] with x hx hbx
  intro t ht
  have ht' : |t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  rw [Real.norm_eq_abs]
  exact (abs_weighted_fluxPair_line_le hp hx (v x) (h x) ht'.le).trans
    (mul_le_mul_of_nonneg_right hbx
      (Real.rpow_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _))

end PLaplaceGenus
