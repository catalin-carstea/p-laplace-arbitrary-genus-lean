import MetricSupport.ConformalEnergy
import MetricSupport.Flux
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Filter
open scoped MeasureTheory

namespace PLaplaceGenus

/-- The metric flux paired with its own covector is the unnormalized
energy density. -/
theorem fluxPair_self_eq_energyDensity {p : ℝ} (hp : 0 < p)
    {G : Mat₂} (hG : G.PosDef) (v : Covector) :
    fluxPair p G v v = energyDensity p G v := by
  by_cases hv : v = 0
  · subst v
    simp [fluxPair, energyDensity, lengthSq, Real.zero_rpow (by positivity : p / 2 ≠ 0)]
  · have hq : 0 < lengthSq G v := hG.inv.dotProduct_mulVec_pos hv
    change Real.sqrt G.det * lengthSq G v ^ ((p - 2) / 2) * lengthSq G v =
      Real.sqrt G.det * lengthSq G v ^ (p / 2)
    rw [mul_assoc, ← Real.rpow_add_one hq.ne', show (p - 2) / 2 + 1 = p / 2 by ring]


open Matrix

private theorem lengthSq_nonneg {G : Mat₂} (hG : G.PosDef) (w : Covector) :
    0 ≤ lengthSq G w := by
  by_cases hw : w = 0
  · simp [lengthSq, hw]
  · exact (by simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hw :
      0 < lengthSq G w).le

/-- The first variation of the normalized energy density is the weak flux
pairing. At a zero covector it is zero for every direction when `1 < p`. -/
theorem hasDerivAt_normalizedEnergyDensity {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) (v h : Covector) :
    HasDerivAt (fun t : ℝ => energyDensity p G (v + t • h) / p)
      (fluxPair p G v h) 0 := by
  by_cases hv : v = 0
  · subst v
    have hscale (t : ℝ) : lengthSq G (t • h) = |t| ^ (2 : ℕ) * lengthSq G h := by
      rw [lengthSq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, sq_abs]
      unfold lengthSq
      ring
    have hline (t : ℝ) : energyDensity p G (0 + t • h) / p =
        (Real.sqrt G.det * lengthSq G h ^ (p / 2) / p) * |t| ^ p := by
      rw [zero_add, energyDensity, hscale, Real.mul_rpow (sq_nonneg _) (lengthSq_nonneg hG h),
        ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
      norm_num
      ring_nf
    simp_rw [hline]
    simpa [fluxPair] using
      (hasDerivAt_abs_rpow 0 hp).const_mul (Real.sqrt G.det * lengthSq G h ^ (p / 2) / p)
  · have hq : 0 < lengthSq G v := by
      simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv
    have hd := (hasDerivAt_lengthSq hG v h).rpow_const (p := p / 2)
      (Or.inl (by simpa using hq.ne'))
    have he := (hd.const_mul (Real.sqrt G.det)).div_const p
    convert! he using 1
    simp only [fluxPair, zero_smul, add_zero]
    rw [show p / 2 - 1 = (p - 2) / 2 by ring]
    field_simp [show p ≠ 0 by linarith]

/-- Differentiation of the weighted energy in one chart. The domination
hypothesis is the analytic estimate to verify for Sobolev sections. -/
theorem hasDerivAt_weightedEnergyIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {p : ℝ} (hp : 1 < p)
    (G : Ω → Mat₂) (σ : Ω → ℝ) (v h : Ω → Covector)
    (hG : ∀ᵐ x ∂μ, (G x).PosDef)
    (hmeas : ∀ᶠ t in nhds (0 : ℝ), MeasureTheory.AEStronglyMeasurable
      (fun x => σ x * (energyDensity p (G x) (v x + t • h x) / p)) μ)
    (henergy : MeasureTheory.Integrable (fun x => σ x * (energyDensity p (G x) (v x) / p)) μ)
    (hflux : MeasureTheory.AEStronglyMeasurable (fun x => σ x * fluxPair p (G x) (v x) (h x)) μ)
    {majorant : Ω → ℝ} (hint : MeasureTheory.Integrable majorant μ)
    (hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1,
      ‖σ x * fluxPair p (G x) (v x + t • h x) (h x)‖ ≤ majorant x) :
    HasDerivAt
      (fun t : ℝ => ∫ x, σ x * (energyDensity p (G x) (v x + t • h x) / p) ∂μ)
      (∫ x, σ x * fluxPair p (G x) (v x) (h x) ∂μ) 0 := by
  let F (t : ℝ) (x : Ω) := σ x * (energyDensity p (G x) (v x + t • h x) / p)
  let D (t : ℝ) (x : Ω) := σ x * fluxPair p (G x) (v x + t • h x) (h x)
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · x) (D t x) t := by
    filter_upwards [hG] with x hx
    intro t _
    have hshift (s : ℝ) : v x + s • h x = (v x + t • h x) + (s - t) • h x := by
      rw [add_assoc, ← add_smul, show t + (s - t) = s by ring]
    have hbase := (hasDerivAt_normalizedEnergyDensity hp hx (v x + t • h x) (h x)).const_mul (σ x)
    have hparam : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hbaseAt : HasDerivAt
        (fun s : ℝ => σ x * (energyDensity p (G x) ((v x + t • h x) + s • h x) / p))
        (σ x * fluxPair p (G x) (v x + t • h x) (h x)) (t - t) := by
      simpa only [sub_self] using hbase
    have hcomp := hbaseAt.comp t (h := fun s : ℝ => s - t) hparam
    simp only [mul_one] at hcomp
    have hfun : (F · x) =
        (fun s : ℝ => σ x * (energyDensity p (G x) ((v x + t • h x) + s • h x) / p)) ∘
          (fun s : ℝ => s - t) := by
      funext s
      exact congrArg (fun w => σ x * (energyDensity p (G x) w / p)) (hshift s)
    rw [hfun]
    exact hcomp
  have hF₀ : MeasureTheory.Integrable (F 0) μ := by simpa [F] using henergy
  have hD₀ : MeasureTheory.AEStronglyMeasurable (D 0) μ := by simpa [D] using hflux
  have result := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) hmeas hF₀ hD₀ hbound hint hdiff).2
  simpa [F, D] using result

end PLaplaceGenus
