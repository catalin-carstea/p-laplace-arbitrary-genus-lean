import MetricSupport.EnergyVariation
import EnergyConvexity
import Mathlib.Analysis.Convex.Deriv

open Set MeasureTheory Filter
open scoped MeasureTheory
namespace PLaplaceGenus

/-- The tangent inequality of the normalized coordinate energy. -/
theorem fluxPair_le_energyDensity_sub {p : ℝ} (hp : 1 < p)
    {G : Mat₂} (hG : G.PosDef) (v w : Covector) :
    fluxPair p G v (w - v) ≤ energyDensity p G w / p - energyDensity p G v / p := by
  let f : ℝ → ℝ := fun t => energyDensity p G (v + t • (w - v)) / p
  have hp0 : 0 < p := by linarith
  have hc : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := (strictConvexOn_energyDensity hp hG).convexOn.2
      (Set.mem_univ (v + x • (w - v))) (Set.mem_univ (v + y • (w - v))) ha hb hab
    have heq : v + (a • x + b • y) • (w - v) =
        a • (v + x • (w - v)) + b • (v + y • (w - v)) := by
      simp only [smul_add, smul_smul, smul_eq_mul]
      rw [add_smul]
      have hv : a • v + b • v = v := by rw [← add_smul, hab, one_smul]
      calc
        v + ((a * x) • (w - v) + (b * y) • (w - v)) =
            (a • v + b • v) + ((a * x) • (w - v) + (b * y) • (w - v)) := by rw [hv]
        _ = _ := by abel
    simp only [f, smul_eq_mul] at ⊢
    simp only [smul_eq_mul] at heq
    rw [heq]
    simp only [smul_eq_mul] at h
    exact (div_le_div_of_nonneg_right h hp0.le).trans_eq (by ring)
  have hd := hasDerivAt_normalizedEnergyDensity hp hG v (w - v)
  have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_lt_one hd
  simpa [f, slope, sub_add_cancel] using hs
/-- The tangent inequality after integrating in one chart. -/
theorem integral_fluxPair_le_energy_sub {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℝ} (hp : 1 < p) (G : Ω → Mat₂) (σ : Ω → ℝ)
    (v w : Ω → Covector) (hG : ∀ᵐ x ∂μ, (G x).PosDef)
    (hσ : ∀ᵐ x ∂μ, 0 ≤ σ x)
    (hv : Integrable (fun x => σ x * (energyDensity p (G x) (v x) / p)) μ)
    (hw : Integrable (fun x => σ x * (energyDensity p (G x) (w x) / p)) μ)
    (hflux : Integrable (fun x => σ x * fluxPair p (G x) (v x) (w x - v x)) μ) :
    (∫ x, σ x * fluxPair p (G x) (v x) (w x - v x) ∂μ) ≤
      (∫ x, σ x * (energyDensity p (G x) (w x) / p) ∂μ) -
        (∫ x, σ x * (energyDensity p (G x) (v x) / p) ∂μ) := by
  rw [← integral_sub hw hv]
  refine integral_mono_ae hflux (hw.sub hv) ?_
  filter_upwards [hG, hσ] with x hx hσx
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (fluxPair_le_energyDensity_sub hp hx (v x) (w x)) hσx

/-- Equality in the integrated midpoint inequality forces equality of the
two differential fields almost everywhere in the chart. -/
theorem ae_eq_of_weightedEnergyIntegral_midpoint_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℝ} (hp : 1 < p) (G : Ω → Mat₂) (σ : Ω → ℝ)
    (v w : Ω → Covector) (hG : ∀ᵐ x ∂μ, (G x).PosDef)
    (hσ : ∀ᵐ x ∂μ, 0 < σ x) :
    let E (z : Ω → Covector) (x : Ω) := σ x * (energyDensity p (G x) (z x) / p)
    let m (x : Ω) := (1 / 2 : ℝ) • v x + (1 / 2 : ℝ) • w x
    Integrable (E v) μ → Integrable (E w) μ → Integrable (E m) μ →
    (∫ x, E m x ∂μ) = (1 / 2 : ℝ) * (∫ x, E v x ∂μ) +
      (1 / 2 : ℝ) * (∫ x, E w x ∂μ) → v =ᵐ[μ] w := by
  intro E m hv hw hm heq
  let avg (x : Ω) := (1 / 2 : ℝ) * E v x + (1 / 2 : ℝ) * E w x
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hone : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hstrict {x : Ω} (hx : (G x).PosDef) (hs : 0 < σ x) (hne : v x ≠ w x) :
      E m x < avg x := by
    have h := (strictConvexOn_energyDensity hp hx).2
      (mem_univ (v x)) (mem_univ (w x)) hne hhalf hhalf hone
    have hp₀ : 0 < p := by linarith
    have hscaled := mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right h hp₀) hs
    change σ x * (energyDensity p (G x) (m x) / p) <
      (1 / 2) * (σ x * (energyDensity p (G x) (v x) / p)) +
        (1 / 2) * (σ x * (energyDensity p (G x) (w x) / p))
    calc
      _ < σ x * (((1 / 2 : ℝ) • energyDensity p (G x) (v x) +
          (1 / 2 : ℝ) • energyDensity p (G x) (w x)) / p) := hscaled
      _ = _ := by simp only [smul_eq_mul]; ring
  have hle : E m ≤ᵐ[μ] avg := by
    filter_upwards [hG, hσ] with x hx hs
    by_cases h : v x = w x
    · have hmx : m x = w x := by
        change (1 / 2 : ℝ) • v x + (1 / 2 : ℝ) • w x = w x
        rw [h, ← add_smul, hone, one_smul]
      change σ x * (energyDensity p (G x) (m x) / p) ≤
        (1 / 2) * (σ x * (energyDensity p (G x) (v x) / p)) +
          (1 / 2) * (σ x * (energyDensity p (G x) (w x) / p))
      rw [hmx, h]
      linarith
    · exact (hstrict hx hs h).le
  have havg : Integrable avg μ := (hv.const_mul (1 / 2)).add (hw.const_mul (1 / 2))
  have havg_eq : (∫ x, E m x ∂μ) = ∫ x, avg x ∂μ := by
    rw [heq]
    unfold avg
    rw [integral_add (hv.const_mul _) (hw.const_mul _), integral_const_mul, integral_const_mul]
  have haeeq := (integral_eq_iff_of_ae_le hm havg hle).1 havg_eq
  filter_upwards [hG, hσ, haeeq] with x hx hs he
  exact by_contra fun h => (ne_of_lt (hstrict hx hs h)) he

end PLaplaceGenus
