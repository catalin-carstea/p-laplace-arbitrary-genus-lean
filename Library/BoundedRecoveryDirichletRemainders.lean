import PlanarDirichletL2Control
import DirichletLowerExponentExtension

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

set_option maxHeartbeats 3400000 in
/-- The recovery correction and the smooth approximating trace remainder
are supported in a common bounded patch. Their lower-exponent control
gives a uniform ambient L² value bound, even when their smooth trace
lifts have unbounded H² norms. -/
theorem exists_uniform_recovery_residual_L2_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 2) {D V H : Opens E}
    [IsFiniteMeasure (μ.restrict (D : Set E))] [IsFiniteMeasure (μ.restrict (V : Set E))]
    (hDV : D ≤ V) (hVH : V ≤ H) (hV : Bornology.IsBounded (V : Set E))
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (hpq : ENNReal.ofReal p ≤ 2)
    (φ : ℕ → W1p0 μ V 2) (z : ℕ → W1p0 μ D 2)
    (φ₀ : W1p μ V (ENNReal.ofReal p))
    (hPhi : Tendsto (fun n => W1p.ofExponentLEL hpq (φ n : W1p μ V 2)) atTop (𝓝 φ₀))
    (hZ : Tendsto (fun n => W1p.ofExponentLEL hpq (z n : W1p μ D 2)) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n,
      ‖W1p.value (W1p0.extendByZeroL hVH (φ n + W1p0.extendByZeroL hDV (z n)) : W1p μ H 2)‖ ≤ M := by
  let P := ENNReal.ofReal p
  let E₀ := W1p0.extendByZeroL (mu := μ) (p := P) hDV
  let z₀ (n : ℕ) : W1p0 μ D P :=
    ⟨W1p.ofExponentLEL hpq (z n : W1p μ D 2), W1p.ofExponentLEL_mem_w1p0Submodule hpq (z n).property⟩
  have hZ₀ : Tendsto z₀ atTop (𝓝 0) := by
    apply tendsto_subtype_rng.2
    exact hZ
  let F := W1p.ofExponentLEL (mu := μ) (Omega := V) hpq
  let t n := φ n + W1p0.extendByZeroL hDV (z n)
  have ht (n : ℕ) : F (t n : W1p μ V 2) = F (φ n : W1p μ V 2) + (E₀ (z₀ n) : W1p μ V P) := by
    change F ((φ n : W1p μ V 2) + (W1p0.extendByZeroL hDV (z n) : W1p μ V 2)) = _
    rw [map_add, W1p.ofExponentLEL_extendByZeroL]
  have hExt : Tendsto (fun n => (E₀ (z₀ n) : W1p μ V P)) atTop (𝓝 0) := by
    have he := E₀.continuous.continuousAt.tendsto.comp hZ₀
    have h := continuous_subtype_val.continuousAt.tendsto.comp he
    simpa only [Function.comp_def, map_zero, Submodule.coe_zero] using h
  change Tendsto (fun n => F (φ n : W1p μ V 2)) atTop (𝓝 φ₀) at hPhi
  have hT : Tendsto (fun n => F (t n : W1p μ V 2)) atTop (𝓝 φ₀) := by
    simpa only [← ht, add_zero] using hPhi.add hExt
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ hT)
  obtain ⟨C, hC, hL2⟩ := exists_planar_dirichlet_L2_control (μ := μ) hd hV hp₁ hp₂ hpq
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB _ (mem_range_self 0))
  refine ⟨C * B, mul_nonneg hC hB₀, fun n => ?_⟩
  rw [W1p0.norm_value_extendByZeroL]
  exact (hL2 _ (t n).property).trans (mul_le_mul_of_nonneg_left
    ((W1p.norm_gradient_le _).trans (hB _ (mem_range_self n))) hC)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_uniform_recovery_residual_L2_bound
