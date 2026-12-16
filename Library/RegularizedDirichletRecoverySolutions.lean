import RegularizedDirichletRecoveryConvergence
import RegularizedFactoredDirichletWeak
import RegularizedDirichletRecoveryParameters
import WeakFactoredPFluxMinimizes

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal NNReal Topology Gradient InnerProductSpace Distributions

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 4300000 in
/-- Along any square-integrable recovery lifts converging to the given
primal weak solution, choose positive double regularizations and solve
the corresponding affine Dirichlet problems. The solutions converge in
the original W¹,p topology to the given solution. -/
theorem exists_regularizedFactored_recoverySolutions
    {Ω : Opens E} [IsFiniteMeasure ((Vol).restrict (Ω : Set E))]
    {c : E} {R : ℝ≥0} (hΩ : (Ω : Set E) ⊆ Metric.ball c (R : ℝ))
    {p : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (hpq : ENNReal.ofReal p ≤ 2)
    (A : E → E →L[ℝ] E) (M N : ℝ≥0)
    (hA : AEStronglyMeasurable A ((Vol).restrict (Ω : Set E)))
    (hM : ∀ x, ‖A x‖ ≤ M)
    (hN : ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ∀ v : E, ‖v‖ ≤ (N : ℝ) * ‖A x v‖)
    (u : W1p Vol Ω (ENNReal.ofReal p))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate (ENNReal.ofReal p)]
    (hJ : MemLp (fun x => factoredGradientFlux (p - 2) (A x) (W1p.gradient u x)) q
      ((Vol).restrict (Ω : Set E)))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E),
      ⟪factoredGradientFlux (p - 2) (A x) (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ = 0)
    (lift : ℕ → W1p Vol Ω 2)
    (hLift : Tendsto (fun n => W1p.ofExponentLEL hpq (lift n)) atTop (𝓝 u)) :
    ∃ (ε δ : ℕ → ℝ) (v : ℕ → W1p Vol Ω 2),
      (∀ n, 0 < ε n ∧ 0 < δ n) ∧
      Tendsto ε atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ n, v n - lift n ∈ w1p0Submodule Vol Ω 2) ∧
      (∀ n (φ : 𝓓(Ω, ℝ)), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
        (regularizedFactoredFlux (p / 2 - 1) (ε n) (δ n) (A x) (W1p.gradient (v n) x)) = 0) ∧
      Tendsto (fun n => W1p.ofExponentLEL hpq (v n)) atTop (𝓝 u) := by
  obtain ⟨ε, δ, hpos, hε, hδ, hCost⟩ :=
    exists_regularized_recovery_parameters (fun n => ‖W1p.gradient (lift n)‖ ^ 2) (fun _ => sq_nonneg _)
  have hs : -(1 / 2 : ℝ) ≤ p / 2 - 1 := by linarith
  have hs' : p / 2 - 1 ≤ 0 := by linarith
  choose v hv hMin hvEq using fun n =>
    exists_regularizedFactored_dirichlet_weak_solution hΩ (lift n)
      (hpos n).1 hs hs' (hpos n).2 M.coe_nonneg hA hM
  refine ⟨ε, δ, v, hpos, hε, hδ, hv, hvEq, ?_⟩
  refine tendsto_regularizedFactored_dirichlet_recovery hΩ hp hp₂ hpq A M N hA hM hN u lift v hLift hv
    ε δ (fun n => (hpos n).1) (fun n => (hpos n).2.le) hε hCost ?_ ?_
  · intro n
    simpa only [Submodule.coe_zero, add_zero] using hMin n 0
  · intro T z hz
    exact weak_factoredPFlux_minimizes_weighted_gradient hp u A M hA (Eventually.of_forall hM) hJ hweak ⟨z, hz⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_regularizedFactored_recoverySolutions
