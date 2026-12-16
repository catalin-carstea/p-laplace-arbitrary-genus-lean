import RegularizedFactoredDirichletMinimizer
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Function MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped NNReal ENNReal Distributions InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3300000 in
/-- The double-regularized Dirichlet minimizer solves the actual weak
regularized p-Laplace equation and has the prescribed zero-trace difference. -/
theorem exists_regularizedFactored_dirichlet_weak_solution
    {Ω : Opens E} {c : E} {R : ℝ≥0} (hΩ : (Ω : Set E) ⊆ Metric.ball c (R : ℝ))
    (lift : W1p Vol Ω 2)
    {s ε δ M : ℝ} (hε : 0 < ε) (hs₀ : -(1 / 2 : ℝ) ≤ s) (hs₁ : s ≤ 0)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    {A : E → E →L[ℝ] E} (hA : AEStronglyMeasurable A ((Vol).restrict (Ω : Set E)))
    (hMA : ∀ x, ‖A x‖ ≤ M) :
    ∃ u : W1p Vol Ω 2, u - lift ∈ w1p0Submodule Vol Ω 2 ∧
      (∀ z : W1p0 Vol Ω 2,
        (∫ x in (Ω : Set E), regularizedFactoredEnergy s ε δ (A x) (W1p.gradient u x)) ≤
        ∫ x in (Ω : Set E), regularizedFactoredEnergy s ε δ (A x)
          (W1p.gradient (lift + (z : W1p Vol Ω 2)) x)) ∧
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
        (regularizedFactoredFlux s ε δ (A x) (W1p.gradient u x)) = 0) := by
  obtain ⟨z, hz⟩ := exists_regularizedFactored_dirichlet_minimizer hΩ lift hε hs₀ hs₁ hδ hM hA hMA
  let u := lift + (z : W1p Vol Ω 2)
  refine ⟨u, ?_, hz, ?_⟩
  · change lift + (z : W1p Vol Ω 2) - lift ∈ _
    rw [add_comm lift, add_sub_cancel_right]
    exact z.property
  intro φ
  let ν := (Vol).restrict (Ω : Set E)
  let w := W1p.ofTestFunctionₗ Vol Ω 2 φ
  have hw : w ∈ w1p0Submodule Vol Ω 2 := W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  let w₀ : W1p0 Vol Ω 2 := ⟨w, hw⟩
  let a := (W1p.gradient u : E → E)
  let v := (W1p.gradient w : E → E)
  let F (t : ℝ) := ∫ x, regularizedFactoredEnergy s ε δ (A x) (a x + t • v x) ∂ν
  let G := W1p.gradientL (mu := Vol) (Omega := Ω) (p := 2)
  have hMin (t : ℝ) : F 0 ≤ F t := by
    have h := hz (z + t • w₀)
    have he : lift + ((z + t • w₀ : W1p0 Vol Ω 2) : W1p Vol Ω 2) = u + t • w := by
      change lift + ((z : W1p Vol Ω 2) + t • w) = (lift + (z : W1p Vol Ω 2)) + t • w
      rw [add_assoc]
    rw [he] at h
    have hsum : W1p.gradient (u + t • w) = W1p.gradient u + t • W1p.gradient w := by
      change G (u + t • w) = G u + t • G w
      rw [map_add, map_smul]
    rw [hsum] at h
    change (∫ x, regularizedFactoredEnergy s ε δ (A x) (a x) ∂ν) ≤
      ∫ x, regularizedFactoredEnergy s ε δ (A x) ((W1p.gradient u + t • W1p.gradient w) x) ∂ν at h
    have hRep := (Lp.coeFn_add (W1p.gradient u) (t • W1p.gradient w)).trans
      ((Lp.coeFn_smul t (W1p.gradient w)).mono fun x hx => congrArg (a x + ·) hx)
    change (∫ x, regularizedFactoredEnergy s ε δ (A x) (a x + (0 : ℝ) • v x) ∂ν) ≤ _
    rw [show (fun x => regularizedFactoredEnergy s ε δ (A x) (a x + (0 : ℝ) • v x)) =
      (fun x => regularizedFactoredEnergy s ε δ (A x) (a x)) by funext x; rw [zero_smul, add_zero]]
    exact h.trans_eq (integral_congr_ae (hRep.mono fun x hx =>
      congrArg (regularizedFactoredEnergy s ε δ (A x)) hx))
  have hLocal : IsLocalMin F 0 := Eventually.of_forall hMin
  have hs : -1 < s := by linarith
  have hDiff := hasDerivAt_integral_regularizedFactoredEnergy hε hs hs₁ hδ.le hM
    hA hMA (Lp.memLp (W1p.gradient u)) (Lp.memLp (W1p.gradient w))
  have hZ : (∫ x, ⟪regularizedFactoredFlux s ε δ (A x) (a x), v x⟫_ℝ ∂ν) = 0 := by
    rw [← hDiff.deriv]
    exact hLocal.deriv_eq_zero
  refine (integral_congr_ae ?_).trans hZ
  have hgrad : v =ᵐ[ν] ∇ (φ : E → ℝ) := by
    dsimp only [v, w]
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae 2 φ
  filter_upwards [hgrad] with x hx
  rw [hx, real_inner_comm, ← toDual_apply_apply, toDual_gradient]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_regularizedFactored_dirichlet_weak_solution
