import WeakChartDivergenceCurl
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

open Set
open scoped InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

set_option maxHeartbeats 3500000 in
/-- The counterclockwise rotation of a differentiable divergence-free
planar current has a classical potential on each open convex patch. -/
theorem exists_hasFDerivAt_stream_of_differentiable_divergence_zero
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩconv : Convex ℝ Ω) {J : E → E}
    (hJ : DifferentiableOn ℝ J Ω)
    (hdiv : ∀ x ∈ Ω, (∑ i, ⟪e i, fderiv ℝ J x (e i)⟫_ℝ) = 0) :
    ∃ u : E → ℝ, ∀ x ∈ Ω, HasFDerivAt u (innerSL ℝ (weakChartQuarterTurn (J x))) x := by
  let ω := fun x => innerSL ℝ (weakChartQuarterTurn (J x))
  let T : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp weakChartQuarterTurn
  have hωD (x : E) (hx : x ∈ Ω) : HasFDerivAt ω (T.comp (fderiv ℝ J x)) x :=
    T.hasFDerivAt.comp x ((hJ x hx).differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
  apply hΩconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hΩ
    (fun x hx => (hωD x hx).differentiableAt.differentiableWithinAt)
  intro x hx u v
  let D := fderiv ℝ ω x
  have hread (a b : E) : D a b = ⟪weakChartQuarterTurn (fderiv ℝ J x a), b⟫_ℝ := by
    dsimp [D]
    rw [(hωD x hx).fderiv]
    rfl
  have h₀₁ : D (e 0) (e 1) = D (e 1) (e 0) := by
    have hD := hdiv x hx
    rw [Fin.sum_univ_two] at hD
    rw [hread, hread, weakChartQuarterTurn_apply, weakChartQuarterTurn_apply]
    have h₀ : ⟪e 0, e 0⟫_ℝ = 1 := by simp
    have h₁ : ⟪e 1, e 1⟫_ℝ = 1 := by simp
    have h₀₁ : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.inner_eq_zero (by decide)
    have h₁₀ : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.inner_eq_zero (by decide)
    simp only [inner_sub_left, real_inner_smul_left, h₀, h₁, h₀₁, h₁₀, mul_one, mul_zero,
      sub_zero, zero_sub]
    linarith
  have hE (i j : Fin 2) : D (e i) (e j) = D (e j) (e i) := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact h₀₁
    · exact h₀₁.symm
    · rfl
  have hEq : D = D.flip := by
    apply DFunLike.coe_injective
    apply congrArg (fun L : E →ₗ[ℝ] E →L[ℝ] ℝ => (L : E → E →L[ℝ] ℝ))
    apply e.toBasis.ext
    intro i
    apply DFunLike.coe_injective
    apply congrArg (fun L : E →ₗ[ℝ] ℝ => (L : E → ℝ))
    exact e.toBasis.ext fun j => hE i j
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) hEq

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_hasFDerivAt_stream_of_differentiable_divergence_zero
