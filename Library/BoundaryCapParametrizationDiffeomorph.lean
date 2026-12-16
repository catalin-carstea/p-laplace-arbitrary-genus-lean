import BoundarySmoothPositiveComponentParametrizations

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => (𝓡 1)
local notation "IR" => 𝓘(ℝ)

variable {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₁ N] [IsManifold I₁ ∞ N]

/-- The real coordinate used for a positive circle parametrization is a
surjective local diffeomorphism onto the circle. -/
theorem isLocalDiffeomorph_standardBoundaryCoordinate :
    IsLocalDiffeomorph I₁ I₁ ∞ (fun x : E₁ =>
      standardBoundaryCircle (surfaceBoundaryCoordinate x)) := by
  have hexp : IsLocalDiffeomorph IR I₁ ∞ Circle.exp := by
    intro t
    apply isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
      contMDiff_circleExp.contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp)
    · exact injective_mfderiv_circleExp t
    · simp
  let S : E₁ ≃L[ℝ] ℝ := surfaceBoundaryCoordinate.trans
    ((LinearEquiv.smulOfNeZero ℝ ℝ (2 * Real.pi) (by positivity)).toContinuousLinearEquiv)
  have hS : IsLocalDiffeomorph I₁ IR ∞ S :=
    S.toDiffeomorph.isLocalDiffeomorph
  exact fun x => (hS x).comp (hg := hexp (S x))

/-- A smooth boundary circle with the exhibited positive derivative
has a smooth local inverse at every point. -/
theorem isLocalDiffeomorph_of_positiveBoundaryParametrization
    (o : Manifold.Orientation I₁ N (Fin 1)) {e : Circle → N}
    (he : ContMDiff I₁ I₁ ∞ e)
    (hp : ∀ y : E₁, Manifold.Orientation.IsOrientationPreservingAt
      standardBoundaryModelOrientation o
      (fun z : E₁ => e (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y) :
    IsLocalDiffeomorph I₁ I₁ ∞ e := by
  let q := fun x : E₁ => standardBoundaryCircle (surfaceBoundaryCoordinate x)
  have hs : Surjective q := by
    intro u
    obtain ⟨t,rfl⟩ := Circle.exp_surjective u
    refine ⟨surfaceBoundaryCoordinate.symm (t / (2*Real.pi)),?_⟩
    change Circle.exp (2 * Real.pi * surfaceBoundaryCoordinate
      (surfaceBoundaryCoordinate.symm (t / (2*Real.pi)))) = Circle.exp t
    rw [ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    field_simp [Real.pi_ne_zero]
  intro u
  obtain ⟨y,rfl⟩ := hs u
  have hq := isLocalDiffeomorph_standardBoundaryCoordinate
  have H : IsLocalDiffeomorphAt I₁ I₁ ∞ (e ∘ q) y := by
    apply isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
      (he.comp hq.contMDiff).contMDiffOn isOpen_univ (mem_univ _)
      BoundarylessManifold.isInteriorPoint (by simp)
    · exact (hp y).isInvertible_mfderiv.injective
    · simp
  exact H.of_comp_right (hq y)

end PLaplaceGenus

#print axioms PLaplaceGenus.isLocalDiffeomorph_of_positiveBoundaryParametrization
