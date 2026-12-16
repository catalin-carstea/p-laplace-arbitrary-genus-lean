import OddBoundaryJets
import OddBoundaryHolder
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

noncomputable section

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Metric InnerProductSpace Laplacian TauCeti
open scoped NNReal ContDiff Topology BigOperators

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

private theorem flatDirichletJet_normalEntry_eq_zero_of_trace_zero
    (k : Fin 2) {U : Set E} (hU : IsOpen U)
    {u : E → ℝ} {d : E → G} {h : E → H}
    (hzero : ∀ x ∈ U, x k = 0 → u x = 0)
    (hD : ∀ x ∈ flatPositive (flatCoordinateL k) U,
      HasFDerivWithinAt u (d x) (flatPositive (flatCoordinateL k) U) x)
    (hH : ∀ x ∈ flatPositive (flatCoordinateL k) U,
      HasFDerivWithinAt d (h x) (flatPositive (flatCoordinateL k) U) x)
    {x : E} (hx : x ∈ U) (hx₀ : x k = 0)
    (htrace : ∑ i : Fin 2, h x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0) :
    h x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = 0 := by
  have htan (i : Fin 2) (hi : i ≠ k) :
      h x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
    let ℓ := flatCoordinateL k
    let w := EuclideanSpace.single i (1 : ℝ)
    have hw : ℓ w = 0 := by simpa [ℓ, w] using hi.symm
    let ev : G →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have hdZero (y : E) (hy : y ∈ U) (hy₀ : ℓ y = 0) : d y w = 0 :=
      flatTangentDerivative_eq_zero_of_vanish ℓ hU hzero hy hy₀ hw (hD y ⟨hy, hy₀.ge⟩)
    have hdw : HasFDerivWithinAt (fun y => d y w) (ev.comp (h x)) (flatPositive ℓ U) x :=
      ev.hasFDerivAt.comp_hasFDerivWithinAt x (hH x ⟨hx, hx₀.ge⟩)
    change h x w w = 0
    have hz := flatTangentDerivative_eq_zero_of_vanish ℓ hU hdZero hx hx₀ hw hdw
    exact hz
  rwa [Finset.sum_eq_single k (fun i _ hi => htan i hi) (by simp)] at htrace

/-- The half-ball Dirichlet Schauder estimate for the Laplacian when the
Hölder forcing vanishes on the flat face. The hypotheses use one-sided
first and second derivatives, so the argument does not assume that the
Dirichlet jet has any global extension. -/
theorem exists_holderOnWith_dirichletLaplacian_hessian_flatHalfBall
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (k : Fin 2) {r : ℝ} {Mu K : ℝ≥0}
        {u f : E → ℝ} {d : E → G} {h : E → H}, 0 < r →
        (let U := ball (0 : E) (2 * r)
         let A := flatPositive (flatCoordinateL k) U
         (∀ x ∈ U, x k = 0 → u x = 0) →
         (∀ x ∈ U, 0 ≤ x k → |u x| ≤ Mu) →
         (∀ x ∈ A, HasFDerivWithinAt u (d x) A x) →
         (∀ x ∈ A, HasFDerivWithinAt d (h x) A x) →
         (∃ V : ℝ≥0, HolderOnWith V α h A) →
         HolderOnWith K α f A →
         (∀ x ∈ A, (∑ i : Fin 2, h x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = f x) →
         (∀ x ∈ U, x k = 0 → f x = 0) →
         HolderOnWith (C * (r ^ (-(2 + (α : ℝ))) * Mu + 2 * K)).toNNReal α
           h (flatPositive (flatCoordinateL k) (closedBall 0 r))) := by
  obtain ⟨C, hC, hest⟩ := exists_holderOnWith_hessian_flatHalfBall_of_oddReflection hα hα1
  refine ⟨C, hC, ?_⟩
  intro k r Mu K u f d h hr
  dsimp only
  intro hzero hu hD hH hHC hf hEq hfzero
  let U := ball (0 : E) (2 * r)
  let A := flatPositive (flatCoordinateL k) U
  let v := flatOddExtension k u
  obtain ⟨V, hV⟩ := hHC
  have hHcont : ContinuousOn h A := hV.continuousOn hα
  have hNN (x : E) (hx : x ∈ U) (hx₀ : x k = 0) :
      h x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = 0 :=
    flatDirichletJet_normalEntry_eq_zero_of_trace_zero k isOpen_ball hzero hD hH hx hx₀
      ((hEq x ⟨hx, hx₀.ge⟩).trans (hfzero x hx hx₀))
  obtain ⟨hv, -, hread⟩ := contDiffOn_flatOddExtension_of_boundaryJets k (2 * r)
    hzero hD hH hHcont hNN
  have hcap {ρ : ℝ} (hρ : ρ < 2 * r) :
      flatPositive (flatCoordinateL k) (closedBall (0 : E) ρ) ⊆ A :=
    fun _ hx => ⟨closedBall_subset_ball hρ hx.1, hx.2⟩
  have hVfull (ρ : ℝ) (hρ : ρ < 2 * r) :
      ∃ V' : ℝ≥0, HolderOnWith V' α (iteratedFDeriv ℝ 2 v) (closedBall 0 ρ) := by
    have hside : HolderOnWith V α (fderiv ℝ (fderiv ℝ v))
        (flatPositive (flatCoordinateL k) (closedBall 0 ρ)) := by
      apply HolderOnWith.of_dist_le
      intro x hx y hy
      rw [hread (hcap hρ hx), hread (hcap hρ hy)]
      exact hV.dist_le (hcap hρ hx) (hcap hρ hy)
    exact ⟨2 * V, holderOnWith_iteratedFDeriv_flatOddExtension_of_positive k hρ hzero
      ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two v).1 hside)⟩
  have hvEq (x : E) (hx : x ∈ U) (hk : 0 ≤ x k) : Δ v x = f x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun (Fin 2) ℝ)]
    have hxread : fderiv ℝ (fderiv ℝ v) x = h x := hread (show x ∈ A from ⟨hx, hk⟩)
    simpa only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hxread]
      using hEq x ⟨hx, hk⟩
  have hs := (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two v).2
    (hest k hr hzero hu hv hVfull hf hvEq)
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  have hsmall : r < 2 * r := by linarith
  rw [← hread (hcap hsmall hx), ← hread (hcap hsmall hy)]
  exact hs.dist_le hx hy

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_dirichletLaplacian_hessian_flatHalfBall
