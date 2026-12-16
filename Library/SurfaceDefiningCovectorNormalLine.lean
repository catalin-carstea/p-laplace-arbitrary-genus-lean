import SurfaceDevelopingCovector
import EuclideanComplexForm
import BoundaryNormalLineWinding
import Mathlib.Analysis.InnerProductSpace.LinearMap

noncomputable section

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

open Function Set TauCeti InnerProductSpace unitInterval Manifold
open scoped Manifold ContDiff InnerProduct InnerProductSpace

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "c" => euclideanTwoToComplex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

omit [IsManifold HS ∞ M] in
/-- The complex covector represents the scalar differential under the
real Euclidean pairing after pushing a vector forward by the developing map. -/
theorem real_inner_developingCovector_mfderiv
    (κ : M → E) (f : M → ℝ) (x : M)
    (hκ : (mfderiv HS (𝓡 2) κ x).IsInvertible) (v : TangentSpace HS x) :
    ⟪surfaceDevelopingCovector κ f x, c (mfderiv HS (𝓡 2) κ x v)⟫_ℝ =
      (mfderiv HS 𝓘(ℝ) f x v : ℝ) := by
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
  let D : E →L[ℝ] ℝ := mfderiv HS 𝓘(ℝ) f x
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let w := surfaceDevelopingCovector κ f x
  let Y := D.comp (L.inverse.comp euclideanTwoToComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hI : L.IsInvertible := hκ
  have hb (i : Fin 2) : L.inverse (b i) = Function.invFun L (b i) := by
    apply hI.injective
    exact (hI.self_apply_inverse _).trans (rightInverse_invFun hI.surjective _).symm
  have hY : (innerSL ℝ w).toLinearMap = Y.toLinearMap := by
    apply Complex.basisOneI.ext
    intro i
    have h (i : Fin 2) : (Complex.basisOneI i) = c (b i) := by
      fin_cases i
      · simpa [b] using euclideanTwoToComplex_basis_zero.symm
      · simpa [b] using euclideanTwoToComplex_basis_one.symm
    change ⟪w,Complex.basisOneI i⟫_ℝ = D (L.inverse (euclideanTwoToComplex.symm (Complex.basisOneI i)))
    rw [h i, euclideanTwoToComplex.symm_apply_apply, hb]
    fin_cases i
    · change ⟪w, c (b 0)⟫_ℝ = D (Function.invFun L (b 0))
      rw [show c (b 0) = 1 from euclideanTwoToComplex_basis_zero, Complex.inner]
      simp [w, surfaceDevelopingCovector, D,L,b]
    · change ⟪w, c (b 1)⟫_ℝ = D (Function.invFun L (b 1))
      rw [show c (b 1) = Complex.I from euclideanTwoToComplex_basis_one, Complex.inner]
      simp [w, surfaceDevelopingCovector, D,L,b,Complex.mul_re]
  have h := DFunLike.congr_fun hY (c (L v))
  change ⟪w,c (L v)⟫_ℝ = D (L.inverse (euclideanTwoToComplex.symm (c (L v)))) at h
  rw [euclideanTwoToComplex.symm_apply_apply, hI.inverse_apply_self] at h
  exact h

private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ↥((𝓡∂ 2).boundary M)
local instance : IsManifold (𝓡 1) ∞ (Bd M) := isManifold_boundary M

theorem SurfaceExtension.Data.definingFunction_zero_on_boundary
    (d : SurfaceExtension.Data M) (x : (Bd M)) : d.f x = 0 := by
  have hxi : (x : M) ∉ (𝓡∂ 2).interior M := fun hx =>
    Set.disjoint_left.mp ((𝓡∂ 2).disjoint_interior_boundary) hx x.property
  exact le_antisymm (le_of_not_gt (fun h => hxi ((d.pos_iff x).mp h))) (d.nonneg x)

theorem SurfaceExtension.Data.definingCovector_annihilates_boundary_tangent
    (d : SurfaceExtension.Data M) (x : (Bd M))
    (v : TangentSpace (𝓡 1) x) :
    (mfderiv HS 𝓘(ℝ) (fun y => -d.f y) (x : M)
      (mfderiv (𝓡 1) HS (Subtype.val : (Bd M) → M) x v) : ℝ) = 0 := by
  have hval : ContMDiff (𝓡 1) HS ∞ (Subtype.val : (Bd M) → M) :=
    (isImmersion_subtypeVal_boundary M).contMDiff
  have hcomp := mfderiv_comp x (d.smooth.neg.mdifferentiableAt (by simp))
    (hval.mdifferentiableAt (by simp))
  have hzero : (fun y => -d.f y) ∘ (Subtype.val : (Bd M) → M) = (fun _ => (0 : ℝ)) := by
    funext y
    simp [d.definingFunction_zero_on_boundary y]
  rw [hzero, mfderiv_const] at hcomp
  exact DFunLike.congr_fun hcomp.symm v

/-- The signed defining differential and a unit normal in the flat
developing frame read the same normal line along the actual boundary. -/
theorem SurfaceExtension.Data.circleWinding_normal_eq_definingCovector
    (d : SurfaceExtension.Data M) (κ : M → E)
    (hκ : ∀ x, (mfderiv HS (𝓡 2) κ x).IsInvertible)
    (β : I → (Bd M)) {u z : Circle} (n : Path u u) (η : Path z z)
    (hn : ∀ t v,
      ⟪(n t : ℂ),c (mfderiv HS (𝓡 2) κ (β t)
        (mfderiv (𝓡 1) HS (Subtype.val : (Bd M) → M) (β t) v))⟫_ℝ = 0)
    (hη : ∀ t : I, (η t : ℂ) =
      (let X := surfaceDevelopingCovector κ (fun y => -d.f y) (β t)
       X / ‖X‖)) : circleWinding n = circleWinding η := by
  let v (t : I) : TangentSpace (𝓡 1) (β t) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let W (t : I) : ℂ := c (mfderiv HS (𝓡 2) κ (β t)
    (mfderiv (𝓡 1) HS (Subtype.val : (Bd M) → M) (β t) (v t)))
  have hImm : IsImmersion (𝓡 1) HS ∞ (Subtype.val : (Bd M) → M) :=
    isImmersion_subtypeVal_boundary M
  have hW (t : I) : W t ≠ 0 := by
    apply (map_ne_zero_iff euclideanTwoToComplex.toLinearEquiv euclideanTwoToComplex.injective).2
    apply (map_ne_zero_iff _ (hκ (β t)).injective).2
    apply (map_ne_zero_iff _ (hImm.mfderiv_injective (by simp) (β t))).2
    exact (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.ne_zero 0
  apply circleWinding_eq_of_common_normal_line n η W hW (fun t => hn t (v t))
  intro t
  have horth : ⟪surfaceDevelopingCovector κ (fun y => -d.f y) (β t),W t⟫_ℝ = 0 := by
    rw [real_inner_developingCovector_mfderiv κ _ _ (hκ _)]
    exact d.definingCovector_annihilates_boundary_tangent (β t) (v t)
  rw [hη]
  change ⟪surfaceDevelopingCovector κ (fun y => -d.f y) (β t) /
    (‖surfaceDevelopingCovector κ (fun y => -d.f y) (β t)‖ : ℂ), W t⟫_ℝ = 0
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, real_inner_smul_left, horth, mul_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfaceExtension.Data.circleWinding_normal_eq_definingCovector
