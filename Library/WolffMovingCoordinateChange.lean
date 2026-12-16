import WolffScaledH2TransitionJets
import Mathlib.Analysis.Calculus.FDeriv.Comp

noncomputable section

open Function Set
open scoped ContDiff Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Where the direct adaptation has positive determinant bounded above,
the determinant of its smooth inverse has the reciprocal lower bound. -/
theorem inverseDet_lower_of_forward
    (F : E ≃ₜ E) (hF : Differentiable ℝ (F : E → E))
    (hInv : Differentiable ℝ (F.symm : E → E))
    {q : E} {D : ℝ}
    (hPos : 0 < (fderiv ℝ (F : E → E) q).det)
    (hUpper : (fderiv ℝ (F : E → E) q).det ≤ D) :
    D⁻¹ ≤ |(fderiv ℝ (F.symm : E → E) (F q)).det| := by
  let d := (fderiv ℝ (F : E → E) q).det
  let r := (fderiv ℝ (F.symm : E → E) (F q)).det
  have hComp : (fderiv ℝ (F.symm : E → E) (F q)).comp (fderiv ℝ (F : E → E) q) =
      ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp q (hInv _) (hF _), F.symm_comp_self, fderiv_id]
  have hDet := congrArg ContinuousLinearMap.det hComp
  change LinearMap.det ((fderiv ℝ (F.symm : E → E) (F q)).toLinearMap.comp
    (fderiv ℝ (F : E → E) q).toLinearMap) = LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) at hDet
  rw [LinearMap.det_comp,LinearMap.det_id] at hDet
  have hr : r = d⁻¹ := by
    change r*d = 1 at hDet
    have hr' : r = 1 * d⁻¹ := (eq_mul_inv_iff_mul_eq₀ hPos.ne').2 hDet
    simpa only [one_mul] using hr'
  rw [show (fderiv ℝ (F.symm : E → E) (F q)).det = d⁻¹ from hr,
    abs_of_pos (inv_pos.mpr hPos)]
  exact inv_anti₀ hPos hUpper

/-- The forward transition from fixed reference coordinates to the
moving adapted chart preserves the scaled H² coefficient bounds. -/
theorem movingCoordinateChange_scaledH2
    (g β : E → E) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    {q : E} {h A L a m : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) (hA : 0 ≤ A)
    (hg₁ : ‖iteratedFDeriv ℝ 1 g q‖ ≤ L) (hg₂ : ‖iteratedFDeriv ℝ 2 g q‖ ≤ L)
    (hb₁ : ‖iteratedFDeriv ℝ 1 β (g q)‖ ≤ A)
    (hb₂ : h * ‖iteratedFDeriv ℝ 2 β (g q)‖ ≤ A)
    (hDetg : m ≤ |(fderiv ℝ g q).det|)
    (hDetβ : a ≤ |(fderiv ℝ β (g q)).det|) (hm : 0 ≤ m) :
    ‖fderiv ℝ (β ∘ g) q‖ ≤ A * L ∧
      a * m ≤ |(fderiv ℝ (β ∘ g) q).det| ∧
      ∀ i j : Fin 2, let c (y : E) := (fderiv ℝ (β ∘ g) y (e j)) i
        |c q| ≤ A * L ∧ h * ‖∇ c q‖ ≤ A * L + A * L^2 := by
  have hG₂ : h * ‖iteratedFDeriv ℝ 2 g q‖ ≤ L :=
    (mul_le_of_le_one_left (norm_nonneg _) h₁).trans hg₂
  obtain ⟨hNorm,hCoef⟩ := scaledH2_compJetBounds
    (S := (univ : Set E)) (T := (univ : Set E)) (x := q)
    isOpen_univ isOpen_univ (mapsTo_univ _ _) (mem_univ q)
    (hg.of_le (by simp)).contDiffOn (hβ.of_le (by simp)).contDiffOn
    hh hA hg₁ hG₂ hb₁ hb₂
  refine ⟨hNorm,?_,hCoef⟩
  rw [fderiv_comp q (hβ.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  change a*m ≤ |LinearMap.det ((fderiv ℝ β (g q)).toLinearMap.comp
    (fderiv ℝ g q).toLinearMap)|
  rw [LinearMap.det_comp,abs_mul]
  exact mul_le_mul hDetβ hDetg hm (abs_nonneg _)

/-- The inverse transition to the fixed reference chart preserves the
same scaled H² coefficient bounds. -/
theorem movingCoordinateChange_inverse_scaledH2
    (g β : E → E) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hβ : ContDiff ℝ (⊤ : ℕ∞) β)
    {x : E} {h A L a m : ℝ}
    (hh : 0 < h) (h₁ : h ≤ 1) (hL : 0 ≤ L)
    (hg₁ : ‖iteratedFDeriv ℝ 1 g (β x)‖ ≤ L) (hg₂ : ‖iteratedFDeriv ℝ 2 g (β x)‖ ≤ L)
    (hb₁ : ‖iteratedFDeriv ℝ 1 β x‖ ≤ A)
    (hb₂ : h * ‖iteratedFDeriv ℝ 2 β x‖ ≤ A)
    (hDetg : m ≤ |(fderiv ℝ g (β x)).det|)
    (hDetβ : a ≤ |(fderiv ℝ β x).det|) (ha : 0 ≤ a) :
    ‖fderiv ℝ (g ∘ β) x‖ ≤ L * A ∧
      m * a ≤ |(fderiv ℝ (g ∘ β) x).det| ∧
      ∀ i j : Fin 2, let c (y : E) := (fderiv ℝ (g ∘ β) y (e j)) i
        |c x| ≤ L * A ∧ h * ‖∇ c x‖ ≤ L * A + L * A^2 := by
  obtain ⟨hNorm,hCoef⟩ := scaledH2_transitionJetBounds
    (S := (univ : Set E)) (T := (univ : Set E)) (x := x)
    isOpen_univ isOpen_univ (mapsTo_univ _ _) (mem_univ x)
    (hβ.of_le (by simp)).contDiffOn (hg.of_le (by simp)).contDiffOn
    hh h₁ hL hb₁ hb₂ hg₁ hg₂
  refine ⟨hNorm,?_,hCoef⟩
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hβ.differentiable (by simp) _)]
  change m*a ≤ |LinearMap.det ((fderiv ℝ g (β x)).toLinearMap.comp
    (fderiv ℝ β x).toLinearMap)|
  rw [LinearMap.det_comp,abs_mul]
  exact mul_le_mul hDetg hDetβ ha (abs_nonneg _)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.inverseDet_lower_of_forward
#print axioms PLaplaceGenus.Wolff.movingCoordinateChange_scaledH2

#print axioms PLaplaceGenus.Wolff.movingCoordinateChange_inverse_scaledH2
