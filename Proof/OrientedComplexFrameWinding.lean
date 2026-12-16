import ComplexRealJacobian
import Proof.ComplexFrameWinding

noncomputable section

open Set Function unitInterval Matrix
open scoped Matrix

namespace PLaplaceGenus

def complexLinearPart (D : ℂ →L[ℝ] ℂ) : ℂ :=
  ((1/2 : ℝ) • (D 1 - Complex.I * D Complex.I))

def complexAntilinearPart (D : ℂ →L[ℝ] ℂ) : ℂ :=
  ((1/2 : ℝ) • (D 1 + Complex.I * D Complex.I))

theorem complex_parts_apply (D : ℂ →L[ℝ] ℂ) (z : ℂ) :
    D z = complexLinearPart D * z + complexAntilinearPart D * star z := by
  have hread : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hread]
  rw [map_add,map_smul,map_smul]
  apply Complex.ext <;>
    simp [complexLinearPart, complexAntilinearPart, Complex.mul_re, Complex.mul_im] <;> ring

theorem complexRealJacobian_det_eq_norm_parts (D : ℂ →L[ℝ] ℂ) :
    (complexRealJacobian D).det = ‖complexLinearPart D‖^2 - ‖complexAntilinearPart D‖^2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [complexRealJacobian, Matrix.det_fin_two_of, complexLinearPart, complexAntilinearPart,
    Complex.mul_re, Complex.mul_im]; ring

/-- Winding about zero is independent of an oriented real-linear frame
that extends continuously across a convex filling of the small circle. -/
theorem complexWinding_eq_of_realLinear_positive_frame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : Convex ℝ U) (q : C(I,U)) (hq : q 0 = q 1)
    (A : C(U, ℂ →L[ℝ] ℂ)) (hA : ∀ x, 0 < (complexRealJacobian (A x)).det)
    (f : C(I,ℂ)) (hf : f 0 = f 1) (hn : ∀ t, f t ≠ 0)
    {z : Circle} (γ : Path z z)
    (hγ : ∀ t, (γ t : ℂ) = A (q t) (f t) / ‖A (q t) (f t)‖) :
    circleWinding γ = circleWinding (normalizedComplexLoop f hf hn) := by
  have h₁ : Continuous (fun x : U => A x 1) := A.continuous.clm_apply continuous_const
  have hI : Continuous (fun x : U => Complex.I * A x Complex.I) :=
    continuous_const.mul (A.continuous.clm_apply continuous_const)
  let a : C(U,ℂ) := ⟨fun x => complexLinearPart (A x), by
    exact (h₁.sub hI).const_smul (1/2 : ℝ)⟩
  let b : C(U,ℂ) := ⟨fun x => complexAntilinearPart (A x), by
    exact (h₁.add hI).const_smul (1/2 : ℝ)⟩
  have hab (x : U) : ‖b x‖ < ‖a x‖ := by
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply sub_pos.mp
    exact (complexRealJacobian_det_eq_norm_parts (A x)) ▸ hA x
  apply complexWinding_eq_of_positive_frame_on_convex hU q hq a b hab f hf hn γ
  intro t
  have h := hγ t
  rw [complex_parts_apply] at h
  exact h

end PLaplaceGenus

#print axioms PLaplaceGenus.complexWinding_eq_of_realLinear_positive_frame
