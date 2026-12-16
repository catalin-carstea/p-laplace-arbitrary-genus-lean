import BoundaryDevelopedFaceFrame
import EuclideanComplexForm

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "C" => euclideanTwoToComplex

theorem euclideanTwoToComplex_eq_mk (x : E) : C x = Complex.mk (x 0) (x 1) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hSum := congrArg C (e.sum_repr x)
  change C (∑ i : Fin 2, e.repr x i • e i) = C x at hSum
  rw [map_sum,Fin.sum_univ_two,map_smul,map_smul] at hSum
  simp only [e,EuclideanSpace.basisFun_repr,euclideanTwoToComplex_basis_zero,
    euclideanTwoToComplex_basis_one] at hSum
  apply hSum.symm.trans
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]

/-- The normalized outward quarter turn of the actual developed
velocity is the outward vector of the physical face frame. -/
theorem developedFaceFrame_read_normal
    {P : Mat₂} {ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s)
    (b : OrthonormalBasis (Fin 2) ℝ E)
    (h0 : WithLp.ofLp (b 0) = ![-P 1 1 / ℓ, P 0 1 / ℓ])
    (h1 : WithLp.ofLp (b 1) = ![-P 0 1 / ℓ, -P 1 1 / ℓ])
    (v : ℂ) (hv : v = C ((-s) • WithLp.toLp 2 (P.col 1))) :
    (-Complex.I * v) / (‖v‖ : ℂ) = C (b 0) ∧ Complex.I * C (b 0) = C (b 1) := by
  let z : E := WithLp.toLp 2 (P.col 1)
  have hVec : (-s) • z = (s*ℓ) • b 1 := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_smul,WithLp.ofLp_smul,h1]
    funext i
    fin_cases i
    · change -s * P 0 1 = (s * ℓ) * (-P 0 1 / ℓ)
      field_simp [hℓ.ne']
    · change -s * P 1 1 = (s * ℓ) * (-P 1 1 / ℓ)
      field_simp [hℓ.ne']
  have hv' : v = (s*ℓ) • C (b 1) := by rw [hv,show WithLp.toLp 2 (P.col 1) = z from rfl,hVec,map_smul]
  have hLen : ‖v‖ = s*ℓ := by
    rw [hv',norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos hs hℓ),
      euclideanTwoToComplex.norm_map,b.norm_eq_one,mul_one]
  have hRotate : -Complex.I * C (b 1) = C (b 0) := by
    rw [euclideanTwoToComplex_eq_mk,euclideanTwoToComplex_eq_mk]
    have h01 := congrFun h0 0
    have h02 := congrFun h0 1
    have h11 := congrFun h1 0
    have h12 := congrFun h1 1
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h01 h02 h11 h12
    apply Complex.ext <;>
      simp [Complex.mul_re,Complex.mul_im,show b 0 0 = _ from h01,show b 0 1 = _ from h02,
        show b 1 0 = _ from h11,show b 1 1 = _ from h12,neg_div]
  constructor
  · rw [hLen,hv',Complex.real_smul]
    calc
      _ = ((s*ℓ : ℝ) : ℂ) * (-Complex.I * C (b 1)) / ((s*ℓ : ℝ) : ℂ) := by ring
      _ = -Complex.I * C (b 1) :=
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos hs hℓ).ne')
      _ = C (b 0) := hRotate
  · rw [← hRotate,← mul_assoc]
    simp

end PLaplaceGenus

#print axioms PLaplaceGenus.developedFaceFrame_read_normal
