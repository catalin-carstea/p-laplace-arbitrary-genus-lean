import BoundaryAngularRadialReadout
import BoundaryNormalLineWinding

noncomputable section

open Filter Function Set unitInterval
open scoped ComplexConjugate InnerProductSpace

namespace PLaplaceGenus

/-- The rotating outward normal and the two scalar components of a field
are continuous loops for a continuous nonzero developed tangent. -/
theorem exists_outwardDevelopedFrameLoop
    (v F : C(I,ℂ)) (hv : ∀ t, v t ≠ 0)
    (hV : v 0 = v 1) (hF : F 0 = F 1) :
    ∃ (z : Circle) (n : Path z z) (a b : C(I,ℝ)),
      a 0 = a 1 ∧ b 0 = b 1 ∧
      (∀ t, (n t : ℂ) = (-Complex.I * v t) / ‖v t‖) ∧
      (∀ t, a t = ⟪(n t : ℂ),F t⟫_ℝ ∧ b t = ⟪Complex.I * (n t : ℂ),F t⟫_ℝ) ∧
      (∀ t, F t = (n t : ℂ) * Complex.mk (a t) (b t)) := by
  let w : C(I,ℂ) := ⟨fun t => -Complex.I * v t,continuous_const.mul v.continuous⟩
  have hw (t : I) : w t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hv t)
  have hw01 : w 0 = w 1 := congrArg (-Complex.I * ·) hV
  let z := normalizeComplex (w 0) (hw 0)
  let n : Path z z := normalizedComplexLoop w hw01 hw
  let R : C(I,ℂ) := ⟨fun t => (n t : ℂ)⁻¹ * F t,
    (continuous_subtype_val.comp n.continuous).inv₀ (fun t => Circle.coe_ne_zero (n t))
      |>.mul F.continuous⟩
  have hR : R 0 = R 1 := by
    change (n 0 : ℂ)⁻¹ * F 0 = (n 1 : ℂ)⁻¹ * F 1
    rw [n.source,n.target,hF]
  let a : C(I,ℝ) := ⟨fun t => (R t).re,Complex.continuous_re.comp R.continuous⟩
  let b : C(I,ℝ) := ⟨fun t => (R t).im,Complex.continuous_im.comp R.continuous⟩
  refine ⟨z,n,a,b,congrArg Complex.re hR,congrArg Complex.im hR,?_,?_,?_⟩
  · intro t
    change (normalizeComplex (w t) (hw t) : ℂ) = _
    rw [coe_normalizeComplex]
    simp [w]
  · intro t
    have hn : (n t : ℂ)⁻¹ = conj (n t : ℂ) := (Circle.coe_inv_eq_conj (n t))
    change (((n t : ℂ)⁻¹ * F t).re = _) ∧ (((n t : ℂ)⁻¹ * F t).im = _)
    rw [hn,Complex.inner,Complex.inner,map_mul,Complex.conj_I]
    constructor
    · rw [mul_comm]
    · rw [show F t * (-Complex.I * conj (n t : ℂ)) =
          -Complex.I * (conj (n t : ℂ) * F t) by ring,Complex.mul_re]
      simp
  · intro t
    change F t = (n t : ℂ) * Complex.mk (R t).re (R t).im
    rw [show Complex.mk (R t).re (R t).im = R t from Complex.ext rfl rfl]
    change F t = (n t : ℂ) * ((n t : ℂ)⁻¹ * F t)
    rw [← mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero (n t)),one_mul]

/-- Rotation by a negative quarter turn gives a vector orthogonal to
every scalar multiple of the developed tangent. -/
theorem outward_normalized_tangent_orthogonal (v : ℂ) (s : ℝ) :
    ⟪(-Complex.I * v) / (‖v‖ : ℂ),s • v⟫_ℝ = 0 := by
  have h : ⟪-Complex.I * v,v⟫_ℝ = 0 := by
    rw [Complex.inner,Complex.mul_re]
    simp only [Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    ring
  rw [div_eq_inv_mul,← Complex.ofReal_inv,← Complex.real_smul,real_inner_smul_left,
    real_inner_smul_right,h,mul_zero,mul_zero]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_outwardDevelopedFrameLoop
#print axioms PLaplaceGenus.outward_normalized_tangent_orthogonal
