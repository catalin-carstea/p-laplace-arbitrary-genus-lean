import BoundaryWindingIdentification
import Proof.CircleWindingAlgebra
import Proof.SurfaceIndexComposition
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.DiscreteSubset

noncomputable section

open Set unitInterval
open scoped InnerProduct InnerProductSpace

namespace PLaplaceGenus

private theorem unit_orthogonal_div_mem_signs (a b : Circle) (v : ℂ) (hv : v ≠ 0)
    (ha : ⟪(a : ℂ),v⟫_ℝ = 0) (hb : ⟪(b : ℂ),v⟫_ℝ = 0) :
    a * b⁻¹ ∈ ({1, -1} : Set Circle) := by
  rw [Complex.inner, Complex.mul_re] at ha hb
  simp only [Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at ha hb
  have hi : (a : ℂ).im * (b : ℂ).re - (a : ℂ).re * (b : ℂ).im = 0 := by
    by_cases hr : v.re = 0
    · have hv' : v.im ≠ 0 := fun hz => hv (Complex.ext hr hz)
      have hz₁ : (a : ℂ).im = 0 := by
        simp only [hr, zero_mul, zero_add] at ha
        exact (mul_eq_zero.mp ha).resolve_left hv'
      have hz₂ : (b : ℂ).im = 0 := by
        simp only [hr, zero_mul, zero_add] at hb
        exact (mul_eq_zero.mp hb).resolve_left hv'
      simp [hz₁,hz₂]
    · have hh : v.re * ((a : ℂ).im * (b : ℂ).re - (a : ℂ).re * (b : ℂ).im) = 0 := by
        linear_combination (a : ℂ).im * hb - (b : ℂ).im * ha
      exact (mul_eq_zero.mp hh).resolve_left hr
  let c := a * b⁻¹
  have hc : (c : ℂ).im = 0 := by
    change ((a : ℂ) * ((b⁻¹ : Circle) : ℂ)).im = 0
    rw [Circle.coe_inv_eq_conj, Complex.mul_im]
    simpa only [Complex.conj_re, Complex.conj_im, mul_neg, add_comm, sub_eq_add_neg] using hi
  have hco : (c : ℂ) = ((c : ℂ).re : ℂ) := Complex.ext (by simp) (by simpa using hc)
  have hnorm := Circle.norm_coe c
  rw [hco, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases abs_eq_abs.mp (hnorm.trans (abs_one).symm) with h | h
  · exact Or.inl (Subtype.ext (by
      change (c : ℂ) = 1
      simpa [h] using hco))
  · exact Or.inr (by
      simp only [Set.mem_singleton_iff]
      exact Subtype.ext (by
        change (c : ℂ) = -1
        simpa [h] using hco))

/-- Any two continuous unit normals to the same nonzero tangent
trace give the same winding. Their relative sign is constant on a circle. -/
theorem circleWinding_eq_of_common_normal_line {z w : Circle}
    (γ : Path z z) (η : Path w w) (v : I → ℂ) (hv : ∀ t, v t ≠ 0)
    (hγ : ∀ t, ⟪(γ t : ℂ),v t⟫_ℝ = 0) (hη : ∀ t, ⟪(η t : ℂ),v t⟫_ℝ = 0) :
    circleWinding γ = circleWinding η := by
  let ρ := γ.mul (η.map continuous_inv)
  have hm : MapsTo ρ univ ({1,-1} : Set Circle) := fun t _ =>
    unit_orthogonal_div_mem_signs (γ t) (η t) (v t) (hv t) (hγ t) (hη t)
  have hd : IsDiscrete ({1,-1} : Set Circle) := ((Set.finite_singleton (-1 : Circle)).insert 1).isDiscrete
  have hρ : ∀ t, ρ t = ρ 0 := fun t =>
    (isPreconnected_univ (α := I)).constant_of_mapsTo hd
      ρ.continuous.continuousOn hm (mem_univ t) (mem_univ _)
  have hz : circleWinding ρ = 0 :=
    (circleWinding_eq_of_values ρ (Path.refl (ρ 0)) (fun t => hρ t)).trans (circleWinding_refl _)
  change circleWinding (γ.mul (η.map continuous_inv)) = 0 at hz
  rw [circleWinding_mul, circleWinding_inv] at hz
  omega

end PLaplaceGenus

#print axioms PLaplaceGenus.circleWinding_eq_of_common_normal_line
