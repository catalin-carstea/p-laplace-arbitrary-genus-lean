import Proof.BoundaryWinding
noncomputable section
open unitInterval
namespace PLaplaceGenus

/-- Pointwise equal loops have the same winding even if their based-path
presentations use different basepoint terms. -/
theorem circleWinding_eq_of_values {z z' : Circle} (γ : Path z z) (η : Path z' z')
    (h : ∀ t : I, γ t = η t) : circleWinding γ = circleWinding η := by
  have hl : Circle.exp ∘ circleLift η = γ := by
    funext t
    exact (congrFun (circleLift_spec η) t).trans (h t).symm
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  rw [circleWinding_eq_increment γ (circleLift η) hl, circleWinding_eq_increment η (circleLift η) (circleLift_spec η)]

/-- The boundary sign homotopy applies to any actual normalized loop readings,
not only to the particular based paths used to construct the homotopy. -/
theorem boundary_sign_winding_eq_of_readings (a b d : C(I, ℝ))
    (ha : a 0 = a 1) (hb : b 0 = b 1) (hd : d 0 = d 1)
    (hsign : ∀ t, d t ≠ 0 ∨ 0 < a t * b t)
    {z z' : Circle} (γ : Path z z) (η : Path z' z')
    (hγ : ∀ t, (γ t : ℂ) = (Complex.mk (a t) (d t)) / ‖Complex.mk (a t) (d t)‖)
    (hη : ∀ t, (η t : ℂ) = (Complex.mk (b t) (d t)) / ‖Complex.mk (b t) (d t)‖) :
    circleWinding γ = circleWinding η := by
  obtain ⟨_, _, γ', η', hγ', hη', hwind⟩ := boundary_sign_winding_eq a b d ha hb hd hsign
  have h1 : circleWinding γ = circleWinding γ' := circleWinding_eq_of_values γ γ' (fun t => by
    apply Subtype.ext
    exact (hγ t).trans (hγ' t).symm)
  have h2 : circleWinding η = circleWinding η' := circleWinding_eq_of_values η η' (fun t => by
    apply Subtype.ext
    exact (hη t).trans (hη' t).symm)
  exact h1.trans (hwind.trans h2.symm)

#print axioms circleWinding_eq_of_values
#print axioms boundary_sign_winding_eq_of_readings
end PLaplaceGenus
