import Proof.CircleWinding

open unitInterval
namespace PLaplaceGenus

/-- The lift increment of an oriented path on the circle, measured in
turns. Endpoints are allowed to differ. -/
noncomputable def circlePathIncrement {z w : Circle} (γ : Path z w) : ℝ :=
  (circleLift γ 1 - circleLift γ 0) / (2 * Real.pi)

theorem circlePathIncrement_eq_of_lift {z w : Circle} (γ : Path z w)
    (f : C(I, ℝ)) (hf : Circle.exp ∘ f = γ) :
    circlePathIncrement γ = (f 1 - f 0) / (2 * Real.pi) := by
  rw [circlePathIncrement, circleLift_increment_eq γ f hf]

theorem circlePathIncrement_loop {z : Circle} (γ : Path z z) :
    circlePathIncrement γ = (circleWinding γ : ℝ) :=
  (circleWinding_eq_increment γ (circleLift γ) (circleLift_spec γ)).symm

theorem circlePathIncrement_reverse {z w : Circle} (γ : Path z w) :
    circlePathIncrement γ.symm = -circlePathIncrement γ := by
  let f := circleLift γ
  let P : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  have hf : Circle.exp ∘ P.symm.toContinuousMap = γ.symm := by
    funext t
    exact congrFun (circleLift_spec γ) (unitInterval.symm t)
  rw [circlePathIncrement_eq_of_lift γ.symm P.symm.toContinuousMap hf]
  change (P.symm 1 - P.symm 0) / (2 * Real.pi) = -((f 1 - f 0) / (2 * Real.pi))
  rw [Path.target, Path.source]
  ring

theorem circlePathIncrement_trans {z w y : Circle} (γ : Path z w) (η : Path w y) :
    circlePathIncrement (γ.trans η) = circlePathIncrement γ + circlePathIncrement η := by
  let f := circleLift γ
  let g := circleLift η
  let d := f 1 - g 0
  have hd : Circle.exp d = 1 := by
    dsimp [d]
    have h₁ : Circle.exp (f 1) = w := (congrFun (circleLift_spec γ) 1).trans γ.target
    have h₂ : Circle.exp (g 0) = w := (congrFun (circleLift_spec η) 0).trans η.source
    rw [Circle.exp_sub, h₁, h₂]
    simp
  let P : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩
  let Q : Path (f 1) (g 1 + d) :=
    ⟨⟨fun t => g t + d, g.continuous.add continuous_const⟩, by dsimp [d]; ring, rfl⟩
  have hf : Circle.exp ∘ (P.trans Q).toContinuousMap = γ.trans η := by
    funext t
    change Circle.exp ((P.trans Q) t) = (γ.trans η) t
    simp only [Path.trans_apply]
    split_ifs
    · exact congrFun (circleLift_spec γ) _
    · change Circle.exp (g _ + d) = η _
      rw [Circle.exp_add, hd, mul_one]
      exact congrFun (circleLift_spec η) _
  rw [circlePathIncrement_eq_of_lift (γ.trans η) (P.trans Q).toContinuousMap hf]
  change ((P.trans Q) 1 - (P.trans Q) 0) / (2 * Real.pi) =
    (f 1 - f 0) / (2 * Real.pi) + (g 1 - g 0) / (2 * Real.pi)
  rw [Path.target, Path.source]
  dsimp [d]
  ring

theorem circleWinding_reverse {z : Circle} (γ : Path z z) :
    circleWinding γ.symm = - circleWinding γ := by
  have h := circlePathIncrement_reverse γ
  simp only [circlePathIncrement_loop] at h
  exact_mod_cast h

theorem circleWinding_trans {z : Circle} (γ η : Path z z) :
    circleWinding (γ.trans η) = circleWinding γ + circleWinding η := by
  have h := circlePathIncrement_trans γ η
  simp only [circlePathIncrement_loop] at h
  exact_mod_cast h

theorem circleWinding_homotopic {z : Circle} {γ η : Path z z} (h : γ.Homotopic η) :
    circleWinding γ = circleWinding η := by
  obtain ⟨H⟩ := h
  exact circleWinding_free_homotopy γ η H.toHomotopy.toContinuousMap
    (fun t => H.toHomotopy.apply_zero t) (fun t => H.toHomotopy.apply_one t)
    (fun s => (H.source s).trans (H.target s).symm)

/-- Pointwise multiplication adds winding numbers, even when the component
loops have different basepoints. -/
theorem circleWinding_mul {z w : Circle} (γ : Path z z) (η : Path w w) :
    circleWinding (γ.mul η) = circleWinding γ + circleWinding η := by
  let f := circleLift γ
  let g := circleLift η
  let F : C(I, ℝ) := ⟨fun t => f t + g t, f.continuous.add g.continuous⟩
  have hF : Circle.exp ∘ F = γ.mul η := by
    funext t
    change Circle.exp (f t + g t) = γ t * η t
    rw [Circle.exp_add, show Circle.exp (f t) = γ t from congrFun (circleLift_spec γ) t,
      show Circle.exp (g t) = η t from congrFun (circleLift_spec η) t]
  have h := circleWinding_eq_increment (γ.mul η) F hF
  have hγ := circleWinding_eq_increment γ f (circleLift_spec γ)
  have hη := circleWinding_eq_increment η g (circleLift_spec η)
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  simp only [Int.cast_add]
  rw [h, hγ, hη]
  change (f 1 + g 1 - (f 0 + g 0)) / (2 * Real.pi) =
    (f 1 - f 0) / (2 * Real.pi) + (g 1 - g 0) / (2 * Real.pi)
  ring

/-- Inversion, which is complex conjugation on the circle, negates winding. -/
theorem circleWinding_inv {z : Circle} (γ : Path z z) :
    circleWinding (γ.map continuous_inv) = -circleWinding γ := by
  let f := circleLift γ
  let F : C(I, ℝ) := ⟨fun t => -f t, f.continuous.neg⟩
  have hF : Circle.exp ∘ F = γ.map continuous_inv := by
    funext t
    change Circle.exp (-f t) = (γ t)⁻¹
    rw [Circle.exp_neg, show Circle.exp (f t) = γ t from congrFun (circleLift_spec γ) t]
  have h := circleWinding_eq_increment (γ.map continuous_inv) F hF
  have hγ := circleWinding_eq_increment γ f (circleLift_spec γ)
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  simp only [Int.cast_neg]
  rw [h, hγ]
  change (-f 1 - -f 0) / (2 * Real.pi) = -((f 1 - f 0) / (2 * Real.pi))
  ring

/-- Simultaneous reversal of the boundary parameter and conjugation of
the measured loop preserves its winding. -/
theorem circleWinding_reverse_inv {z : Circle} (γ : Path z z) :
    circleWinding (γ.symm.map continuous_inv) = circleWinding γ := by
  rw [circleWinding_inv, circleWinding_reverse, neg_neg]

#print axioms circleWinding_mul
#print axioms circleWinding_reverse_inv
#print axioms circleWinding_homotopic
#print axioms circleWinding_reverse
#print axioms circleWinding_trans
end PLaplaceGenus
