import Proof.CriticalIndexModel

open Filter Function Set unitInterval Complex
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- Winding of a closed continuous complex curve avoiding zero. -/
def complexLoopWinding (f : C(I, ℂ)) (hf : f 0 = f 1) (hf₀ : ∀ t, f t ≠ 0) : ℤ :=
  circleWinding (normalizedComplexLoop f hf hf₀)

theorem complexLoopWinding_eq_of_eq {f g : C(I, ℂ)} (hf : f 0 = f 1) (hg : g 0 = g 1)
    (hf₀ : ∀ t, f t ≠ 0) (hg₀ : ∀ t, g t ≠ 0) (he : ∀ t, f t = g t) :
    complexLoopWinding f hf hf₀ = complexLoopWinding g hg hg₀ := by
  have h : f = g := ContinuousMap.ext he
  subst g
  rfl

theorem complexLoopWinding_mul (f g : C(I, ℂ)) (hf : f 0 = f 1) (hg : g 0 = g 1)
    (hf₀ : ∀ t, f t ≠ 0) (hg₀ : ∀ t, g t ≠ 0) :
    complexLoopWinding (f * g) (by simp only [ContinuousMap.mul_apply, hf, hg])
      (fun t => mul_ne_zero (hf₀ t) (hg₀ t)) =
      complexLoopWinding f hf hf₀ + complexLoopWinding g hg hg₀ := by
  unfold complexLoopWinding
  rw [← circleWinding_mul]
  exact circleWinding_eq_of_pointwise_eq _ _ fun t => normalizeComplex_mul (hf₀ t) (hg₀ t)

private theorem winding_const_loop {z : ℂ} (hz : z ≠ 0) :
    complexLoopWinding (ContinuousMap.const I z) rfl (fun _ => hz) = 0 := by
  unfold complexLoopWinding
  rw [← circleWinding_refl (normalizeComplex z hz)]
  exact circleWinding_eq_of_pointwise_eq _ _ fun _ => rfl

theorem complexLoopWinding_pow (f : C(I, ℂ)) (hf : f 0 = f 1) (hf₀ : ∀ t, f t ≠ 0) (n : ℕ) :
    complexLoopWinding (f ^ n) (by simp only [ContinuousMap.pow_apply, hf])
      (fun t => pow_ne_zero n (hf₀ t)) = (n : ℤ) * complexLoopWinding f hf hf₀ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    refine (complexLoopWinding_eq_of_eq _ rfl _ (fun _ => one_ne_zero) (fun t => ?_)).trans
      (winding_const_loop one_ne_zero)
    simp
  | succ n ih =>
    have h := complexLoopWinding_mul (f ^ n) f
      (by simp only [ContinuousMap.pow_apply, hf]) hf (fun t => pow_ne_zero n (hf₀ t)) hf₀
    rw [ih] at h
    rw [Nat.cast_succ, add_mul, one_mul]
    refine (complexLoopWinding_eq_of_eq _ _ _ _ (fun t => ?_)).trans h
    simp only [ContinuousMap.pow_apply, ContinuousMap.mul_apply, pow_succ]

/-- Pointwise complex conjugation of a closed complex curve. -/
def conjugateComplexLoop (f : C(I, ℂ)) : C(I, ℂ) :=
  ⟨fun t => conj (f t), Complex.continuous_conj.comp f.continuous⟩

theorem complexLoopWinding_conjugate (f : C(I, ℂ)) (hf : f 0 = f 1) (hf₀ : ∀ t, f t ≠ 0) :
    complexLoopWinding (conjugateComplexLoop f) (congrArg conj hf)
      (fun t => (map_ne_zero_iff _ (starRingEnd ℂ).injective).2 (hf₀ t)) = -complexLoopWinding f hf hf₀ := by
  unfold complexLoopWinding
  rw [← circleWinding_inv]
  refine circleWinding_eq_of_pointwise_eq _ _ fun t => Subtype.ext ?_
  change (normalizeComplex (conj (f t)) ((map_ne_zero_iff _ (starRingEnd ℂ).injective).2 (hf₀ t)) : ℂ) = ((normalizeComplex (f t) (hf₀ t))⁻¹ : Circle)
  rw [Circle.coe_inv_eq_conj, coe_normalizeComplex, coe_normalizeComplex, Complex.norm_conj,
    map_div₀, Complex.conj_ofReal]

/-- A loop contained in the open ball about a nonzero constant whose
radius is the modulus of that constant has zero winding. -/
theorem complexLoopWinding_eq_zero_of_close_to_const (f : C(I, ℂ)) (hf : f 0 = f 1)
    {a : ℂ} (ha : a ≠ 0) (h : ∀ t, ‖f t - a‖ < ‖a‖) :
    ∃ hf₀ : ∀ t, f t ≠ 0, complexLoopWinding f hf hf₀ = 0 := by
  apply winding_complex_loop_of_approximating_turn (norm_pos_iff.mpr ha) (normalizeComplex a ha) 0 f hf
  intro t
  have hzero : circleTurn 0 t = 1 := by simp [circleTurn]
  have he : (‖a‖ : ℂ) * ((Path.refl (normalizeComplex a ha)).mul (circleTurn 0) t : ℂ) = a := by
    rw [Path.mul_apply, Path.refl_apply, hzero, mul_one, coe_normalizeComplex, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr ha))]
  rw [he]
  exact h t

end PLaplaceGenus

#print axioms PLaplaceGenus.complexLoopWinding_mul
#print axioms PLaplaceGenus.complexLoopWinding_pow
#print axioms PLaplaceGenus.complexLoopWinding_conjugate
#print axioms PLaplaceGenus.complexLoopWinding_eq_zero_of_close_to_const
