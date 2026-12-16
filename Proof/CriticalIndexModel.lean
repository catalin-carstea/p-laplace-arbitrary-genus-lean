import Proof.BoundaryWinding
import Proof.CircleWindingAlgebra
import Proof.SurfaceIndexComposition

open unitInterval
namespace PLaplaceGenus

/-- The unit-circle loop that turns an integer number of times. -/
noncomputable def circleTurn (m : ℤ) : Path (1 : Circle) 1 :=
  ⟨⟨fun t => Circle.exp ((m : ℝ) * (2 * Real.pi) * (t : ℝ)),
    Circle.exp.continuous.comp (by fun_prop)⟩,
    by simp, by change Circle.exp ((m : ℝ) * (2 * Real.pi) * 1) = 1; rw [mul_one, Circle.exp_int_mul_two_pi]⟩

theorem circleWinding_turn (m : ℤ) : circleWinding (circleTurn m) = m := by
  let F : C(I, ℝ) := ⟨fun t => (m : ℝ) * (2 * Real.pi) * (t : ℝ), by fun_prop⟩
  have hf : Circle.exp ∘ F = circleTurn m := rfl
  have hw := circleWinding_eq_increment (circleTurn m) F hf
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  rw [hw]
  change ((m : ℝ) * (2 * Real.pi) * 1 - (m : ℝ) * (2 * Real.pi) * 0) / (2 * Real.pi) = _
  rw [mul_zero, mul_one, sub_zero, mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi) ≠ 0)]

private theorem complexCoordinates_ne_zero {z : ℂ} (hz : z ≠ 0) : (z.re, z.im) ≠ (0 : ℝ × ℝ) := by
  intro h
  apply hz
  exact Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Normalize a nonzero complex vector to the unit circle. -/
noncomputable def normalizeComplex (z : ℂ) (hz : z ≠ 0) : Circle :=
  normalizePlane (z.re, z.im) (complexCoordinates_ne_zero hz)

@[simp] theorem coe_normalizeComplex (z : ℂ) (hz : z ≠ 0) :
    (normalizeComplex z hz : ℂ) = z / (‖z‖ : ℂ) := by
  change Complex.mk z.re z.im / (‖Complex.mk z.re z.im‖ : ℂ) = _
  rfl

theorem continuous_normalizeComplex {X : Type*} [TopologicalSpace X] (f : X → ℂ)
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) : Continuous (fun x => normalizeComplex (f x) (hn x)) :=
  continuous_normalizePlane _ ((Complex.continuous_re.comp hf).prodMk (Complex.continuous_im.comp hf)) _

/-- A nonvanishing continuous plane loop represented on the unit circle. -/
noncomputable def normalizedComplexLoop (f : C(I, ℂ)) (hf : f 0 = f 1) (hn : ∀ t, f t ≠ 0) :
    Path (normalizeComplex (f 0) (hn 0)) (normalizeComplex (f 0) (hn 0)) :=
  ⟨⟨fun t => normalizeComplex (f t) (hn t), continuous_normalizeComplex f f.continuous hn⟩,
    rfl, Subtype.ext (by simp only [coe_normalizeComplex, hf])⟩

/-- A uniform error smaller than the reference radius preserves the winding
about zero. In particular, it identifies the local index of a nonzero
leading complex power on a sufficiently small circle. -/
theorem winding_complex_loop_of_approximating_turn
    {r : ℝ} (hr : 0 < r) (a : Circle) (m : ℤ) (f : C(I, ℂ)) (hf : f 0 = f 1)
    (happrox : ∀ t, ‖f t - (r : ℂ) * ((Path.refl a).mul (circleTurn m) t : ℂ)‖ < r) :
    ∃ hn : ∀ t, f t ≠ 0, circleWinding (normalizedComplexLoop f hf hn) = m := by
  let γ := (Path.refl a).mul (circleTurn m)
  let g (t : I) := (r : ℂ) * (γ t : ℂ)
  have hg : Continuous g := continuous_const.mul (continuous_subtype_val.comp γ.continuous)
  have hgn (t : I) : ‖g t‖ = r := by
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
  have hperiod : g 0 = g 1 := by simp only [g, γ.source, γ.target]
  let v (st : I × I) := g st.2 + (st.1 : ℝ) • (f st.2 - g st.2)
  have hv : Continuous v := by
    dsimp only [v]
    exact (hg.comp continuous_snd).add (continuous_subtype_val.comp continuous_fst |>.smul
      ((f.continuous.sub hg).comp continuous_snd))
  have hv0 (st : I × I) : v st ≠ 0 := by
    intro h
    have heq : g st.2 = -((st.1 : ℝ) • (f st.2 - g st.2)) := eq_neg_of_add_eq_zero_left h
    have hle : ‖g st.2‖ ≤ ‖f st.2 - g st.2‖ := by
      calc
        ‖g st.2‖ = (st.1 : ℝ) * ‖f st.2 - g st.2‖ := by
          simpa only [norm_neg, norm_smul, Real.norm_of_nonneg st.1.2.1] using congrArg norm heq
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg (f st.2 - g st.2)) st.1.2.2
    exact (lt_irrefl r) ((hgn st.2).symm.trans_lt (hle.trans_lt (happrox st.2)))
  have h1 (t : I) : v (1, t) = f t := by simp [v]
  have hn (t : I) : f t ≠ 0 := h1 t ▸ hv0 (1, t)
  let η := normalizedComplexLoop f hf hn
  let H : C(I × I, Circle) := ⟨fun st => normalizeComplex (v st) (hv0 st), continuous_normalizeComplex v hv hv0⟩
  have hH0 (t : I) : H (0,t) = γ t := by
    apply Subtype.ext
    change (normalizeComplex (v (0,t)) (hv0 (0,t)) : ℂ) = _
    have h0 : v (0,t) = g t := by simp [v]
    rw [coe_normalizeComplex, h0, hgn]
    exact mul_div_cancel_left₀ (γ t : ℂ) (by exact_mod_cast hr.ne')
  have hH1 (t : I) : H (1,t) = η t := by
    apply Subtype.ext
    change (normalizeComplex (v (1,t)) (hv0 (1,t)) : ℂ) = (normalizeComplex (f t) (hn t) : ℂ)
    simp only [coe_normalizeComplex, h1]
  have hHper (s : I) : H (s,0) = H (s,1) := by
    apply Subtype.ext
    change (normalizeComplex (v (s,0)) (hv0 (s,0)) : ℂ) =
      (normalizeComplex (v (s,1)) (hv0 (s,1)) : ℂ)
    have heq : v (s,0) = v (s,1) := by simp only [v, hf, hperiod]
    simp only [coe_normalizeComplex, heq]
  refine ⟨hn, (circleWinding_free_homotopy γ η H hH0 hH1 hHper).symm.trans ?_⟩
  simp [γ, circleWinding_mul, circleWinding_refl, circleWinding_turn]

theorem circleWinding_eq_of_pointwise_eq {z w : Circle}
    (γ : Path z z) (η : Path w w) (h : ∀ t, γ t = η t) : circleWinding γ = circleWinding η := by
  have hγ := circleLift_spec γ
  have hη : Circle.exp ∘ circleLift γ = η := funext fun t => (congrFun hγ t).trans (h t)
  exact (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
    ((circleWinding_eq_increment γ _ hγ).trans (circleWinding_eq_increment η _ hη).symm)

theorem normalizeComplex_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    normalizeComplex (z * w) (mul_ne_zero hz hw) = normalizeComplex z hz * normalizeComplex w hw := by
  apply Subtype.ext
  rw [Circle.coe_mul, coe_normalizeComplex, coe_normalizeComplex, coe_normalizeComplex, norm_mul,
    Complex.ofReal_mul, div_mul_div_comm]

private theorem normalizeComplex_exp (z : ℂ) :
    normalizeComplex (Complex.exp z) (Complex.exp_ne_zero z) = Circle.exp z.im := by
  apply Subtype.ext
  rw [coe_normalizeComplex, Complex.norm_exp, Circle.coe_exp, Complex.ofReal_exp]
  have heq : Complex.exp z = Complex.exp z.re * Complex.exp ((z.im : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, Complex.re_add_im]
  rw [heq, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- A closed continuous logarithm contributes zero winding. -/
theorem winding_exp_of_closed_logarithm (η : C(I, ℂ)) (hη : η 0 = η 1) :
    circleWinding (normalizedComplexLoop
      ⟨fun t => Complex.exp (η t), Complex.continuous_exp.comp η.continuous⟩
      (congrArg Complex.exp hη) (fun t => Complex.exp_ne_zero (η t))) = 0 := by
  let g : C(I, ℝ) := ⟨fun t => (η t).im, Complex.continuous_im.comp η.continuous⟩
  let γ := normalizedComplexLoop
    ⟨fun t => Complex.exp (η t), Complex.continuous_exp.comp η.continuous⟩
    (congrArg Complex.exp hη) (fun t => Complex.exp_ne_zero (η t))
  have hf : Circle.exp ∘ g = γ := funext fun t => (normalizeComplex_exp (η t)).symm
  have heq : g 0 = g 1 := congrArg Complex.im hη
  apply (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℝ))
  rw [circleWinding_eq_increment γ g hf, heq, sub_self, zero_div, Int.cast_zero]

/-- For a factored complex derivative, the logarithmic factor has zero
degree and taking the conjugate direction reverses the index. -/
theorem winding_conjugate_of_logarithmic_factor (η f : C(I, ℂ))
    (hη : η 0 = η 1) (hf : f 0 = f 1) (hf0 : ∀ t, f t ≠ 0) :
    let g : C(I, ℂ) := ⟨fun t => Complex.exp (η t) * f t,
      (Complex.continuous_exp.comp η.continuous).mul f.continuous⟩
    let hg : g 0 = g 1 := by change Complex.exp (η 0) * f 0 = _; rw [hη, hf]; rfl
    let hzero : ∀ t, g t ≠ 0 := fun t => mul_ne_zero (Complex.exp_ne_zero (η t)) (hf0 t)
    circleWinding ((normalizedComplexLoop g hg hzero).map continuous_inv) =
      -circleWinding (normalizedComplexLoop f hf hf0) := by
  intro g hg hzero
  let γ := normalizedComplexLoop
    ⟨fun t => Complex.exp (η t), Complex.continuous_exp.comp η.continuous⟩
    (congrArg Complex.exp hη) (fun t => Complex.exp_ne_zero (η t))
  let δ := normalizedComplexLoop f hf hf0
  have hval (t : I) : normalizedComplexLoop g hg hzero t = (γ.mul δ) t := by
    exact normalizeComplex_mul (Complex.exp_ne_zero (η t)) (hf0 t)
  change circleWinding ((normalizedComplexLoop g hg hzero).map continuous_inv) = -circleWinding δ
  rw [circleWinding_inv, circleWinding_eq_of_pointwise_eq _ _ hval, circleWinding_mul,
    show circleWinding γ = 0 from winding_exp_of_closed_logarithm η hη, zero_add]

#print axioms winding_conjugate_of_logarithmic_factor
#print axioms circleWinding_turn
#print axioms winding_complex_loop_of_approximating_turn
end PLaplaceGenus
