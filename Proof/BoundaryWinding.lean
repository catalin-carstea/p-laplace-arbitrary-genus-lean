import Proof.CircleWinding
import Proof.BoundarySign

open unitInterval
namespace PLaplaceGenus

/-- Normalize a nonzero planar vector to the unit circle. -/
noncomputable def normalizePlane (v : ℝ × ℝ) (hv : v ≠ 0) : Circle :=
  ⟨(Complex.mk v.1 v.2) / ‖Complex.mk v.1 v.2‖, by
    have hz : Complex.mk v.1 v.2 ≠ 0 := by
      intro h
      apply hv
      apply Prod.ext
      · simpa using congrArg Complex.re h
      · simpa using congrArg Complex.im h
    change (Complex.mk v.1 v.2) / (‖Complex.mk v.1 v.2‖ : ℂ) ∈ Metric.sphere 0 1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]⟩

theorem continuous_normalizePlane {X : Type*} [TopologicalSpace X] (f : X → ℝ × ℝ)
    (hf : Continuous f) (hn : ∀ x, f x ≠ 0) : Continuous (fun x => normalizePlane (f x) (hn x)) := by
  apply Continuous.subtype_mk
  have hc : Continuous (fun x => Complex.mk (f x).1 (f x).2) := by
    simp only [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp hf.fst).add ((Complex.continuous_ofReal.comp hf.snd).mul continuous_const)
  have hcn : ∀ x, Complex.mk (f x).1 (f x).2 ≠ 0 := by
    intro x h
    apply hn x
    apply Prod.ext
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.im h
  exact hc.div (Complex.continuous_ofReal.comp hc.norm) (fun x => by
    exact_mod_cast (norm_ne_zero_iff.mpr (hcn x)))

/-- The straight-line interpolation of two boundary normal components,
with common tangent and the sign condition from `boundary_homotopy_ne_zero`,
has equal winding at its two endpoints. -/
theorem boundary_sign_winding_eq (a b d : C(I, ℝ))
    (ha : a 0 = a 1) (hb : b 0 = b 1) (hd : d 0 = d 1)
    (hsign : ∀ t, d t ≠ 0 ∨ 0 < a t * b t) :
    ∃ (z z' : Circle) (γ : Path z z) (η : Path z' z'),
      (∀ t, (γ t : ℂ) = (Complex.mk (a t) (d t)) / ‖Complex.mk (a t) (d t)‖) ∧
      (∀ t, (η t : ℂ) = (Complex.mk (b t) (d t)) / ‖Complex.mk (b t) (d t)‖) ∧
      circleWinding γ = circleWinding η := by
  let V (st : I × I) : ℝ × ℝ := ((1 - (st.1 : ℝ)) * a st.2 + st.1 * b st.2, d st.2)
  have hV : Continuous V := by
    dsimp [V]
    fun_prop
  have hne (st : I × I) : V st ≠ 0 := by
    exact boundary_homotopy_ne_zero st.1.2.1 st.1.2.2 (hsign st.2)
  let H : C(I × I, Circle) := ⟨fun st => normalizePlane (V st) (hne st), continuous_normalizePlane V hV hne⟩
  have hperiod (s : I) : H (s, 0) = H (s, 1) := by
    change normalizePlane (V (s, 0)) (hne (s, 0)) = normalizePlane (V (s, 1)) (hne (s, 1))
    have h : V (s, 0) = V (s, 1) := by simp only [V, ha, hb, hd]
    apply Subtype.ext
    simp only [normalizePlane]
    rw [h]
  let γ : Path (H (0, 0)) (H (0, 0)) :=
    ⟨⟨fun t => H (0, t), H.continuous.comp (by fun_prop)⟩, rfl, hperiod 0 |>.symm⟩
  let η : Path (H (1, 0)) (H (1, 0)) :=
    ⟨⟨fun t => H (1, t), H.continuous.comp (by fun_prop)⟩, rfl, hperiod 1 |>.symm⟩
  have hwind : circleWinding γ = circleWinding η :=
    circleWinding_free_homotopy γ η H (fun _ => rfl) (fun _ => rfl) hperiod
  refine ⟨H (0, 0), H (1, 0), γ, η, ?_, ?_, hwind⟩
  · intro t
    change (normalizePlane (V (0, t)) (hne (0, t)) : ℂ) = _
    simp [normalizePlane, V]
  · intro t
    change (normalizePlane (V (1, t)) (hne (1, t)) : ℂ) = _
    simp [normalizePlane, V]

#print axioms boundary_sign_winding_eq
#print axioms normalizePlane
#print axioms continuous_normalizePlane
end PLaplaceGenus
