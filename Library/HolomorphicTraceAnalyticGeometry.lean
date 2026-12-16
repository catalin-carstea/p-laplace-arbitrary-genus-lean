import HolomorphicTraceAnalyticEquation

/-!
# Lemma 9, surface 2 analytic data: the neighbourhood of the strip rectangle

Distances in the chart plane along the normal direction, smooth transport of readings through
the inverse `ψ = chartComplexIso⁻¹ ∘ e⁻¹` of a smooth isothermal reading, and the choice of the
working open set `B` and of the rectangle height.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

theorem dist_eq_abs_of_coord_one_eq {q q' : E} (h : q 1 = q' 1) : dist q q' = |q 0 - q' 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, h, dist_self, Real.dist_eq]
  simp [Real.sqrt_sq_eq_abs]

theorem dist_stripToFace_face (x y : ℝ) :
    dist (stripToFace (x, y)) (stripToFace (x, 0)) = |y| := by
  rw [dist_eq_abs_of_coord_one_eq (by simp)]
  simp

theorem dist_face_of_coord (q : E) : dist q (stripToFace (-q 1, 0)) = |q 0| := by
  rw [dist_eq_abs_of_coord_one_eq (by simp)]
  simp

/-- The inverse of `stripToFace`. -/
def faceToStrip (q : E) : ℝ × ℝ := (-q 1, q 0)

@[simp] theorem stripToFace_faceToStrip (q : E) : stripToFace (faceToStrip q) = q := by
  ext i; fin_cases i <;> simp [faceToStrip]

@[simp] theorem faceToStrip_stripToFace (p : ℝ × ℝ) : faceToStrip (stripToFace p) = p := by
  simp [faceToStrip]

theorem contDiff_faceToStrip : ContDiff ℝ ∞ faceToStrip := by
  have h1 : ContDiff ℝ ∞ fun q : E => q 1 := (EuclideanSpace.proj (1 : Fin 2) : E →L[ℝ] ℝ).contDiff
  have h0 : ContDiff ℝ ∞ fun q : E => q 0 := (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).contDiff
  exact h1.neg.prodMk h0

/-- Continuity of the Jacobian determinant of a `C¹` complex coordinate. -/
theorem continuous_det_complexRealJacobian {e : ℂ → ℂ} (he : ContDiff ℝ 1 e) :
    Continuous fun q : E => (complexRealJacobian (fderiv ℝ e (chartComplexIso q))).det := by
  have hD : Continuous fun q : E => fderiv ℝ e (chartComplexIso q) :=
    (he.continuous_fderiv one_ne_zero).comp chartComplexIso.continuous
  have h1 : Continuous fun q : E => fderiv ℝ e (chartComplexIso q) 1 := hD.clm_apply continuous_const
  have hI : Continuous fun q : E => fderiv ℝ e (chartComplexIso q) I := hD.clm_apply continuous_const
  simp only [complexRealJacobian, det_fin_two_of]
  exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_im.comp hI)).sub
    ((Complex.continuous_re.comp hI).mul (Complex.continuous_im.comp h1))

/-- **Transport of readings.** A function `C^n` on an open `B` of the chart plane, where the
reading `e ∘ chartComplexIso` is `C^n` with invertible Jacobian, is `C^n` after `ψ` on the image
of `B`. -/
theorem contDiffOn_comp_psi {B : Set E} (hB : IsOpen B) {e : ℂ ≃ₜ ℂ} {n : WithTop ℕ∞}
    (he : Differentiable ℝ e) (heB : ContDiffOn ℝ n (fun y => e (chartComplexIso y)) B)
    (hdet : ∀ y ∈ B, (complexRealJacobian (fderiv ℝ e (chartComplexIso y))).det ≠ 0)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiffOn ℝ n f B) :
    ContDiffOn ℝ n (fun z => f (chartComplexIso.symm (e.symm z)))
      ((fun y => e (chartComplexIso y)) '' B) := by
  rintro _ ⟨x, hx, rfl⟩
  have h := contDiffAt_comp_conj_chart_symm hB he heB hdet hf hx
  have h2 : ContDiffAt ℝ n ((fun z => f (chartComplexIso.symm (e.symm (chartComplexIso z)))) ∘
      (chartComplexIso.symm : ℂ →L[ℝ] E)) (e (chartComplexIso x)) := by
    refine ContDiffAt.comp _ ?_ (chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] E).contDiff.contDiffAt
    exact h
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  exact Filter.Eventually.of_forall fun z => by simp

/-- The image of an open set under the reading is open. -/
theorem isOpen_image_reading (e : ℂ ≃ₜ ℂ) {B : Set E} (hB : IsOpen B) :
    IsOpen ((fun y => e (chartComplexIso y)) '' B) :=
  (chartComplexIso.toHomeomorph.trans e).isOpenMap B hB

end PLaplaceGenus

#print axioms PLaplaceGenus.dist_stripToFace_face
#print axioms PLaplaceGenus.dist_face_of_coord
#print axioms PLaplaceGenus.stripToFace_faceToStrip
#print axioms PLaplaceGenus.continuous_det_complexRealJacobian
#print axioms PLaplaceGenus.contDiffOn_comp_psi
#print axioms PLaplaceGenus.isOpen_image_reading
