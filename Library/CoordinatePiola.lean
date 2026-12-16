import WeakGradientCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section

open Filter Function Matrix
open scoped ContDiff Matrix Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "basis" => EuclideanSpace.basisFun (Fin 2) ℝ
private def jacobian (φ : E → E) (x : E) := euclideanJacobian (fderiv ℝ φ x)

private def coordPartial (j : Fin 2) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (basis j)

/-- Divergence in the two Euclidean chart coordinates. -/
def coordinateDivergence (V : E → E) (x : E) : ℝ :=
  coordPartial 0 (fun y => V y 0) x + coordPartial 1 (fun y => V y 1) x

theorem coordinateDivergence_eq_sum (V : E → E) (x : E) :
    coordinateDivergence V x =
      ∑ i : Fin 2, fderiv ℝ (fun y => V y i) x (basis i) := by
  rw [Fin.sum_univ_two]
  rfl

private def entry (i j : Fin 2) (φ : E → E) (x : E) : ℝ :=
  (fderiv ℝ φ x (basis j)) i

private theorem jacobian_entry (A : E →L[ℝ] E) (i j : Fin 2) :
    euclideanJacobian A i j = (A (basis j)) i := by
  rw [euclideanJacobian, LinearMap.toMatrix_apply]
  rfl

private theorem jacobian_apply (φ : E → E) (x : E) (i j : Fin 2) :
    jacobian φ x i j = entry i j φ x := jacobian_entry _ _ _

private theorem partial_mul (j : Fin 2) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial j (f * g) x = coordPartial j f x * g x + f x * coordPartial j g x := by
  unfold coordPartial
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

private theorem partial_sub (j : Fin 2) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial j (f - g) x = coordPartial j f x - coordPartial j g x := by
  unfold coordPartial
  rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]
  rfl

private theorem basis_expand (v : E) : v = v 0 • basis 0 + v 1 • basis 1 := by
  have h := (basis).sum_repr v
  rw [Fin.sum_univ_two] at h
  exact h.symm

private theorem partial_comp (j : Fin 2) {f : E → ℝ} {φ : E → E} {x : E}
    (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    coordPartial j (f ∘ φ) x =
      coordPartial 0 f (φ x) * entry 0 j φ x + coordPartial 1 f (φ x) * entry 1 j φ x := by
  unfold coordPartial entry
  rw [(hf.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  have hv := congrArg (fun v => fderiv ℝ f (φ x) v)
    (basis_expand (fderiv ℝ φ x (basis j)))
  simpa only [map_add, map_smul, smul_eq_mul, mul_comm] using hv

private theorem entry_hasFDerivAt (i j : Fin 2) {φ : E → E} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    HasFDerivAt (entry i j φ)
      ((EuclideanSpace.proj i).comp ((ContinuousLinearMap.apply ℝ E (basis j)).comp
        (fderiv ℝ (fderiv ℝ φ) x))) x :=
  ((EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ E (basis j))).hasFDerivAt.comp x
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt

private theorem partial_entry_swap (i j k : Fin 2) {φ : E → E} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    coordPartial k (entry i j φ) x = coordPartial j (entry i k φ) x := by
  unfold coordPartial
  rw [(entry_hasFDerivAt i j hφ).fderiv, (entry_hasFDerivAt i k hφ).fderiv]
  have h := hφ.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  exact congrArg (fun v : E => v i) (h.eq (basis k) (basis j))

/-- The pullback form of the 2D Piola identity. Mixed derivatives of the chart
cancel in the divergence of the adjugate-weighted vector density. -/
theorem coordinateDivergence_piola_pullback
    {φ V W : E → E} {x : E} (hφ : ContDiffAt ℝ 2 φ x)
    (hW : DifferentiableAt ℝ W (φ x))
    (hV : ∀ᶠ y in 𝓝 x, WithLp.ofLp (V y) = (jacobian φ y).adjugate *ᵥ WithLp.ofLp (W (φ y))) :
    coordinateDivergence V x = (jacobian φ x).det * coordinateDivergence W (φ x) := by
  let w (i : Fin 2) (y : E) : ℝ := W y i
  have hw (i : Fin 2) : DifferentiableAt ℝ (w i) (φ x) := by
    change DifferentiableAt ℝ (⇑(EuclideanSpace.proj i : E →L[ℝ] ℝ) ∘ W) (φ x)
    exact (EuclideanSpace.proj i : E →L[ℝ] ℝ).differentiableAt.comp _ hW
  have hd := hφ.differentiableAt (by norm_num)
  have hwe (i : Fin 2) : DifferentiableAt ℝ (w i ∘ φ) x := (hw i).comp x hd
  have he (i j : Fin 2) : DifferentiableAt ℝ (entry i j φ) x :=
    (entry_hasFDerivAt i j hφ).differentiableAt
  have h₀ : (fun y => V y 0) =ᶠ[𝓝 x]
      (entry 1 1 φ * (w 0 ∘ φ) - entry 0 1 φ * (w 1 ∘ φ)) := by
    filter_upwards [hV] with y hy
    have h := congrFun hy 0
    simpa [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      jacobian, jacobian_entry, entry, w, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, sub_eq_add_neg, neg_mul] using h
  have h₁ : (fun y => V y 1) =ᶠ[𝓝 x]
      (entry 0 0 φ * (w 1 ∘ φ) - entry 1 0 φ * (w 0 ∘ φ)) := by
    filter_upwards [hV] with y hy
    have h := congrFun hy 1
    simpa [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      jacobian, jacobian_entry, entry, w, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, sub_eq_add_neg, neg_mul, add_comm] using h
  have h₀d := congrArg (fun L : E →L[ℝ] ℝ => L (basis 0)) h₀.fderiv_eq
  have h₁d := congrArg (fun L : E →L[ℝ] ℝ => L (basis 1)) h₁.fderiv_eq
  change coordPartial 0 (fun y => V y 0) x = coordPartial 0
    (entry 1 1 φ * (w 0 ∘ φ) - entry 0 1 φ * (w 1 ∘ φ)) x at h₀d
  change coordPartial 1 (fun y => V y 1) x = coordPartial 1
    (entry 0 0 φ * (w 1 ∘ φ) - entry 1 0 φ * (w 0 ∘ φ)) x at h₁d
  change coordPartial 0 (fun y => V y 0) x + coordPartial 1 (fun y => V y 1) x =
    (jacobian φ x).det * (coordPartial 0 (w 0) (φ x) + coordPartial 1 (w 1) (φ x))
  rw [h₀d, h₁d]
  rw [partial_sub _ ((he 1 1).mul (hwe 0)) ((he 0 1).mul (hwe 1)),
    partial_sub _ ((he 0 0).mul (hwe 1)) ((he 1 0).mul (hwe 0))]
  rw [partial_mul _ (he 1 1) (hwe 0), partial_mul _ (he 0 1) (hwe 1),
    partial_mul _ (he 0 0) (hwe 1), partial_mul _ (he 1 0) (hwe 0)]
  rw [partial_comp _ (hw 0) hd, partial_comp _ (hw 1) hd,
    partial_comp _ (hw 1) hd, partial_comp _ (hw 0) hd]
  rw [partial_entry_swap 1 1 0 hφ, partial_entry_swap 0 1 0 hφ,
    Matrix.det_fin_two, jacobian_apply, jacobian_apply, jacobian_apply, jacobian_apply]
  ring

private theorem jacobian_det_continuousAt {φ : E → E} {x : E} (hφ : ContDiffAt ℝ 2 φ x) :
    ContinuousAt (fun y => (jacobian φ y).det) x := by
  have he (i j : Fin 2) : ContinuousAt (entry i j φ) x :=
    (entry_hasFDerivAt i j hφ).continuousAt
  simp only [Matrix.det_fin_two, jacobian_apply]
  change ContinuousAt (entry 0 0 φ * entry 1 1 φ - entry 0 1 φ * entry 1 0 φ) x
  exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))

/-- A positive-Jacobian coordinate change divides the divergence of a vector
density by the same Jacobian as it divides the volume density. -/
theorem coordinateDivergence_piola
    {φ V W : E → E} {x : E} (hφ : ContDiffAt ℝ 2 φ x)
    (hW : DifferentiableAt ℝ W (φ x))
    (hdet : 0 < (euclideanJacobian (fderiv ℝ φ x)).det)
    (hV : ∀ᶠ y in 𝓝 x, WithLp.ofLp (W (φ y)) =
      (euclideanJacobian (fderiv ℝ φ y)).det⁻¹ •
        (euclideanJacobian (fderiv ℝ φ y) *ᵥ WithLp.ofLp (V y))) :
    coordinateDivergence W (φ x) =
      (euclideanJacobian (fderiv ℝ φ x)).det⁻¹ * coordinateDivergence V x := by
  have hj : ∀ᶠ y in 𝓝 x, 0 < (jacobian φ y).det :=
    (jacobian_det_continuousAt hφ).eventually (eventually_gt_nhds hdet)
  have h' : ∀ᶠ y in 𝓝 x, WithLp.ofLp (V y) = (jacobian φ y).adjugate *ᵥ WithLp.ofLp (W (φ y)) := by
    filter_upwards [hV, hj] with y hy hpos
    change WithLp.ofLp (W (φ y)) =
      (jacobian φ y).det⁻¹ • (jacobian φ y *ᵥ WithLp.ofLp (V y)) at hy
    rw [hy, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [coordinateDivergence_piola_pullback hφ hW h']
  change _ = (jacobian φ x).det⁻¹ * ((jacobian φ x).det * _)
  have hne : (jacobian φ x).det ≠ 0 := hdet.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Dividing by the reference volume density turns the coordinate divergence
of the vector density into the same scalar in the two charts. -/
theorem normalized_coordinateDivergence_piola
    {φ V W : E → E} {x : E} (hφ : ContDiffAt ℝ 2 φ x)
    (hW : DifferentiableAt ℝ W (φ x))
    (hdet : 0 < (euclideanJacobian (fderiv ℝ φ x)).det)
    (hV : ∀ᶠ y in 𝓝 x, WithLp.ofLp (W (φ y)) =
      (euclideanJacobian (fderiv ℝ φ y)).det⁻¹ •
        (euclideanJacobian (fderiv ℝ φ y) *ᵥ WithLp.ofLp (V y)))
    {ρ ρ' : ℝ} (hρ : ρ ≠ 0)
    (hρchange : ρ' = (euclideanJacobian (fderiv ℝ φ x)).det⁻¹ * ρ) :
    coordinateDivergence W (φ x) / ρ' = coordinateDivergence V x / ρ := by
  rw [coordinateDivergence_piola hφ hW hdet hV, hρchange]
  field_simp [hdet.ne', hρ]

end PLaplaceGenus

#print axioms PLaplaceGenus.coordinateDivergence_piola_pullback

#print axioms PLaplaceGenus.coordinateDivergence_piola
#print axioms PLaplaceGenus.normalized_coordinateDivergence_piola
