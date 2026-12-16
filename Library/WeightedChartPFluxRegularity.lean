import WeightedChartGradientBeltrami
import Mathlib.Analysis.Calculus.ContDiff.WithLp

import Mathlib.Analysis.Matrix.Normed
open Matrix Set TopologicalSpace
open scoped ContDiff ENNReal Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

/-- The nonlinear planar flux of a smooth, noncritical gradient is C¹
on each open patch with C¹ positive definite coefficients. -/
theorem contDiffOn_pChartFlux_chartDifferential {p : ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A Ω) (hAp : ∀ x ∈ Ω, (A x).PosDef)
    {u : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hv : ∀ x ∈ Ω, chartDifferential u x ≠ 0) :
    ContDiffOn ℝ 1 (fun x => WithLp.toLp 2 (pChartFlux p (A x) (chartDifferential u x))) Ω := by
  let v := chartDifferential u
  let W := fun x => A x *ᵥ v x
  let Q := fun x => v x ⬝ᵥ W x
  have hvC (i : Fin 2) : ContDiffOn ℝ 1 (fun x => v x i) Ω :=
    (hu.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  have hAC (i j : Fin 2) : ContDiffOn ℝ 1 (fun x => A x i j) Ω :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hA i) j
  have hW (i : Fin 2) : ContDiffOn ℝ 1 (fun x => W x i) Ω := by
    simpa only [W, mulVec, dotProduct, Fin.sum_univ_two] using
      ((hAC i 0).mul (hvC 0)).add ((hAC i 1).mul (hvC 1))
  have hQ : ContDiffOn ℝ 1 Q Ω := by
    simpa only [Q, dotProduct, Fin.sum_univ_two] using
      ((hvC 0).mul (hW 0)).add ((hvC 1).mul (hW 1))
  have hpow : ContDiffOn ℝ 1 (fun x => Q x ^ ((p - 2) / 2)) Ω :=
    hQ.rpow_const_of_ne (fun x hx => ((hAp x hx).dotProduct_mulVec_pos (hv x hx)).ne')
  apply contDiffOn_piLp'
  intro i
  exact hpow.mul (hW i)

/-- A C¹ planar vector field has continuous coordinate divergence. -/
theorem continuousOn_coordinateDivergence_of_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω)
    {J : E → E} (hJ : ContDiffOn ℝ 1 J Ω) : ContinuousOn (coordinateDivergence J) Ω := by
  have h i : ContinuousOn (fun x => fderiv ℝ (fun y => J y i) x (e i)) Ω :=
    (((contDiffOn_piLp (2 : ℝ≥0∞)).mp hJ i).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  convert (h 0).add (h 1) using 1
  funext x
  rw [coordinateDivergence_eq_sum, Fin.sum_univ_two]
  rfl

/-- Positive chart weights and Riemannian matrices preserve their joint
regularity in the exact divergence-form normalization. -/
theorem contDiffOn_weightedPChartMatrix {p : ℝ} {Ω : Set E} {n : ℕ∞ω}
    {σ : E → ℝ} (hσ : ContDiffOn ℝ n σ Ω) (hσp : ∀ x ∈ Ω, 0 < σ x)
    {G : E → Mat₂} (hG : ContDiffOn ℝ n G Ω) (hGp : ∀ x ∈ Ω, (G x).PosDef) :
    ContDiffOn ℝ n (fun x => weightedPChartMatrix p (σ x) (G x)) Ω := by
  have hGentry i j : ContDiffOn ℝ n (fun x => G x i j) Ω :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hG i) j
  have hdet : ContDiffOn ℝ n (fun x => (G x).det) Ω := by
    simp only [det_fin_two]
    exact ((hGentry 0 0).mul (hGentry 1 1)).sub ((hGentry 0 1).mul (hGentry 1 0))
  have hdetp (x : E) (hx : x ∈ Ω) : 0 < (G x).det := (hGp x hx).det_pos
  have hsqrt : ContDiffOn ℝ n (fun x => Real.sqrt (G x).det) Ω := by
    simp only [Real.sqrt_eq_rpow]
    exact hdet.rpow_const_of_ne (fun x hx => (hdetp x hx).ne')
  have hpow : ContDiffOn ℝ n (fun x => (σ x * Real.sqrt (G x).det) ^ (2 / p)) Ω :=
    (hσ.mul hsqrt).rpow_const_of_ne (fun x hx => (mul_pos (hσp x hx) (Real.sqrt_pos.2 (hdetp x hx))).ne')
  have hadj : ContDiffOn ℝ n (fun x => (G x).adjugate) Ω := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
    exacts [hGentry 1 1, (hGentry 0 1).neg, (hGentry 1 0).neg, hGentry 0 0]
  have hInv : ContDiffOn ℝ n (fun x => (G x)⁻¹) Ω := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hdet.inv (fun x hx => (hdetp x hx).ne')).smul hadj
  exact hpow.smul hInv

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_pChartFlux_chartDifferential
#print axioms PLaplaceGenus.continuousOn_coordinateDivergence_of_contDiffOn

#print axioms PLaplaceGenus.contDiffOn_weightedPChartMatrix
