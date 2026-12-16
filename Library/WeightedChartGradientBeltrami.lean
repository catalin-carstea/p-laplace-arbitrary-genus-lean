import WeightedChartPFluxDerivative
import PlanarGradientBeltrami
import CoordinatePiola
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Matrix Complex
open scoped ContDiff ComplexConjugate BigOperators

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

def chartDifferential (u : E → ℝ) (x : E) : Covector :=
  fun i => fderiv ℝ u x (e i)

def chartHessian (u : E → ℝ) (x : E) : Mat₂ :=
  fun i j => fderiv ℝ (fderiv ℝ u) x (e j) (e i)

/-- The conjugated complex gradient in the positively ordered coordinate
disk, with no choice of complex branch. -/
def chartComplexGradient (u : E → ℝ) (x : E) : ℂ :=
  Complex.mk (chartDifferential u x 0) (-(chartDifferential u x 1))

def chartWirtingerZ (f : E → ℂ) (x : E) : ℂ :=
  (fderiv ℝ f x (e 0) - Complex.I * fderiv ℝ f x (e 1)) / 2

def chartWirtingerBarZ (f : E → ℂ) (x : E) : ℂ :=
  (fderiv ℝ f x (e 0) + Complex.I * fderiv ℝ f x (e 1)) / 2

private theorem chartHessian_symmetric {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    chartHessian u x 1 0 = chartHessian u x 0 1 :=
  hu.isSymmSndFDerivAt (by simp) (e 0) (e 1)

private theorem hasFDerivAt_chartDifferential_component {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) :
    HasFDerivAt (fun q => chartDifferential u q i)
      ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ u) x)) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x hd.hasFDerivAt

private theorem fderiv_chartComplexGradient_apply {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) :
    fderiv ℝ (chartComplexGradient u) x (e i) =
      Complex.mk (chartHessian u x 0 i) (- chartHessian u x 1 i) := by
  let P : E → ℝ × ℝ := fun q => (chartDifferential u q 0, -(chartDifferential u q 1))
  let dP := ((ContinuousLinearMap.apply ℝ ℝ (e 0)).comp (fderiv ℝ (fderiv ℝ u) x)).prod
    (- ((ContinuousLinearMap.apply ℝ ℝ (e 1)).comp (fderiv ℝ (fderiv ℝ u) x)))
  have hdP : HasFDerivAt P dP x :=
    (hasFDerivAt_chartDifferential_component hu 0).prodMk (hasFDerivAt_chartDifferential_component hu 1).neg
  have h := (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp x hdP).fderiv
  change fderiv ℝ (chartComplexGradient u) x = _ at h
  rw [h]
  rfl

private theorem chartWirtinger_chartComplexGradient {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    chartWirtingerZ (chartComplexGradient u) x = complexGradientZ (chartHessian u x) ∧
    chartWirtingerBarZ (chartComplexGradient u) x = complexGradientBarZ (chartHessian u x) := by
  have hs := chartHessian_symmetric hu
  constructor
  · unfold chartWirtingerZ complexGradientZ
    rw [fderiv_chartComplexGradient_apply hu, fderiv_chartComplexGradient_apply hu, hs]
    apply Complex.ext <;> simp ; ring
  · unfold chartWirtingerBarZ complexGradientBarZ
    rw [fderiv_chartComplexGradient_apply hu, fderiv_chartComplexGradient_apply hu, hs]
    apply Complex.ext <;> simp

/-- The scalar drift in the differentiated planar divergence equation. -/
def pChartScalarDrift (p : ℝ) (A : E → Mat₂) (u : E → ℝ) (x : E) : ℝ :=
  ∑ i, pChartDrift p (A x) (fderiv ℝ A x (e i)) (chartDifferential u x) i

private theorem hasDerivAt_coordinateLine (x : E) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => x + t • e i) (e i) 0 := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x

set_option maxHeartbeats 3300000 in
/-- Away from a critical point, the actual smooth planar weighted
p-Laplacian has the nondivergence Hessian equation with the exact
coefficient drift. -/
theorem pChartNondivergence_of_flux_divergence_zero {p : ℝ} (hp : 1 < p)
    {A : E → Mat₂} {u : E → ℝ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hAx : (A x).PosDef)
    (hu : ContDiffAt ℝ 2 u x) (hv : chartDifferential u x ≠ 0)
    (hF : ∀ i, DifferentiableAt ℝ (fun q => pChartFlux p (A q) (chartDifferential u q) i) x)
    (hdiv : coordinateDivergence (fun q => WithLp.toLp 2 (pChartFlux p (A q) (chartDifferential u q))) x = 0) :
    let B := pChartPrincipal p (A x) (chartDifferential u x)
    let H := chartHessian u x
    B 0 0 * H 0 0 + 2 * B 0 1 * H 0 1 + B 1 1 * H 1 1 + pChartScalarDrift p A u x = 0 := by
  intro B H
  let v := chartDifferential u
  let W := fun i : Fin 2 => fun j => H j i
  let F := fun q => pChartFlux p (A q) (v q)
  let q := v x ⬝ᵥ A x *ᵥ v x
  have hqp : 0 < q := hAx.dotProduct_mulVec_pos hv
  have hα : q ^ ((p - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos hqp _).ne'
  have hread (i : Fin 2) :
      fderiv ℝ (fun q => F q i) x (e i) =
        q ^ ((p - 2) / 2) * ((B *ᵥ W i) i + pChartDrift p (A x) (fderiv ℝ A x (e i)) (v x) i) := by
    let γ := fun t : ℝ => x + t • e i
    have hγ := hasDerivAt_coordinateLine x i
    have hγ₀ : γ 0 = x := by simp [γ]
    have hB (j k : Fin 2) : HasDerivAt (fun t => A (γ t) j k) (fderiv ℝ A x (e i) j k) 0 := by
      let l₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
      let l₂ : (Fin 2 → (Fin 2 → ℝ)) →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.proj j
      have h := ((l₁.comp l₂).hasFDerivAt.comp x hA.hasFDerivAt)
      exact h.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
    have hv' (j : Fin 2) : HasDerivAt (fun t => v (γ t) j) (W i j) 0 :=
      (hasFDerivAt_chartDifferential_component hu j).comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
    have hA' : (A (γ 0)).PosDef := hγ₀.symm ▸ hAx
    have hv₀ : v (γ 0) ≠ 0 := hγ₀.symm ▸ hv
    have hd := hasDerivAt_pChartFlux_component p hB hv' hA' hv₀ i
    rw [hγ₀] at hd
    have hcurr := (hF i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
    exact hcurr.unique hd
  have hD : ∑ i : Fin 2, fderiv ℝ (fun q => F q i) x (e i) = 0 := by
    rwa [coordinateDivergence_eq_sum] at hdiv
  simp_rw [hread, ← Finset.mul_sum] at hD
  have h := (mul_eq_zero.mp hD).resolve_left hα
  have hBsym : B 1 0 = B 0 1 := by
    have hpos : B.PosDef := pChartPrincipal_posDef hp hAx hv
    have hEq := congrArg (fun C : Mat₂ => C 0 1) hpos.isHermitian
    simpa only [conjTranspose_apply, star_trivial] using hEq
  have hHsym : H 1 0 = H 0 1 := chartHessian_symmetric hu
  unfold pChartScalarDrift
  simp only [Fin.sum_univ_two, mulVec, dotProduct, W, v, hBsym, hHsym] at h ⊢
  linarith

/-- The ordinary complex gradient of a C² noncritical planar solution
satisfies the explicit elliptic generalized Beltrami equation. -/
theorem weightedChart_complexGradientBeltrami_of_flux_divergence_zero {p : ℝ} (hp : 1 < p)
    {A : E → Mat₂} {u : E → ℝ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hAx : (A x).PosDef)
    (hu : ContDiffAt ℝ 2 u x) (hv : chartDifferential u x ≠ 0)
    (hF : ∀ i, DifferentiableAt ℝ (fun q => pChartFlux p (A q) (chartDifferential u q) i) x)
    (hdiv : coordinateDivergence (fun q => WithLp.toLp 2 (pChartFlux p (A q) (chartDifferential u q))) x = 0) :
    let B := pChartPrincipal p (A x) (chartDifferential u x)
    let μ := gradientBeltramiCoeff B
    let f := chartComplexGradient u
    ‖μ‖ + ‖conj μ‖ < 1 ∧
      chartWirtingerBarZ f x =
        μ * chartWirtingerZ f x + conj μ * conj (chartWirtingerZ f x) -
          ((pChartScalarDrift p A u x / (B 0 0 + B 1 1) : ℝ) : ℂ) := by
  intro B μ f
  have hB : B.PosDef := pChartPrincipal_posDef hp hAx hv
  refine ⟨norm_gradientBeltramiCoeff_add_norm_conj_lt_one hB, ?_⟩
  obtain ⟨hz, hbar⟩ := chartWirtinger_chartComplexGradient hu
  change chartWirtingerBarZ (chartComplexGradient u) x = _
  rw [hbar]
  change complexGradientBarZ (chartHessian u x) =
    μ * chartWirtingerZ (chartComplexGradient u) x +
      conj μ * conj (chartWirtingerZ (chartComplexGradient u) x) - _
  rw [hz]
  exact complexGradientBeltrami_of_nondivergence hB _ (pChartNondivergence_of_flux_divergence_zero hp hA hAx hu hv hF hdiv)

end PLaplaceGenus

#print axioms PLaplaceGenus.weightedChart_complexGradientBeltrami_of_flux_divergence_zero
