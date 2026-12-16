import WolffDivergenceTestFormat
import WolffSurfaceDevelopingFlatTranspose

noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology BigOperators

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "G" => (E →L[ℝ] ℝ)
local notation "∂" => adaptedChartPartial

/-- On an open adapted sheet, writing the principal part in divergence
form subtracts its column derivatives from the primal drift. This
identity is local, so the chart coefficients need no global extension. -/
theorem cartesianTranspose_eq_divergenceTestOn
    {O : Set E} (hO : IsOpen O)
    (a : Fin 2 → Fin 2 → E → ℝ) (b : Fin 2 → E → ℝ) (d : E → ℝ)
    (A : E → G →L[ℝ] E) (B : E → E)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (a i j) O)
    (hb : ∀ j, ContDiffOn ℝ ∞ (b j) O)
    (hA : ∀ i j, EqOn (transposeTestCoefficient A i j) (a i j) O)
    (hB : ∀ j, EqOn (fun x => B x j) (fun x => b j x - ∑ i, ∂ i (a i j) x) O)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    EqOn (fun x => (∑ i, ∑ j, ∂ j (∂ i (fun y => a i j y * φ y)) x) -
      (∑ j, ∂ j (fun y => b j y * φ y) x) + d x * φ x)
      (divergenceTestExpression A B d φ) O := by
  intro x hx
  let u (i j : Fin 2) := ∂ i (fun y => a i j y * φ y)
  let v (j : Fin 2) (y : E) := b j y * φ y
  have hPartial {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f O) (i : Fin 2) :
      ContDiffOn ℝ ∞ (∂ i f) O := by
    exact (ContinuousLinearMap.apply ℝ ℝ (chartAxis i)).contDiff.comp_contDiffOn
      (hf.fderiv_of_isOpen hO (by simp))
  have hu (i j : Fin 2) : DifferentiableAt ℝ (u i j) x :=
    (((hPartial ((ha i j).mul hφ.contDiffOn) i) x hx).contDiffAt
      (hO.mem_nhds hx)).differentiableAt (by simp)
  have hv (j : Fin 2) : DifferentiableAt ℝ (v j) x :=
    ((((hb j).mul hφ.contDiffOn) x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hPrincipal (j : Fin 2) {y : E} (hy : y ∈ O) :
      (A y (fderiv ℝ φ y)) j = ∑ i, a i j y * ∂ i φ y := by
    have he (w : E) : fderiv ℝ φ y w = ∑ i, (∂ i φ y) * w i := by
      have hw : ∑ i : Fin 2, w i • chartAxis i = w :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr w
      conv_lhs => rw [← hw, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
      rfl
    have hD : fderiv ℝ φ y = ∑ i, (∂ i φ y) • EuclideanSpace.proj i := by
      ext w
      rw [sum_apply]
      exact he w
    rw [hD,map_sum]
    change (EuclideanSpace.proj j : E →L[ℝ] ℝ) (∑ i, A y (∂ i φ y • EuclideanSpace.proj i)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,smul_eq_mul]
    change ∂ i φ y * transposeTestCoefficient A i j y = _
    rw [hA i j hy,mul_comm]
  have hFlux (j : Fin 2) :
      (fun y => (A y (fderiv ℝ φ y)) j - (φ y • B y) j) =ᶠ[𝓝 x]
        fun y => (∑ i, u i j y) - v j y := by
    filter_upwards [hO.mem_nhds hx] with y hy
    have hprod (i : Fin 2) : u i j y = ∂ i (a i j) y * φ y + a i j y * ∂ i φ y := by
      have hd := (((ha i j) y hy).contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
      change fderiv ℝ (fun z => a i j z * φ z) y (chartAxis i) = _
      rw [fderiv_fun_mul hd (hφ.differentiable (by simp) y)]
      simp only [add_apply,smul_apply,smul_eq_mul,adaptedChartPartial]
      ring
    have hBj : B y j = b j y - ∑ i, ∂ i (a i j) y := hB j hy
    rw [hPrincipal j hy,PiLp.smul_apply,smul_eq_mul,hBj]
    simp only [hprod,v,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  have hCombined (j : Fin 2) :
      fderiv ℝ (fun y => (A y (fderiv ℝ φ y)) j - (φ y • B y) j) x (chartAxis j) =
        (∑ i, ∂ j (u i j) x) - ∂ j (v j) x := by
    rw [(hFlux j).fderiv_eq,
      fderiv_fun_sub (DifferentiableAt.fun_sum fun i _ => hu i j) (hv j),
      fderiv_fun_sum (fun i _ => hu i j)]
    simp only [sub_apply,sum_apply,adaptedChartPartial]
  have hD₁ (j : Fin 2) : DifferentiableAt ℝ (fun y => (A y (fderiv ℝ φ y)) j) x := by
    have h : DifferentiableAt ℝ (fun y => ∑ i, a i j y * ∂ i φ y) x := by
      apply DifferentiableAt.fun_sum
      intro i _
      exact ((((ha i j) x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).mul
        ((((hPartial hφ.contDiffOn i) x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp))
    apply h.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hx] with y hy
    exact hPrincipal j hy
  have hD₂ (j : Fin 2) : DifferentiableAt ℝ (fun y => (φ y • B y) j) x := by
    have h : DifferentiableAt ℝ (fun y => φ y * (b j y - ∑ i, ∂ i (a i j) y)) x := by
      have hSmooth : ContDiffOn ℝ ∞ (fun y => φ y * (b j y - ∑ i, ∂ i (a i j) y)) O :=
        hφ.contDiffOn.mul ((hb j).sub (ContDiffOn.sum fun i _ => hPartial (ha i j) i))
      exact ((hSmooth x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    apply h.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hx] with y hy
    rw [PiLp.smul_apply,smul_eq_mul]
    exact congrArg (φ y * ·) (hB j hy)
  have hDiv : coordinateDivergence (fun y => A y (fderiv ℝ φ y)) x -
      coordinateDivergence (fun y => φ y • B y) x =
        (∑ i, ∑ j, ∂ j (u i j) x) - ∑ j, ∂ j (v j) x := by
    simp only [coordinateDivergence_eq_sum,← Finset.sum_sub_distrib]
    change (∑ j, (fderiv ℝ (fun y => (A y (fderiv ℝ φ y)) j) x (chartAxis j) -
      fderiv ℝ (fun y => (φ y • B y) j) x (chartAxis j))) = _
    have hTest (j : Fin 2) : fderiv ℝ (fun y => (A y (fderiv ℝ φ y)) j) x (chartAxis j) -
        fderiv ℝ (fun y => (φ y • B y) j) x (chartAxis j) =
          (∑ i, ∂ j (u i j) x) - ∂ j (v j) x := by
      rw [← sub_apply, ← fderiv_fun_sub (hD₁ j) (hD₂ j), hCombined j]
    simp_rw [hTest,Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  exact congrArg (· + d x * φ x) hDiv.symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.cartesianTranspose_eq_divergenceTestOn
