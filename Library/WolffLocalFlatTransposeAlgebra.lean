import WolffSurfaceDevelopingFlatTranspose

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti ContinuousLinearMap
open scoped ENNReal ContDiff BigOperators Topology

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "∂" => adaptedChartPartial

private theorem contDiffOn_adaptedChartPartial {O : Opens E} (i : Fin 2) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) : ContDiffOn ℝ ∞ (∂ i f) O :=
  (ContinuousLinearMap.apply ℝ ℝ (chartAxis i)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen O.isOpen (by simp))

private theorem adaptedChartPartial_mul (i : Fin 2) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂ i (fun y => f y * g y) x = ∂ i f x * g x + f x * ∂ i g x := by
  change fderiv ℝ (f * g) x (chartAxis i) = _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [adaptedChartPartial, mul_comm, add_comm]

private theorem adaptedChartPartial_sum (j : Fin 2) {f : Fin 2 → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    ∂ j (fun y => ∑ i, f i y) x = ∑ i, ∂ j (f i) x := by
  simp only [adaptedChartPartial, fderiv_fun_sum (fun i _ => hf i), sum_apply]

private theorem adaptedChartPartial_add (i : Fin 2) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂ i (fun y => f y + g y) x = ∂ i f x + ∂ i g x := by
  change fderiv ℝ (f + g) x (chartAxis i) = _
  rw [fderiv_add hf hg, add_apply]
  rfl

/-- The coefficient transpose of the linear physical flux gives the
first-order contraction transpose. In these terms the weight has already
been moved to the test `η`. -/
theorem adaptedChartLinearTranspose_coefficients_on
    {O : Opens E} (h : ℝ) (B : Fin 2 → Fin 2 → E → ℝ) (η : E → ℝ)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (B i j) O) (hη : ContDiffOn ℝ ∞ η O)
    {x : E} (hx : x ∈ O) :
    let τ : Fin 2 → E → ℝ := fun j y => ∑ i, B i j y * ∂ i η y
    let drift : Fin 2 → E → ℝ := fun j y => ∑ i, ∂ i (B i j) y
    h * (∑ i, ∑ j, ∂ j (∂ i (fun y => B i j y * η y)) x) -
      (∑ j, ∂ j (fun y => h * (drift j y * η y) + B j 0 y * η y) x) +
      drift 0 x * η x =
      -(τ 0 x) + h * ∑ j, ∂ j (τ j) x := by
  intro τ drift
  have hDiff (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f O) (y : E) (hy : y ∈ O) :
      DifferentiableAt ℝ f y := (hf.contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hDrift (j : Fin 2) : ContDiffOn ℝ ∞ (drift j) O :=
    ContDiffOn.sum fun i _ => contDiffOn_adaptedChartPartial i (hB i j)
  have hτ (j : Fin 2) : ContDiffOn ℝ ∞ (τ j) O :=
    ContDiffOn.sum fun i _ => (hB i j).mul (contDiffOn_adaptedChartPartial i hη)
  have hProd (j : Fin 2) :
      (fun y => ∑ i, ∂ i (fun z => B i j z * η z) y) =ᶠ[𝓝 x]
        fun y => drift j y * η y + τ j y := by
    filter_upwards [O.isOpen.mem_nhds hx] with y hy
    simp only [adaptedChartPartial_mul _ (hDiff _ (hB _ _) _ hy) (hDiff _ hη _ hy),
      Finset.sum_add_distrib, Finset.sum_mul, τ, drift]
  have hPrincipal (j : Fin 2) :
      (∑ i, ∂ j (∂ i (fun z => B i j z * η z)) x) =
        ∂ j (fun y => drift j y * η y) x + ∂ j (τ j) x := by
    rw [← adaptedChartPartial_sum j (fun i =>
      hDiff _ (contDiffOn_adaptedChartPartial i ((hB i j).mul hη)) x hx)]
    have hRead := congrArg (fun L : E →L[ℝ] ℝ => L (chartAxis j)) (hProd j).fderiv_eq
    change ∂ j _ x = ∂ j _ x at hRead
    rw [hRead]
    exact adaptedChartPartial_add j (hDiff _ ((hDrift j).mul hη) x hx) (hDiff _ (hτ j) x hx)
  have hLower (j : Fin 2) :
      ∂ j (fun y => h * (drift j y * η y) + B j 0 y * η y) x =
        h * ∂ j (fun y => drift j y * η y) x +
          (∂ j (B j 0) x * η x + B j 0 x * ∂ j η x) := by
    have h₁ : DifferentiableAt ℝ (fun y => h * (drift j y * η y)) x :=
      hDiff _ (contDiffOn_const.mul ((hDrift j).mul hη)) x hx
    have h₂ := hDiff _ ((hB j 0).mul hη) x hx
    rw [adaptedChartPartial_add j h₁ h₂, adaptedChartPartial_mul _ (differentiableAt_const h) (hDiff _ ((hDrift j).mul hη) x hx),
      adaptedChartPartial_mul _ (hDiff _ (hB j 0) x hx) (hDiff _ hη x hx)]
    simp [adaptedChartPartial]
  rw [Finset.sum_comm]
  simp only [hPrincipal, hLower, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, τ, drift]
  ring

#print axioms adaptedChartLinearTranspose_coefficients_on
end PLaplaceGenus.Wolff
