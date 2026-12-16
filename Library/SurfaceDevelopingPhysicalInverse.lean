import SurfaceDevelopingL2RightInverse
import SurfaceDevelopingPerturbedTranspose

noncomputable section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 205000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [Fintype ι] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))
  {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "V" => (SurfaceCompactSmoothTests O)
local notation "deriv" => surfaceDevelopingDualDerivative κ
local notation "Smooth" => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞

include horient in
/-- The quantitative distributional inverse on the actual formal transpose
of the supplied physical coefficients. The errors are the scaled
left-coefficient errors of that transpose. -/
theorem surfaceDeveloping_physicalDistributionalL2RightInverse
    (hdet : ∀ j q, q ∈ (c j).domain →
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)).det)
    (p h L T₀ B : ℝ) (hp : 0 < p) (hh : 0 < h) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hT₀ : 0 ≤ T₀) (hslab : ∀ x ∈ O, |κ x 0| ≤ T₀)
    (hsmall : h * L * T₀ ≤ p / 4) (hShift : h * L * T₀ ≤ 1) (hShift' : h ^ 2 * L ≤ 1)
    (r₂ : Fin 2 → Fin 2 → M → ℝ) (r₁ : Fin 2 → M → ℝ) (r₀ : M → ℝ)
    (hr₂ : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (r₂ i j))
    (hr₁ : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (r₁ i))
    (hr₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ r₀)
    (h₂ : ∀ i j x, x ∈ O → |r₂ i j x| ≤ B * h)
    (h₁ : ∀ i x, x ∈ O → |r₁ i x| ≤ B * h)
    (h₀ : ∀ x, x ∈ O → |r₀ x| ≤ B * h)
    (hAbs : (25 * B * (2 * (1 + (3 * p / 4) ^ 2 + (p - 2) ^ 2 / 4)) * (1 + 2 / p)) *
      (h + (Real.sqrt L)⁻¹) ≤ 1 / 4)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, Smooth (a i j)) (hb : ∀ i, Smooth (b i)) (hd : Smooth d)
    (ha₁ : ∀ k i j, Smooth (deriv k (a i j)))
    (ha₂ : ∀ l k i j, Smooth (deriv l (deriv k (a i j))))
    (hb₁ : ∀ k i, Smooth (deriv k (b i)))
    (hprincipal : ∀ i j x, a i j x = (if i = j then 1 else 0) + r₂ i j x)
    (hdrift : ∀ j x, (∑ i, (deriv i (a j i) x + deriv i (a i j) x)) - b j x =
      (if j = 0 then -(p / h) else 0) + r₁ j x / h)
    (hmass : ∀ x, (∑ i, ∑ j, deriv j (deriv i (a i j)) x) -
      (∑ j, deriv j (b j) x) + d x = (p - 1) / h^2 + r₀ x / h^2) :
    let μ := surfaceDevelopingAreaMeasure c κ ρ
    let ν := μ.restrict O
    letI := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
    let hInj := surfaceDevelopingTestAreaToLp_injective c hc κ hκ hImm ρ hρ hO
    letI := surfaceCompactSmoothTestsNorm μ hInj
    letI := surfaceCompactSmoothTestsInnerProduct μ hInj
    let Pstar := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd
    let C := (4 / p) * Real.exp (L * T₀ ^ 2 / 2)
    (∀ f : V, ‖f‖ ≤ (C * h) * ‖Pstar f‖) ∧
      ∃ R : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν, ‖R‖ ≤ C / h ∧
        (∀ (F : Lp ℝ 2 ν) (f : V),
          (∫ x, (R F : M → ℝ) x * ((h ^ 2) • Pstar f).val x ∂ν) =
            ∫ x, (F : M → ℝ) x * f.val x ∂ν) ∧
        (∀ F, R F ∈ ((surfaceCompactSmoothTestsToLp ν).comp
          ((h ^ 2) • Pstar)).range.topologicalClosure) := by
  intro μ ν
  let _ := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
  let hInj := surfaceDevelopingTestAreaToLp_injective c hc κ hκ hImm ρ hρ hO
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  let _ := surfaceCompactSmoothTestsInnerProduct μ hInj
  let t := (-1 : ℝ) * p / (2 * h)
  let w := (p - 2)^2 / (4 * h^2)
  have ht : 2*t = -(p / h) := by
    dsimp [t]
    field_simp [hh.ne']
  have htw : t^2 - w = (p - 1) / h^2 := by
    dsimp [t, w]
    field_simp [hh.ne']
    ring
  have hβ (i : Fin 2) : Smooth (fun x => r₁ i x / h) :=
    (hr₁ i).div_const h
  have hγ : Smooth (fun x => r₀ x / h^2) := hr₀.div_const (h^2)
  have hEq := surfaceDevelopingTransposeEnd_eq_perturbation c hc hcover κ hκ hImm hO μ hInj
    a r₂ b (fun i x => r₁ i x / h) d (fun x => r₀ x / h^2)
    ha hb hd hr₂ hβ hγ ha₁ ha₂ hb₁ t w h hh.ne' hprincipal
    (by simpa only [ht] using hdrift) (by simpa only [htw] using hmass)
  have hScalar₁ (i : Fin 2) : h •
      surfaceSmoothMultiplyTestEnd (O := O) (fun x => r₁ i x / h) (hβ i) =
      surfaceSmoothMultiplyTestEnd (O := O) (r₁ i) (hr₁ i) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change h * (r₁ i x / h * f.val x) = r₁ i x * f.val x
    field_simp [hh.ne']
  have hScalar₀ : h^2 • surfaceSmoothMultiplyTestEnd (O := O)
      (fun x => r₀ x / h^2) hγ = surfaceSmoothMultiplyTestEnd (O := O) r₀ hr₀ := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change h^2 * (r₀ x / h^2 * f.val x) = r₀ x * f.val x
    field_simp [hh.ne']
  simp only [funext hScalar₁, hScalar₀] at hEq
  rw [hEq]
  exact surfaceDeveloping_scaledDistributionalL2RightInverse c hc horient hcover κ hκ hImm ρ hρ hO
    hdet p h L T₀ (-1) B hp hh hL hB (by norm_num) hT₀ hslab hsmall hShift hShift'
    r₂ r₁ r₀ hr₂ hr₁ hr₀ h₂ h₁ h₀ hAbs

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_physicalDistributionalL2RightInverse
