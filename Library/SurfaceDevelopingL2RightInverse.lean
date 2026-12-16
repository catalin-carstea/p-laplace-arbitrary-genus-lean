import SurfaceDevelopingCarlemanPerturbation
import SurfaceDevelopingPhaseOperator
import SurfaceDevelopingConjugatedPerturbation
import SurfaceDevelopingPhaseRemoval
import SurfaceTestL2RightInverse

noncomputable section

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 205000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped ContDiff Manifold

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
local notation "D" => (surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO)
local notation "A" => (surfaceDevelopingAffineTestEnd (O := O) κ hκ)
local notation "Eψ" => (surfaceDevelopingExpPhaseEnd (O := O) κ hκ)
local notation "mulTest" => (surfaceSmoothMultiplyTestEnd (O := O))

include horient in
/-- The adjoint estimate after removing the quadratic phase and the induced
scaled distributional right inverse on the actual testing region. The
input reads the left-coefficient form of the formal adjoint. -/
theorem surfaceDeveloping_scaledDistributionalL2RightInverse
    (hdet : ∀ j q, q ∈ (c j).domain →
      0 < (euclideanJacobian (fderiv ℝ (κ ∘ (c j).coordinates.symm) q)).det)
    (p h L T₀ ε B : ℝ) (hp : 0 < p) (hh : 0 < h) (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hε : |ε| = 1) (hT₀ : 0 ≤ T₀) (hslab : ∀ x ∈ O, |κ x 0| ≤ T₀)
    (hsmall : h * L * T₀ ≤ p / 4) (hShift : h * L * T₀ ≤ 1) (hShift' : h ^ 2 * L ≤ 1)
    (r₂ : Fin 2 → Fin 2 → M → ℝ) (r₁ : Fin 2 → M → ℝ) (r₀ : M → ℝ)
    (hr₂ : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (r₂ i j))
    (hr₁ : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (r₁ i))
    (hr₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ r₀)
    (h₂ : ∀ i j x, x ∈ O → |r₂ i j x| ≤ B * h)
    (h₁ : ∀ i x, x ∈ O → |r₁ i x| ≤ B * h)
    (h₀ : ∀ x, x ∈ O → |r₀ x| ≤ B * h)
    (hAbs : (25 * B * (2 * (1 + (3 * p / 4) ^ 2 + (p - 2) ^ 2 / 4)) * (1 + 2 / p)) *
      (h + (Real.sqrt L)⁻¹) ≤ 1 / 4) :
    let μ := surfaceDevelopingAreaMeasure c κ ρ
    let ν := μ.restrict O
    letI := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
    let hInj := surfaceDevelopingTestAreaToLp_injective c hc κ hκ hImm ρ hρ hO
    letI := surfaceCompactSmoothTestsNorm μ hInj
    letI := surfaceCompactSmoothTestsInnerProduct μ hInj
    let b := ε * p / (2 * h)
    let freq := (p - 2) ^ 2 / (4 * h ^ 2)
    let Q := (D 0 + b • (1 : Module.End ℝ V)) ^ 2 + D 1 ^ 2 -
      freq • (1 : Module.End ℝ V)
    let Pstar := Q + (h ^ 2)⁻¹ • Wolff.coframePerturbation (fun i => h • D i)
      (fun i j => mulTest (r₂ i j) (hr₂ i j)) (fun i => mulTest (r₁ i) (hr₁ i)) (mulTest r₀ hr₀)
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
  let b := ε * p / (2 * h)
  let freq := (p - 2) ^ 2 / (4 * h ^ 2)
  let Q := (D 0 + b • (1 : Module.End ℝ V)) ^ 2 + D 1 ^ 2 -
    freq • (1 : Module.End ℝ V)
  let rPert := (h ^ 2)⁻¹ • Wolff.coframePerturbation (fun i => h • D i)
    (fun i j => mulTest (r₂ i j) (hr₂ i j)) (fun i => mulTest (r₁ i) (hr₁ i)) (mulTest r₀ hr₀)
  let Pstar := Q + rPert
  let C := (4 / p) * Real.exp (L * T₀ ^ 2 / 2)
  let A₀ := A b L
  let S := D 0 ^ 2 + D 1 ^ 2 + A₀ ^ 2 - freq • (1 : Module.End ℝ V)
  let K := (2 : ℝ) • (A₀ * D 0) - L • (1 : Module.End ℝ V)
  let d := surfaceDevelopingScaledPhaseShift (O := O) κ hκ h L
  let E₀ := (h ^ 2)⁻¹ • Wolff.coframePerturbation (fun i => h • D i - d i)
    (fun i j => mulTest (r₂ i j) (hr₂ i j)) (fun i => mulTest (r₁ i) (hr₁ i)) (mulTest r₀ hr₀)
  have hQ : Eψ L * Q * Eψ (-L) = S + K :=
    surfaceDevelopingExpPhaseEnd_conj_operator c hc hcover κ hκ hImm hO L b freq
  have hE : Eψ L * rPert * Eψ (-L) = E₀ :=
    surfaceDevelopingPhaseConj_coframePerturbation κ hκ c hc hcover hImm hO μ hInj h L
      (h ^ 2)⁻¹ r₂ r₁ r₀ hr₂ hr₁ hr₀
  have hConj : Eψ L * Pstar * Eψ (-L) = (S + K) + E₀ := by
    change ((Eψ L).comp (Q + rPert)).comp (Eψ (-L)) = _
    rw [LinearMap.comp_add, LinearMap.add_comp]
    change (Eψ L * Q * Eψ (-L)) + (Eψ L * rPert * Eψ (-L)) = _
    rw [hQ, hE]
  have hWeighted (f : V) : ‖f‖ ≤ ((4 / p) * h) * ‖(Eψ L * Pstar * Eψ (-L)) f‖ := by
    rw [hConj]
    exact surfaceDeveloping_conjugatedAdjoint_estimate c hc horient hcover κ hκ hImm ρ hρ hO
      hdet p h L T₀ ε B hp hh hL hB hε hT₀ hslab hsmall hShift hShift'
      r₂ r₁ r₀ hr₂ hr₁ hr₀ h₂ h₁ h₀ hAbs f
  have hC : 0 ≤ C := mul_nonneg (div_nonneg (by norm_num) hp.le) (Real.exp_pos _).le
  have hPlain (f : V) : ‖f‖ ≤ (C * h) * ‖Pstar f‖ := by
    have hb := surfaceDevelopingExpPhaseEnd_remove_bound κ hκ μ hInj L T₀ ((4 / p) * h)
      (zero_le_one.trans hL) hT₀ (mul_nonneg (div_nonneg (by norm_num) hp.le) hh.le)
      hslab Pstar hWeighted f
    have heq : ((4 / p) * h) * Real.exp (L * T₀ ^ 2 / 2) = C * h := by dsimp [C]; ring
    rw [heq] at hb
    exact hb
  exact ⟨hPlain, surfaceTests_scaledDistributionalL2RightInverse μ Pstar h C hh hC hPlain⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_scaledDistributionalL2RightInverse
