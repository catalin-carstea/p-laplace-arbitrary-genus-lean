import SurfaceDevelopingTestAdjoint

noncomputable section

set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold ENNReal InnerProductSpace

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The affine derivative of the Carleman phase in the first developing coordinate. -/
def surfaceDevelopingAffineCoefficient (κ : M → E) (b L : ℝ) (x : M) : ℝ := b - L * κ x 0

theorem contMDiff_surfaceDevelopingAffineCoefficient
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ) (b L : ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (surfaceDevelopingAffineCoefficient κ b L) := by
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp := π.contDiff.contMDiff.comp hκ
  exact contMDiff_const.sub (contMDiff_const.mul hp)

def surfaceDevelopingAffineTestEnd {O : Set M}
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ) (b L : ℝ) :
    Module.End ℝ (SurfaceCompactSmoothTests O) :=
  surfaceSmoothMultiplyTestEnd _ (contMDiff_surfaceDevelopingAffineCoefficient κ hκ b L)

variable [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] {ι : Type*}
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "V" => (SurfaceCompactSmoothTests O)
local notation "D" => (surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO)
local notation "A" => (surfaceDevelopingAffineTestEnd (O := O) κ hκ)

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
include hκ hImm in
theorem surfaceDevelopingDualDerivative_affineCoefficient (b L : ℝ) (k : Fin 2) (x : M) :
    surfaceDevelopingDualDerivative κ k (surfaceDevelopingAffineCoefficient κ b L) x =
      if k = 0 then -L else 0 := by
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun y => κ y 0) :=
    π.contDiff.contMDiff.comp hκ
  have hEq : surfaceDevelopingAffineCoefficient κ b L =
      ((fun _ => b) + (-L) • (fun y => κ y 0)) := by
    funext y
    change b - L * κ y 0 = b + (-L) * κ y 0
    ring
  rw [hEq]
  rw [surfaceDevelopingDualDerivative_add κ k contMDiff_const
    (show ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ((-L) • (fun y => κ y 0)) from
      contMDiff_const.mul hp), surfaceDevelopingDualDerivative_const_smul κ k (-L) hp]
  have hz : surfaceDevelopingDualDerivative κ k (fun _ => b) x = 0 := by
    simp [surfaceDevelopingDualDerivative, mfderiv_const]
  simp only [Pi.add_apply, hz, zero_add, Pi.smul_apply, smul_eq_mul]
  rw [surfaceDevelopingDualDerivative_apply_coordinate κ hκ hImm]
  split <;> simp

theorem surfaceDevelopingDualTestEnd_affineCommutator (b L : ℝ) (k : Fin 2) :
    D k * A b L - A b L * D k = (if k = 0 then -L else 0) • (1 : Module.End ℝ V) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  let a := surfaceDevelopingAffineCoefficient κ b L
  change surfaceDevelopingDualDerivative κ k (a * f.val) x -
    a x * surfaceDevelopingDualDerivative κ k f.val x = (if k = 0 then -L else 0) * f.val x
  rw [surfaceDevelopingDualDerivative_mul κ k (contMDiff_surfaceDevelopingAffineCoefficient κ hκ b L)
    f.property.1]
  change a x * surfaceDevelopingDualDerivative κ k f.val x +
    f.val x * surfaceDevelopingDualDerivative κ k a x -
    a x * surfaceDevelopingDualDerivative κ k f.val x = _
  rw [surfaceDevelopingDualDerivative_affineCoefficient κ hκ hImm b L k x]
  ring

theorem surfaceDevelopingDualTestEnd_second_commute_affine (b L : ℝ) :
    Commute (D 1) (A b L) := by
  apply sub_eq_zero.mp
  simpa using surfaceDevelopingDualTestEnd_affineCommutator c hc hcover κ hκ hImm hO b L 1

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceSmoothMultiplyTestEnd_norm_le
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hInj : Injective (surfaceCompactSmoothTestsToLp (O := O) μ))
    (a : M → ℝ) (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ x ∈ O, |a x| ≤ C) (f : V) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    ‖surfaceSmoothMultiplyTestEnd a ha f‖ ≤ C * ‖f‖ := by
  let B := surfaceSmoothMultiplyTestEnd (O := O) a ha
  let J := surfaceCompactSmoothTestsToLp (O := O) μ
  change ‖J (B f)‖ ≤ C * ‖J f‖
  rw [← abs_of_nonneg hC, ← Real.norm_eq_abs, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [surfaceCompactSmoothTestsToLp_ae μ (B f),
    surfaceCompactSmoothTestsToLp_ae μ f, Lp.coeFn_smul C (J f)] with x hx hy hz
  rw [hx, hz]
  change ‖a x * f.val x‖ ≤ ‖C • (J f : M → ℝ) x‖
  rw [hy, norm_mul, norm_smul, Real.norm_eq_abs (a x), Real.norm_eq_abs C, abs_of_nonneg hC]
  by_cases hxO : x ∈ O
  · exact mul_le_mul_of_nonneg_right (hbound x hxO) (norm_nonneg _)
  · have hxzero : f.val x = 0 := by
      by_contra hn
      exact hxO (f.property.2.2 (subset_tsupport _ hn))
    simp [hxzero]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingDualTestEnd_affineCommutator
#print axioms PLaplaceGenus.surfaceDevelopingDualTestEnd_second_commute_affine
#print axioms PLaplaceGenus.surfaceSmoothMultiplyTestEnd_norm_le
