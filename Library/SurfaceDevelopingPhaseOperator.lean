import SurfaceDevelopingPhaseConjugation
import Mathlib.Tactic.NoncommRing

noncomputable section

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "V" => (SurfaceCompactSmoothTests O)
local notation "D" => (surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO)
local notation "Eψ" => (surfaceDevelopingExpPhaseEnd (O := O) κ hκ)
local notation "A" => (surfaceDevelopingAffineTestEnd (O := O) κ hκ)

/-- The exact conjugation identity for the quadratic phase on actual
surface test endomorphisms. The drift and phase parameters may have
either sign, so this also gives the reverse-order conjugation. -/
theorem surfaceDevelopingExpPhaseEnd_conj_operator (L b freqSq : ℝ) :
    let X := D 0
    let Y := D 1
    let Q := (X + b • (1 : Module.End ℝ V)) ^ 2 + Y ^ 2 - freqSq • (1 : Module.End ℝ V)
    let S := X ^ 2 + Y ^ 2 + (A b L) ^ 2 - freqSq • (1 : Module.End ℝ V)
    let K := (2 : ℝ) • (A b L * X) - L • (1 : Module.End ℝ V)
    Eψ L * Q * Eψ (-L) = S + K := by
  intro X Y Q S K
  let B := A b L
  let P := Eψ L
  let N := Eψ (-L)
  have hPN : P * N = 1 := surfaceDevelopingExpPhaseEnd_mul_neg κ hκ L
  have hNP : N * P = 1 := by
    simpa only [N, P, neg_neg] using surfaceDevelopingExpPhaseEnd_mul_neg (O := O) κ hκ (-L)
  have hSquare (R : Module.End ℝ V) : P * R ^ 2 * N = (P * R * N) ^ 2 := by
    rw [pow_two R, pow_two (P * R * N)]
    calc
      P * (R * R) * N = P * R * (N * P) * R * N := by rw [hNP, mul_one]; simp only [mul_assoc]
      _ = (P * R * N) * (P * R * N) := by simp only [mul_assoc]
  have hX : P * (X + b • (1 : Module.End ℝ V)) * N = X + B :=
    surfaceDevelopingExpPhaseEnd_conj_first c hc hcover κ hκ hImm hO L b
  have hY : P * Y * N = Y :=
    surfaceDevelopingExpPhaseEnd_conj_second c hc hcover κ hκ hImm hO L
  have hXA := surfaceDevelopingDualTestEnd_affineCommutator c hc hcover κ hκ hImm hO b L 0
  change X * B - B * X = (if (0 : Fin 2) = 0 then -L else 0) • (1 : Module.End ℝ V) at hXA
  simp only [eq_self, ite_true] at hXA
  have hComm : X * B = B * X + (-L) • (1 : Module.End ℝ V) := by
    rw [← hXA]
    abel
  calc
    Eψ L * Q * Eψ (-L) = (X + B) ^ 2 + Y ^ 2 - freqSq • (1 : Module.End ℝ V) := by
      change P * ((X + b • (1 : Module.End ℝ V)) ^ 2 + Y ^ 2 -
        freqSq • (1 : Module.End ℝ V)) * N = _
      have hDist (U W H : Module.End ℝ V) :
          P * (U + W - H) * N = P * U * N + P * W * N - P * H * N := by
        change (P.comp (U + W - H)).comp N = _
        rw [LinearMap.comp_sub, LinearMap.comp_add, LinearMap.sub_comp, LinearMap.add_comp]
        rfl
      rw [hDist, hSquare, hSquare, hX, hY, Algebra.mul_smul_comm, mul_one,
        Algebra.smul_mul_assoc, hPN]
    _ = S + K := by
      change (X + B) ^ 2 + Y ^ 2 - freqSq • (1 : Module.End ℝ V) =
        X ^ 2 + Y ^ 2 + B ^ 2 - freqSq • (1 : Module.End ℝ V) +
          ((2 : ℝ) • (B * X) - L • (1 : Module.End ℝ V))
      have hNeg : (-L) • (1 : Module.End ℝ V) = -(L • (1 : Module.End ℝ V)) :=
        neg_smul L (1 : Module.End ℝ V)
      simp only [pow_two, add_mul, mul_add, hComm, hNeg, two_smul]
      abel

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingExpPhaseEnd_conj_operator
