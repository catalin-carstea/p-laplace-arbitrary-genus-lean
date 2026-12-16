import SurfaceDevelopingCoefficientAdjoint
import Proof.WolffCoframeOperatorReadout
import Mathlib.Tactic.LinearCombination

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  {O : Set M} (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "V" => SurfaceCompactSmoothTests O
local notation "D" => surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO
local notation "Mᵤ" => surfaceSmoothMultiplyTestEnd (O := O)
local notation "deriv" => surfaceDevelopingDualDerivative κ
local notation "Smooth" => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞

variable [MeasurableSpace M] [BorelSpace M]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Identify the actual formal transpose on surface tests with the
perturbative Carleman operator when their pointwise coefficients agree. -/
theorem surfaceDevelopingTransposeEnd_eq_perturbation
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hInj : Injective (surfaceCompactSmoothTestsToLp (O := O) μ))
    (a δ : Fin 2 → Fin 2 → M → ℝ) (b β : Fin 2 → M → ℝ) (d γ : M → ℝ)
    (ha : ∀ i j, Smooth (a i j)) (hb : ∀ i, Smooth (b i)) (hd : Smooth d)
    (hδ : ∀ i j, Smooth (δ i j)) (hβ : ∀ i, Smooth (β i)) (hγ : Smooth γ)
    (ha₁ : ∀ k i j, Smooth (deriv k (a i j)))
    (ha₂ : ∀ l k i j, Smooth (deriv l (deriv k (a i j))))
    (hb₁ : ∀ k i, Smooth (deriv k (b i))) (t w h : ℝ) (hh : h ≠ 0)
    (hprincipal : ∀ i j x, a i j x = (if i = j then 1 else 0) + δ i j x)
    (hdrift : ∀ j x, (∑ i, (deriv i (a j i) x + deriv i (a i j) x)) - b j x =
      (if j = 0 then 2*t else 0) + β j x)
    (hmass : ∀ x, (∑ i, ∑ j, deriv j (deriv i (a i j)) x) -
      (∑ j, deriv j (b j) x) + d x = t^2-w+γ x) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    letI := surfaceCompactSmoothTestsInnerProduct μ hInj
    surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd =
      (D 0 + t • (1 : Module.End ℝ V)) ^ 2 + D 1 ^ 2 - w • (1 : Module.End ℝ V) +
        (h ^ 2)⁻¹ • coframePerturbation (fun i => h • D i) (fun i j => Mᵤ (δ i j) (hδ i j))
          (fun i => h • Mᵤ (β i) (hβ i)) (h^2 • Mᵤ γ hγ) := by
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  let _ := surfaceCompactSmoothTestsInnerProduct μ hInj
  let A i j : Module.End ℝ V := Mᵤ (a i j) (ha i j)
  let B j : Module.End ℝ V := Mᵤ (b j) (hb j)
  let C : Module.End ℝ V := Mᵤ d hd
  let A₁ k i j : Module.End ℝ V := Mᵤ (deriv k (a i j)) (ha₁ k i j)
  let A₂ l k i j : Module.End ℝ V := Mᵤ (deriv l (deriv k (a i j))) (ha₂ l k i j)
  let B₁ k j : Module.End ℝ V := Mᵤ (deriv k (b j)) (hb₁ k j)
  change coframePerturbationTranspose D A B C = _
  rw [coframePerturbationTranspose_collected D A B C A₁ A₂ B₁
    (surfaceDevelopingDualTestEnd_commute c hc hcover κ hκ hImm hO)
    (fun k i j => surfaceDevelopingDualTestEnd_multiplierCommutator c hc hcover κ hκ hImm hO k
      (a i j) (ha i j) (ha₁ k i j))
    (fun l k i j => surfaceDevelopingDualTestEnd_multiplierCommutator c hc hcover κ hκ hImm hO l
      (deriv k (a i j)) (ha₁ k i j) (ha₂ l k i j))
    (fun k j => surfaceDevelopingDualTestEnd_multiplierCommutator c hc hcover κ hκ hImm hO k
      (b j) (hb j) (hb₁ k j))]
  rw [coframePerturbation_add_shifted_constant D _ _ _ t w h hh]
  have heA (i j : Fin 2) : A i j = (if i = j then 1 else 0) + Mᵤ (δ i j) (hδ i j) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    split_ifs with hij
    · change a i j x * f.val x = f.val x + δ i j x * f.val x
      rw [hprincipal, ite_eq_left hij, add_mul, one_mul]
    · change a i j x * f.val x = 0 + δ i j x * f.val x
      rw [hprincipal, ite_eq_right hij, zero_add, zero_add]
  have heB (j : Fin 2) : (∑ i, (A₁ i j i + A₁ i i j)) - B j =
      (if j = 0 then (2*t) • (1 : Module.End ℝ V) else 0) + Mᵤ (β j) (hβ j) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hb := hdrift j x
    simp [Fin.sum_univ_two] at hb
    split_ifs with hj
    · change _ = (2*t)*f.val x + β j x*f.val x
      simp only [Fin.sum_univ_two]
      change (deriv 0 (a j 0) x * f.val x + deriv 0 (a 0 j) x * f.val x +
        (deriv 1 (a j 1) x * f.val x + deriv 1 (a 1 j) x * f.val x)) - b j x * f.val x = _
      rw [ite_eq_left hj] at hb
      linear_combination f.val x * hb
    · change _ = 0 + β j x*f.val x
      simp only [Fin.sum_univ_two]
      change (deriv 0 (a j 0) x * f.val x + deriv 0 (a 0 j) x * f.val x +
        (deriv 1 (a j 1) x * f.val x + deriv 1 (a 1 j) x * f.val x)) - b j x * f.val x = _
      rw [ite_eq_right hj, zero_add] at hb
      linear_combination f.val x * hb
  have heC : (∑ i, ∑ j, A₂ j i i j) - (∑ j, B₁ j j) + C =
      (t^2-w) • (1 : Module.End ℝ V) + Mᵤ γ hγ := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hm := hmass x
    simp only [Fin.sum_univ_two] at hm ⊢
    change ((deriv 0 (deriv 0 (a 0 0)) x * f.val x +
        deriv 1 (deriv 0 (a 0 1)) x * f.val x) +
        (deriv 0 (deriv 1 (a 1 0)) x * f.val x + deriv 1 (deriv 1 (a 1 1)) x * f.val x) -
        (deriv 0 (b 0) x * f.val x + deriv 1 (b 1) x * f.val x) + d x * f.val x) =
      (t^2-w) * f.val x + γ x * f.val x
    linear_combination f.val x * hm
  rw [funext (fun i => funext (heA i)), funext heB, heC]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingTransposeEnd_eq_perturbation
