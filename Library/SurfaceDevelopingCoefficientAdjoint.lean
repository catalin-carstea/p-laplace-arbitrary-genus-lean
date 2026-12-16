import SurfaceDevelopingChartTranspose
import SurfaceDevelopingDualCommute

noncomputable section

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped ContDiff Manifold BigOperators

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
local notation "Mᵤ" => (surfaceSmoothMultiplyTestEnd (O := O))
local notation "deriv" => surfaceDevelopingDualDerivative κ
local notation "Smooth" => ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞

/-- The exact Leibniz commutator for a smooth coefficient on the
actual compactly supported smooth test space. -/
theorem surfaceDevelopingDualTestEnd_multiplierCommutator
    (k : Fin 2) (a : M → ℝ) (ha : Smooth a) (hDa : Smooth (deriv k a)) :
    D k * Mᵤ a ha - Mᵤ a ha * D k = Mᵤ (deriv k a) hDa := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change deriv k (a * f.val) x - a x * deriv k f.val x = deriv k a x * f.val x
  rw [surfaceDevelopingDualDerivative_mul κ k ha f.property.1]
  change a x * deriv k f.val x + f.val x * deriv k a x - a x * deriv k f.val x = _
  ring

variable [MeasurableSpace M] [BorelSpace M]

/-- The ordinary, differentiated coefficient expansion of the actual
developing formal transpose. All coefficients are represented by the
same smooth multiplication endomorphisms as the Carleman operator. -/
theorem surfaceDevelopingTransposeEnd_expand
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hInj : Injective (surfaceCompactSmoothTestsToLp (O := O) μ))
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, Smooth (a i j)) (hb : ∀ i, Smooth (b i)) (hd : Smooth d)
    (ha₁ : ∀ k i j, Smooth (deriv k (a i j)))
    (ha₂ : ∀ l k i j, Smooth (deriv l (deriv k (a i j))))
    (hb₁ : ∀ k i, Smooth (deriv k (b i))) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    letI := surfaceCompactSmoothTestsInnerProduct μ hInj
    let A i j : Module.End ℝ V := Mᵤ (a i j) (ha i j)
    let B i : Module.End ℝ V := Mᵤ (b i) (hb i)
    let G : Module.End ℝ V := Mᵤ d hd
    let A₁ k i j : Module.End ℝ V := Mᵤ (deriv k (a i j)) (ha₁ k i j)
    let A₂ l k i j : Module.End ℝ V := Mᵤ (deriv l (deriv k (a i j))) (ha₂ l k i j)
    let B₁ k i : Module.End ℝ V := Mᵤ (deriv k (b i)) (hb₁ k i)
    surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hO a b d ha hb hd =
      (∑ i, ∑ j, A i j * D i * D j) +
        (∑ i, ∑ j, (A₁ j i j * D i + A₁ i i j * D j)) - (∑ j, B j * D j) +
        ((∑ i, ∑ j, A₂ j i i j) - (∑ j, B₁ j j) + G) := by
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  let _ := surfaceCompactSmoothTestsInnerProduct μ hInj
  let A i j : Module.End ℝ V := Mᵤ (a i j) (ha i j)
  let B i : Module.End ℝ V := Mᵤ (b i) (hb i)
  let G : Module.End ℝ V := Mᵤ d hd
  let A₁ k i j : Module.End ℝ V := Mᵤ (deriv k (a i j)) (ha₁ k i j)
  let A₂ l k i j : Module.End ℝ V := Mᵤ (deriv l (deriv k (a i j))) (ha₂ l k i j)
  let B₁ k i : Module.End ℝ V := Mᵤ (deriv k (b i)) (hb₁ k i)
  change Wolff.coframePerturbationTranspose D A B G =
    (∑ i, ∑ j, A i j * D i * D j) +
      (∑ i, ∑ j, (A₁ j i j * D i + A₁ i i j * D j)) - (∑ j, B j * D j) +
      ((∑ i, ∑ j, A₂ j i i j) - (∑ j, B₁ j j) + G)
  exact Wolff.coframePerturbationTranspose_expand D A B G A₁ A₂ B₁
    (surfaceDevelopingDualTestEnd_commute c hc hcover κ hκ hImm hO)
    (fun k i j => surfaceDevelopingDualTestEnd_multiplierCommutator c hc hcover κ hκ hImm hO k
      (a i j) (ha i j) (ha₁ k i j))
    (fun l k i j => surfaceDevelopingDualTestEnd_multiplierCommutator c hc hcover κ hκ hImm hO l
      (deriv k (a i j)) (ha₁ k i j) (ha₂ l k i j))
    (fun k i => surfaceDevelopingDualTestEnd_multiplierCommutator c hc hcover κ hκ hImm hO k
      (b i) (hb i) (hb₁ k i))

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingDualTestEnd_multiplierCommutator
#print axioms PLaplaceGenus.surfaceDevelopingTransposeEnd_expand
