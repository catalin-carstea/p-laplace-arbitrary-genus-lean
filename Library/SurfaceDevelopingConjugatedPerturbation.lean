import SurfaceDevelopingScaledPhase
import Proof.WolffCoframeAdjoint

noncomputable section

set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {O : Set M} (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)

local notation "V" => (SurfaceCompactSmoothTests O)
local notation "Eψ" => (surfaceDevelopingExpPhaseEnd (O := O) κ hκ)

def surfaceDevelopingExpPhaseEquiv (L : ℝ) : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinearMap (Eψ L) (Eψ (-L)) (surfaceDevelopingExpPhaseEnd_mul_neg κ hκ L)
    (by
      change Eψ (-L) * Eψ L = (1 : Module.End ℝ V)
      simpa only [neg_neg] using surfaceDevelopingExpPhaseEnd_mul_neg (O := O) κ hκ (-L))

/-- Conjugation is an algebra equivalence on the common test space, so it
preserves the order of composition and the finite sums of the differential operator. -/
def surfaceDevelopingPhaseConj (L : ℝ) : Module.End ℝ V ≃ₐ[ℝ] Module.End ℝ V :=
  (surfaceDevelopingExpPhaseEquiv (O := O) κ hκ L).conjAlgEquiv ℝ

theorem surfaceDevelopingPhaseConj_apply (L : ℝ) (P : Module.End ℝ V) :
    surfaceDevelopingPhaseConj κ hκ L P = Eψ L * P * Eψ (-L) := by
  rw [mul_assoc]
  rfl

theorem surfaceDevelopingPhaseConj_multiplier (L : ℝ)
    (a : M → ℝ) (ha : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ a) :
    surfaceDevelopingPhaseConj (O := O) κ hκ L (surfaceSmoothMultiplyTestEnd a ha) =
      surfaceSmoothMultiplyTestEnd a ha := by
  let A := surfaceSmoothMultiplyTestEnd (O := O) a ha
  change surfaceDevelopingPhaseConj κ hκ L A = A
  rw [surfaceDevelopingPhaseConj_apply]
  have hP : Commute (Eψ L) A := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change Real.exp (surfaceDevelopingQuadraticPhase κ L x) * (a x * f.val x) =
      a x * (Real.exp (surfaceDevelopingQuadraticPhase κ L x) * f.val x)
    ring
  rw [hP.eq, mul_assoc, surfaceDevelopingExpPhaseEnd_mul_neg, mul_one]

variable [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] {ι : Type*}
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "D" => (surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO)
local notation "d" => (surfaceDevelopingScaledPhaseShift (O := O) κ hκ)

/-- The exact conjugation formula for a second-order operator whose smooth
coefficient multipliers are on the left of the scaled frame derivatives. -/
theorem surfaceDevelopingPhaseConj_coframePerturbation
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hInj : Injective (surfaceCompactSmoothTestsToLp (O := O) μ)) (h L scale : ℝ)
    (r₂ : Fin 2 → Fin 2 → M → ℝ) (r₁ : Fin 2 → M → ℝ) (r₀ : M → ℝ)
    (hr₂ : ∀ i j, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (r₂ i j))
    (hr₁ : ∀ i, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (r₁ i))
    (hr₀ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ r₀) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    letI := surfaceCompactSmoothTestsInnerProduct μ hInj
    let R₂ i j : Module.End ℝ V := surfaceSmoothMultiplyTestEnd (r₂ i j) (hr₂ i j)
    let R₁ i : Module.End ℝ V := surfaceSmoothMultiplyTestEnd (r₁ i) (hr₁ i)
    let R₀ : Module.End ℝ V := surfaceSmoothMultiplyTestEnd r₀ hr₀
    Eψ L * (scale • Wolff.coframePerturbation (fun i => h • D i) R₂ R₁ R₀) * Eψ (-L) =
      scale • Wolff.coframePerturbation (fun i => h • D i - d h L i) R₂ R₁ R₀ := by
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  let _ := surfaceCompactSmoothTestsInnerProduct μ hInj
  let R₂ i j : Module.End ℝ V := surfaceSmoothMultiplyTestEnd (r₂ i j) (hr₂ i j)
  let R₁ i : Module.End ℝ V := surfaceSmoothMultiplyTestEnd (r₁ i) (hr₁ i)
  let R₀ : Module.End ℝ V := surfaceSmoothMultiplyTestEnd r₀ hr₀
  change Eψ L * (scale • Wolff.coframePerturbation (fun i => h • D i) R₂ R₁ R₀) * Eψ (-L) =
    scale • Wolff.coframePerturbation (fun i => h • D i - d h L i) R₂ R₁ R₀
  rw [← surfaceDevelopingPhaseConj_apply]
  have hD (i : Fin 2) :
      surfaceDevelopingPhaseConj (O := O) κ hκ L (h • D i) = h • D i - d h L i := by
    rw [surfaceDevelopingPhaseConj_apply]
    exact surfaceDevelopingExpPhaseEnd_conj_scaled κ hκ c hc hcover hImm hO h L i
  have hR₂ (i j : Fin 2) : surfaceDevelopingPhaseConj κ hκ L (R₂ i j) = R₂ i j :=
    surfaceDevelopingPhaseConj_multiplier κ hκ L (r₂ i j) (hr₂ i j)
  have hR₁ (i : Fin 2) : surfaceDevelopingPhaseConj κ hκ L (R₁ i) = R₁ i :=
    surfaceDevelopingPhaseConj_multiplier κ hκ L (r₁ i) (hr₁ i)
  have hR₀ : surfaceDevelopingPhaseConj κ hκ L R₀ = R₀ :=
    surfaceDevelopingPhaseConj_multiplier κ hκ L r₀ hr₀
  simp only [Wolff.coframePerturbation, map_smul, map_add, map_sum, map_mul, hD, hR₂, hR₁, hR₀]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingPhaseConj_coframePerturbation
