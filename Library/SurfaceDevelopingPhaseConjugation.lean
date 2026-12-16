import SurfaceDevelopingAffineMultiplier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The quadratic convexification phase of the first developing coordinate. -/
def surfaceDevelopingQuadraticPhase (κ : M → E) (L : ℝ) (x : M) : ℝ :=
  (L / 2) * (κ x 0) ^ 2

theorem contMDiff_surfaceDevelopingQuadraticPhase
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ) (L : ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (surfaceDevelopingQuadraticPhase κ L) := by
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => κ x 0) :=
    π.contDiff.contMDiff.comp hκ
  exact contMDiff_const.mul (hp.pow 2)

theorem contMDiff_exp_surfaceDevelopingQuadraticPhase
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ) (L : ℝ) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (Real.exp ∘ surfaceDevelopingQuadraticPhase κ L) :=
  Real.contDiff_exp.contMDiff.comp (contMDiff_surfaceDevelopingQuadraticPhase κ hκ L)

/-- Multiplication by the exponential of the convexification phase. -/
def surfaceDevelopingExpPhaseEnd {O : Set M}
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ) (L : ℝ) :
    Module.End ℝ (SurfaceCompactSmoothTests O) :=
  surfaceSmoothMultiplyTestEnd _ (contMDiff_exp_surfaceDevelopingQuadraticPhase κ hκ L)

theorem surfaceDevelopingExpPhaseEnd_mul_neg {O : Set M}
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ) (L : ℝ) :
    surfaceDevelopingExpPhaseEnd (O := O) κ hκ L *
      surfaceDevelopingExpPhaseEnd (O := O) κ hκ (-L) = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  let ψ := surfaceDevelopingQuadraticPhase κ L x
  have hn : surfaceDevelopingQuadraticPhase κ (-L) x = -ψ := by
    dsimp [surfaceDevelopingQuadraticPhase, ψ]
    ring
  change Real.exp ψ * (Real.exp (surfaceDevelopingQuadraticPhase κ (-L) x) * f.val x) = f.val x
  rw [hn, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

variable [IsManifold (𝓡∂ 2) ∞ M]

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceDevelopingDualDerivative_exp (κ : M → E) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (k : Fin 2) (x : M) :
    surfaceDevelopingDualDerivative κ k (Real.exp ∘ f) x =
      Real.exp (f x) * surfaceDevelopingDualDerivative κ k f x := by
  have hfx := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hexp := (Real.hasDerivAt_exp (f x)).hasFDerivAt.hasMFDerivAt
  have hprod := hexp.comp x hfx
  rw [surfaceDevelopingDualDerivative, hprod.mfderiv]
  let d : ℝ := surfaceDevelopingDualDerivative κ k f x
  change d * Real.exp (f x) = Real.exp (f x) * d
  exact mul_comm _ _

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceDevelopingDualDerivative_quadraticPhase
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x)) (L : ℝ) (k : Fin 2) (x : M) :
    surfaceDevelopingDualDerivative κ k (surfaceDevelopingQuadraticPhase κ L) x =
      if k = 0 then L * κ x 0 else 0 := by
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let f : M → ℝ := fun x => κ x 0
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f :=
    π.contDiff.contMDiff.comp hκ
  have heq : surfaceDevelopingQuadraticPhase κ L = (L / 2) • (f * f) := by
    funext x
    change (L / 2) * (κ x 0) ^ 2 = (L / 2) * (κ x 0 * κ x 0)
    rw [pow_two]
  rw [heq, surfaceDevelopingDualDerivative_const_smul κ k (L / 2) (hf.mul hf),
    surfaceDevelopingDualDerivative_mul κ k hf hf]
  change (L / 2) * (f x * surfaceDevelopingDualDerivative κ k f x +
    f x * surfaceDevelopingDualDerivative κ k f x) = _
  rw [surfaceDevelopingDualDerivative_apply_coordinate κ hκ hImm]
  split
  · simp [f]
    ring
  · simp

variable {ι : Type*} [T2Space M]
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

/-- Conjugating the shifted first developing derivative replaces its
constant drift by the affine coefficient from the quadratic phase. -/
theorem surfaceDevelopingExpPhaseEnd_conj_first (L b : ℝ) :
    Eψ L * (D 0 + b • (1 : Module.End ℝ V)) * Eψ (-L) = D 0 + A b L := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  let ψ := surfaceDevelopingQuadraticPhase κ L
  let ψm := surfaceDevelopingQuadraticPhase κ (-L)
  have hn : ψm x = -ψ x := by dsimp [ψm, ψ, surfaceDevelopingQuadraticPhase]; ring
  have hprod : Real.exp (ψ x) * Real.exp (ψm x) = 1 := by
    rw [hn, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change Real.exp (ψ x) *
      (surfaceDevelopingDualDerivative κ 0 ((Real.exp ∘ ψm) * f.val) x +
        b * (Real.exp (ψm x) * f.val x)) =
    surfaceDevelopingDualDerivative κ 0 f.val x +
      surfaceDevelopingAffineCoefficient κ b L x * f.val x
  rw [surfaceDevelopingDualDerivative_mul κ 0
    (contMDiff_exp_surfaceDevelopingQuadraticPhase κ hκ (-L)) f.property.1]
  change Real.exp (ψ x) *
      (Real.exp (ψm x) * surfaceDevelopingDualDerivative κ 0 f.val x +
        f.val x * surfaceDevelopingDualDerivative κ 0 (Real.exp ∘ ψm) x +
        b * (Real.exp (ψm x) * f.val x)) = _
  rw [surfaceDevelopingDualDerivative_exp κ
    (contMDiff_surfaceDevelopingQuadraticPhase κ hκ (-L)),
    surfaceDevelopingDualDerivative_quadraticPhase κ hκ hImm]
  simp only [eq_self, ite_true, surfaceDevelopingAffineCoefficient]
  linear_combination (surfaceDevelopingDualDerivative κ 0 f.val x +
    (b - L * κ x 0) * f.val x) * hprod

/-- The second frame derivative is invariant under this conjugation. -/
theorem surfaceDevelopingExpPhaseEnd_conj_second (L : ℝ) :
    Eψ L * D 1 * Eψ (-L) = D 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  let ψ := surfaceDevelopingQuadraticPhase κ L
  let ψm := surfaceDevelopingQuadraticPhase κ (-L)
  have hn : ψm x = -ψ x := by dsimp [ψm, ψ, surfaceDevelopingQuadraticPhase]; ring
  have hprod : Real.exp (ψ x) * Real.exp (ψm x) = 1 := by
    rw [hn, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  change Real.exp (ψ x) * surfaceDevelopingDualDerivative κ 1 ((Real.exp ∘ ψm) * f.val) x =
    surfaceDevelopingDualDerivative κ 1 f.val x
  rw [surfaceDevelopingDualDerivative_mul κ 1
    (contMDiff_exp_surfaceDevelopingQuadraticPhase κ hκ (-L)) f.property.1]
  change Real.exp (ψ x) *
      (Real.exp (ψm x) * surfaceDevelopingDualDerivative κ 1 f.val x +
        f.val x * surfaceDevelopingDualDerivative κ 1 (Real.exp ∘ ψm) x) = _
  rw [surfaceDevelopingDualDerivative_exp κ
    (contMDiff_surfaceDevelopingQuadraticPhase κ hκ (-L)),
    surfaceDevelopingDualDerivative_quadraticPhase κ hκ hImm]
  norm_num
  rw [← mul_assoc, hprod, one_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingExpPhaseEnd_mul_neg
#print axioms PLaplaceGenus.surfaceDevelopingExpPhaseEnd_conj_first
#print axioms PLaplaceGenus.surfaceDevelopingExpPhaseEnd_conj_second
