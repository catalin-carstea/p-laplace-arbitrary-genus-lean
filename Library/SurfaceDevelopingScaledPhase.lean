import SurfaceDevelopingPhaseConjugation
import SurfaceDevelopingCarlemanSlab

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 170000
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
local notation "A" => (surfaceDevelopingAffineTestEnd (O := O) κ hκ)

/-- Multiplication by the scaled first derivative of the quadratic phase. -/
def surfaceDevelopingScaledPhaseShift (h L : ℝ) (k : Fin 2) : Module.End ℝ V :=
  if k = 0 then h • A 0 (-L) else 0

/-- Multiplication by the scaled second derivative of the quadratic phase. -/
def surfaceDevelopingScaledPhaseSecond (h L : ℝ) (k l : Fin 2) : Module.End ℝ V :=
  if k = 0 ∧ l = 0 then (h ^ 2 * L) • 1 else 0

variable [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] {ι : Type*}
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hcover : (⋃ i, (c i).innerSource) = univ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (hO : O ⊆ (𝓡∂ 2).interior M)

local notation "D" => (surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hO)
local notation "d" => (surfaceDevelopingScaledPhaseShift (O := O) κ hκ)

theorem surfaceDevelopingScaledPhase_commutator (h L : ℝ) (k l : Fin 2) :
    (h • D k) * d h L l - d h L l * (h • D k) =
      surfaceDevelopingScaledPhaseSecond (M := M) (O := O) h L k l := by
  by_cases hzero : l = 0
  · subst l
    simp only [surfaceDevelopingScaledPhaseShift, surfaceDevelopingScaledPhaseSecond, eq_self,
      and_true, ite_true]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    have hDist (F G : Module.End ℝ V) : h • (h • F) - h • (h • G) = (h ^ 2) • (F - G) := by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      funext x
      change h * (h * (F f).val x) - h * (h * (G f).val x) =
        h ^ 2 * ((F f).val x - (G f).val x)
      ring
    rw [hDist, surfaceDevelopingDualTestEnd_affineCommutator c hc hcover κ hκ hImm hO 0 (-L)]
    by_cases hk : k = 0
    · subst k
      simp only [eq_self, ite_true, neg_neg, smul_smul]
    · simp [hk]
  · simp [surfaceDevelopingScaledPhaseShift, surfaceDevelopingScaledPhaseSecond, hzero]
    exact sub_self (0 : Module.End ℝ V)

theorem surfaceDevelopingExpPhaseEnd_conj_scaled (h L : ℝ) (k : Fin 2) :
    Eψ L * (h • D k) * Eψ (-L) = h • D k - d h L k := by
  have hA : A 0 L = -A 0 (-L) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (0 - L * κ x 0) * f.val x = -((0 - (-L) * κ x 0) * f.val x)
    ring
  have hX : Eψ L * D 0 * Eψ (-L) = D 0 + A 0 L := by
    simpa only [zero_smul, add_zero] using
      surfaceDevelopingExpPhaseEnd_conj_first c hc hcover κ hκ hImm hO L 0
  have hY := surfaceDevelopingExpPhaseEnd_conj_second c hc hcover κ hκ hImm hO L
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  fin_cases k
  · change h • (Eψ L * D 0 * Eψ (-L)) = h • D 0 - d h L 0
    rw [hX, hA]
    simp only [surfaceDevelopingScaledPhaseShift, eq_self, ite_true]
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change h * ((D 0 f).val x + -(A 0 (-L) f).val x) =
      h * (D 0 f).val x - h * (A 0 (-L) f).val x
    ring
  · change h • (Eψ L * D 1 * Eψ (-L)) = h • D 1 - d h L 1
    rw [hY]
    norm_num [surfaceDevelopingScaledPhaseShift]
    exact (sub_zero (h • D 1)).symm

variable [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceDevelopingScaledPhase_bounds
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    (hInj : Injective (surfaceCompactSmoothTestsToLp (O := O) μ))
    (h L T₀ : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L) (hT : 0 ≤ T₀) (hLT : h * L * T₀ ≤ 1)
    (hL₂ : h ^ 2 * L ≤ 1) (hX : ∀ x ∈ O, |κ x 0| ≤ T₀) :
    letI := surfaceCompactSmoothTestsNorm μ hInj
    (∀ k (v : V), ‖d h L k v‖ ≤ ‖v‖) ∧
      (∀ k l (v : V), ‖surfaceDevelopingScaledPhaseSecond h L k l v‖ ≤ ‖v‖) := by
  let _ := surfaceCompactSmoothTestsNorm μ hInj
  let _ := surfaceCompactSmoothTestsInnerProduct μ hInj
  constructor
  · intro k v
    by_cases hk : k = 0
    · rw [surfaceDevelopingScaledPhaseShift, ite_eq_left hk, LinearMap.smul_apply, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hh]
      have hb : ∀ x ∈ O, |surfaceDevelopingAffineCoefficient κ 0 (-L) x| ≤ L * T₀ := by
        intro x hx
        simp only [surfaceDevelopingAffineCoefficient, neg_mul, sub_neg_eq_add, zero_add,
          abs_mul, abs_of_nonneg hL]
        exact mul_le_mul_of_nonneg_left (hX x hx) hL
      have hT₀ : 0 ≤ L * T₀ := mul_nonneg hL hT
      have hbound := surfaceSmoothMultiplyTestEnd_norm_le μ hInj _
        (contMDiff_surfaceDevelopingAffineCoefficient κ hκ 0 (-L)) _ hT₀ hb v
      change h * ‖A 0 (-L) v‖ ≤ ‖v‖
      calc
        _ ≤ h * (L * T₀ * ‖v‖) := mul_le_mul_of_nonneg_left hbound hh
        _ = h * L * T₀ * ‖v‖ := by ring
        _ ≤ ‖v‖ := by simpa using mul_le_mul_of_nonneg_right hLT (norm_nonneg v)
    · simp [surfaceDevelopingScaledPhaseShift, hk]
  · intro k l v
    by_cases hk : k = 0 ∧ l = 0
    · rw [surfaceDevelopingScaledPhaseSecond, ite_eq_left hk, LinearMap.smul_apply,
        one_apply_eq_self, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg h) hL)]
      simpa using mul_le_mul_of_nonneg_right hL₂ (norm_nonneg v)
    · simp [surfaceDevelopingScaledPhaseSecond, hk]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingScaledPhase_commutator
#print axioms PLaplaceGenus.surfaceDevelopingExpPhaseEnd_conj_scaled
#print axioms PLaplaceGenus.surfaceDevelopingScaledPhase_bounds
