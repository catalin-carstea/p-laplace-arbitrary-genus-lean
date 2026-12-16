import WolffAffineDilation
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

noncomputable section

set_option maxHeartbeats 5750000
set_option synthInstance.maxHeartbeats 184000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

local notation "G" => (E →L[ℝ] ℝ)

/-- The Lebesgue test expression for the divergence-form principal part
and the first-order and zeroth-order terms. -/
def divergenceTestExpression (Aₜ : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ)
    (φ : E → ℝ) (x : E) : ℝ :=
  coordinateDivergence (fun y => Aₜ y (fderiv ℝ φ y)) x -
    coordinateDivergence (fun y => φ y • b y) x + c x * φ x

theorem divergenceTestExpression_affineDilation
    (Aₜ : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ)
    (x₀ : E) (h : ℝ) (hh : h ≠ 0) (η : E → ℝ) (x : E) :
    let T := affineDilation x₀ h
    let φ := η ∘ affineUndilation x₀ h
    divergenceTestExpression (Aₜ ∘ T) (fun y => h • b (T y)) (fun y => h ^ 2 * c (T y)) η x =
      h ^ 2 * divergenceTestExpression Aₜ b c φ (T x) := by
  intro T φ
  have hφ : ∀ y, φ (T y) = η y := fun y => congrArg η (affineUndilation_leftInverse x₀ hh y)
  have hη : φ ∘ T = η := funext hφ
  let U (y : E) := Aₜ y (fderiv ℝ φ y)
  let W (y : E) := φ y • b y
  have hPrincipal : (fun y => (Aₜ ∘ T) y (fderiv ℝ η y)) = fun y => h • (U ∘ T) y := by
    funext y
    rw [← hη, fderiv_comp_affineDilation]
    change Aₜ (T y) (h • fderiv ℝ φ (T y)) = h • Aₜ (T y) (fderiv ℝ φ (T y))
    exact map_smul _ _ _
  have hDrift : (fun y => η y • (h • b (T y))) = fun y => h • (W ∘ T) y := by
    funext y
    change η y • (h • b (T y)) = h • (φ (T y) • b (T y))
    rw [hφ, smul_comm]
  rw [divergenceTestExpression, divergenceTestExpression, hPrincipal, hDrift,
    coordinateDivergence_const_smul, coordinateDivergence_const_smul,
    coordinateDivergence_comp_affineDilation, coordinateDivergence_comp_affineDilation,
    hφ]
  change h * (h * coordinateDivergence U (T x)) - h * (h * coordinateDivergence W (T x)) +
      h ^ 2 * c (T x) * η x =
      h ^ 2 * (coordinateDivergence U (T x) - coordinateDivergence W (T x) + c (T x) * η x)
  ring

/-- Restrict a distributional solution to a chart ball and rescale it.
The principal coefficient is composed with the affine chart dilation,
the drift gains h, and the zeroth-order term and forcing gain h². -/
theorem affineDilation_distributionalEquation
    (Aₜ : E → G →L[ℝ] E) (b : E → E) (c w F : E → ℝ)
    (x₀ : E) (h : ℝ) (hh : h ≠ 0) (Ω : Set E) (hΩ : MeasurableSet Ω)
    (hW : MemLp w 2 ((volume : Measure E).restrict (affineDilation x₀ h '' Ω)))
    (hF : MemLp F 2 ((volume : Measure E).restrict (affineDilation x₀ h '' Ω)))
    (hEquation : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ affineDilation x₀ h '' Ω →
      (∫ y in affineDilation x₀ h '' Ω, w y * divergenceTestExpression Aₜ b c φ y) =
        ∫ y in affineDilation x₀ h '' Ω, F y * φ y) :
    let T := affineDilation x₀ h
    let Aₜh := Aₜ ∘ T
    let bh := fun y => h • b (T y)
    let ch := fun y => h ^ 2 * c (T y)
    let wh := w ∘ T
    let Fh := fun y => h ^ 2 * F (T y)
    MemLp wh 2 ((volume : Measure E).restrict Ω) ∧
      MemLp Fh 2 ((volume : Measure E).restrict Ω) ∧
      ∀ η : E → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ω →
        (∫ x in Ω, wh x * divergenceTestExpression Aₜh bh ch η x) = ∫ x in Ω, Fh x * η x := by
  intro T Aₜh bh ch wh Fh
  refine ⟨memLp_affineDilation x₀ h hh Ω hΩ hW,
    (memLp_affineDilation x₀ h hh Ω hΩ hF).const_mul (h ^ 2), ?_⟩
  intro η hη hηs
  let U := affineUndilation x₀ h
  let φ := η ∘ U
  have hφ : ContDiff ℝ ∞ φ := hη.comp (contDiff_affineUndilation x₀ h)
  have hS : tsupport φ ⊆ U ⁻¹' tsupport η := by
    apply closure_minimal _ ((isClosed_tsupport η).preimage
      (contDiff_affineUndilation x₀ h).continuous)
    intro y hy
    exact subset_tsupport η hy
  have hφs : tsupport φ ⊆ T '' Ω := by
    intro y hy
    exact ⟨U y, hηs (hS hy), affineUndilation_rightInverse x₀ hh y⟩
  have hEq := hEquation φ hφ hφs
  rw [setIntegral_affineDilation x₀ h hh Ω hΩ, setIntegral_affineDilation x₀ h hh Ω hΩ,
    ← integral_const_mul, ← integral_const_mul] at hEq
  have hφT (x : E) : φ (T x) = η x := congrArg η (affineUndilation_leftInverse x₀ hh x)
  have hL (x : E) : wh x * divergenceTestExpression Aₜh bh ch η x =
      h ^ 2 * (w (T x) * divergenceTestExpression Aₜ b c φ (T x)) := by
    have hx := divergenceTestExpression_affineDilation Aₜ b c x₀ h hh η x
    change divergenceTestExpression Aₜh bh ch η x =
      h ^ 2 * divergenceTestExpression Aₜ b c φ (T x) at hx
    rw [hx]
    change w (T x) * _ = _
    ring
  have hR (x : E) : Fh x * η x = h ^ 2 * (F (T x) * φ (T x)) := by
    rw [hφT]
    change (h ^ 2 * F (T x)) * η x = _
    ring
  simp_rw [hL, hR]
  exact hEq

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.divergenceTestExpression_affineDilation
#print axioms PLaplaceGenus.Wolff.affineDilation_distributionalEquation
