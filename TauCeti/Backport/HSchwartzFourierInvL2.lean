/-
Backport from Mathlib a7bad5ae, `Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean`:
`SchwartzMap.integral_sesq_fourierInv_fourierInv`, `integral_inner_fourierInv_fourierInv`,
`integral_norm_sq_fourierInv`, `inner_fourierInv_toL2_eq`, `norm_fourierInv_toL2_eq`.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

open Real MeasureTheory MeasureTheory.Measure
open scoped FourierTransform ComplexInnerProductSpace

namespace SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  [CompleteSpace E] [CompleteSpace F]

/-- Plancherel's theorem for Schwartz functions.

Version for the inverse Fourier transform, where the inner product is replaced by a general
sesquilinear form `M`. -/
theorem integral_sesq_fourierInv_fourierInv (f : 𝓢(V, E)) (g : 𝓢(V, F)) (M : E →L⋆[ℂ] F →L[ℂ] G) :
    ∫ ξ, M (𝓕⁻ f ξ) (𝓕⁻ g ξ) = ∫ x, M (f x) (g x) := by
  simpa using (integral_sesq_fourier_eq (𝓕⁻ f) g M).symm

section L2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Plancherel's theorem for Schwartz functions.

Version for the inverse Fourier transform. -/
@[simp] theorem integral_inner_fourierInv_fourierInv (f g : 𝓢(V, H)) :
    ∫ ξ, ⟪𝓕⁻ f ξ, 𝓕⁻ g ξ⟫ = ∫ x, ⟪f x, g x⟫ :=
  integral_sesq_fourierInv_fourierInv f g (innerSL ℂ)

@[simp] theorem integral_norm_sq_fourierInv (f : 𝓢(V, H)) :
    ∫ ξ, ‖𝓕⁻ f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  apply Complex.ofRealLI.injective
  simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using
    integral_inner_fourierInv_fourierInv f f

theorem inner_fourierInv_toL2_eq (f g : 𝓢(V, H)) :
    ⟪(𝓕⁻ f).toLp 2, (𝓕⁻ g).toLp 2⟫ = ⟪f.toLp 2, g.toLp 2⟫ := by simp

@[simp] theorem norm_fourierInv_toL2_eq (f : 𝓢(V, H)) :
    ‖(𝓕⁻ f).toLp 2‖ = ‖f.toLp 2‖ := by
  simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fourierInv_toL2_eq]

end L2

end SchwartzMap
