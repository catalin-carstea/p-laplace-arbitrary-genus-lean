import WolffDevelopingCorrectedC1

noncomputable section

open Function Set
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "I" => 𝓡∂ 2

/-- The physical exponential reconstruction preserves C¹ at fixed wavelength. -/
theorem contMDiffOn_one_exponential_reconstruction
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    {D : Set M} {f u₀ X : M → ℝ} {h : ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f D)
    (hu₀ : ContMDiffOn I 𝓘(ℝ, ℝ) 1 u₀ D)
    (hX : ContMDiffOn I 𝓘(ℝ, ℝ) 1 X D) :
    ContMDiffOn I 𝓘(ℝ, ℝ) 1 (fun y => u₀ y + Real.exp (X y / h) * f y) D := by
  have hDiv : ContMDiffOn I 𝓘(ℝ, ℝ) 1 (fun y => X y / h) D := hX.div_const h
  have hE : ContDiff ℝ 1 Real.exp := Real.contDiff_exp
  have hExp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 Real.exp := hE.contMDiff
  exact hu₀.add ((hExp.comp_contMDiffOn hDiv).mul hf)

#print axioms contMDiffOn_one_exponential_reconstruction
end PLaplaceGenus.Wolff
