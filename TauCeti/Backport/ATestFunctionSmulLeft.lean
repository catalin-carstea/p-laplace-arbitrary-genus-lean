-- Backport of `TestFunction.smulLeftCLM` and its API from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- (`Mathlib/Analysis/Distribution/TestFunction.lean`, section `smul`), absent from the project's
-- Mathlib 2ddf59c8, which only has `TestFunction.bilinLeftCLM`.
module

public import Mathlib.Analysis.Distribution.TestFunction

@[expose] public section

namespace TestFunction

open Function Set TopologicalSpace
open scoped Distributions

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {n : ℕ∞}
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace 𝕜 F₁]

section smul

variable [NormedAlgebra ℝ 𝕜]

variable (F₁ Ω) in
open scoped Classical in
/-- The map `f ↦ (x ↦ g x • f x)` as a continuous `𝕜`-linear map on test functions,
where `g` is a C^n function. Takes junk value 0 if `g` is not C^n. -/
noncomputable def smulLeftCLM (n : ℕ∞) (g : E → 𝕜) : 𝓓^{n}(Ω, F₁) →L[𝕜] 𝓓^{n}(Ω, F₁) :=
  if hg : ContDiff ℝ n g then
    bilinLeftCLM (ContinuousLinearMap.lsmul 𝕜 𝕜).flip hg
  else 0

theorem smulLeftCLM_apply {g : E → 𝕜} (hg : ContDiff ℝ n g) (f : 𝓓^{n}(Ω, F₁)) :
    smulLeftCLM Ω F₁ n g f = fun x ↦ g x • f x := by
  simp [smulLeftCLM, hg]

@[simp]
theorem smulLeftCLM_apply_apply {g : E → 𝕜} (hg : ContDiff ℝ n g) (f : 𝓓^{n}(Ω, F₁)) (x : E) :
    smulLeftCLM Ω F₁ n g f x = g x • f x := by
  simp [smulLeftCLM_apply hg]

@[simp]
theorem smulLeftCLM_smulLeftCLM_apply {g₁ g₂ : E → 𝕜} (hg₁ : ContDiff ℝ n g₁)
    (hg₂ : ContDiff ℝ n g₂) (f : 𝓓^{n}(Ω, F₁)) :
    smulLeftCLM Ω F₁ n g₁ (smulLeftCLM Ω F₁ n g₂ f) = smulLeftCLM Ω F₁ n (g₁ * g₂) f := by
  ext x
  simp [Pi.mul_def, hg₁, hg₂, hg₁.mul hg₂, smul_smul]

theorem smulLeftCLM_compL_smulLeftCLM {g₁ g₂ : E → 𝕜} (hg₁ : ContDiff ℝ n g₁)
    (hg₂ : ContDiff ℝ n g₂) :
    smulLeftCLM Ω F₁ n g₁ ∘L smulLeftCLM Ω F₁ n g₂ = smulLeftCLM Ω F₁ n (g₁ * g₂) := by
  ext1 f
  exact smulLeftCLM_smulLeftCLM_apply hg₁ hg₂ f

theorem smulLeftCLM_add {g₁ g₂ : E → 𝕜} (hg₁ : ContDiff ℝ n g₁)
    (hg₂ : ContDiff ℝ n g₂) :
    smulLeftCLM Ω F₁ n (g₁ + g₂) = smulLeftCLM Ω F₁ n g₁ + smulLeftCLM Ω F₁ n g₂ := by
  ext f x
  simp [Pi.add_def, hg₁, hg₂, hg₁.add hg₂, add_smul]

theorem smulLeftCLM_sub {g₁ g₂ : E → 𝕜} (hg₁ : ContDiff ℝ n g₁)
    (hg₂ : ContDiff ℝ n g₂) :
    smulLeftCLM Ω F₁ n (g₁ - g₂) = smulLeftCLM Ω F₁ n g₁ - smulLeftCLM Ω F₁ n g₂ := by
  ext f x
  simp [Pi.sub_def, hg₁, hg₂, hg₁.sub hg₂, sub_smul]

theorem smulLeftCLM_neg {g : E → 𝕜} (hg : ContDiff ℝ n g) :
    smulLeftCLM Ω F₁ n (-g) = -smulLeftCLM Ω F₁ n g := by
  ext f x
  simp [Pi.neg_def, hg, hg.neg, neg_smul]

end smul

end TestFunction
