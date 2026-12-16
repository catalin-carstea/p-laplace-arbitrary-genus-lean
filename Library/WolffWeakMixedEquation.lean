import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.L2Space
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
  {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- A mixed scalar and divergence datum extends continuously from smooth
tests to the zero-trace Sobolev space. -/
theorem energyFormH1_eq_mixed_of_test
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    (u : W1p μ Ω 2)
    {f : EuclideanSpace ℝ ι → ℝ} {G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 (μ.restrict Ω)) (hG : MemLp G 2 (μ.restrict Ω))
    (hTest : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ μ Ω 2 φ) =
      (∫ x in Ω, f x * φ x ∂μ) - ∫ x in Ω, ⟪G x, ∇ (φ : _ → ℝ) x⟫_ℝ ∂μ)
    (v : W1p0 μ Ω 2) :
    energyFormH1 a 0 0 u v.val =
      (∫ x in Ω, f x * W1p.value v.val x ∂μ) - ∫ x in Ω, ⟪G x, W1p.gradient v.val x⟫_ℝ ∂μ := by
  let L : W1p μ Ω 2 →L[ℝ] ℝ :=
    (innerSL ℝ (hf.toLp f)).comp W1p.valueL - (innerSL ℝ (hG.toLp G)).comp W1p.gradientL
  have hL (z : W1p μ Ω 2) :
      L z = (∫ x in Ω, f x * W1p.value z x ∂μ) - ∫ x in Ω, ⟪G x, W1p.gradient z x⟫_ℝ ∂μ := by
    simp only [L, sub_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, W1p.valueL_apply, W1p.gradientL_apply, MeasureTheory.L2.inner_def]
    congr 1
    · exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx => by simp [hx, mul_comm])
    · exact integral_congr_ae (hG.coeFn_toLp.mono fun x hx => congrArg (fun g => ⟪g, W1p.gradient z x⟫_ℝ) hx)
  have hclosed : IsClosed {z : W1p μ Ω 2 | energyFormH1L hcoeff u z = L z} :=
    isClosed_eq (energyFormH1L hcoeff u).continuous L.continuous
  have hMem := w1p0Submodule_subset_of_isClosed hclosed (fun φ => by
    change energyFormH1L hcoeff u _ = L _
    refine (energyFormH1L_apply hcoeff _ _).trans ((hTest φ).trans ?_)
    rw [hL]
    symm
    congr 1
    · exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) φ).mono fun x hx =>
        congrArg (f x * ·) hx)
    · refine integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := μ) 2 φ).mono fun x hx => ?_)
      rw [W1p.gradient_ofTestFunctionₗ]
      exact congrArg (fun g => ⟪G x, g⟫_ℝ) hx) v.2
  exact (energyFormH1L_apply hcoeff _ _).symm.trans (hMem.trans (hL _))

#print axioms energyFormH1_eq_mixed_of_test

end PLaplaceGenus.Wolff
