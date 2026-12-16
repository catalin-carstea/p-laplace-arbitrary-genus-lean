import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Wkp.Density
import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace Laplacian
open scoped ENNReal InnerProductSpace Distributions ContDiff LineDeriv Gradient

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Vol" => (volume : Measure E)
local notation "ν" => (Measure.restrict (volume : Measure E) ((⊤ : Opens E) : Set E))
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- A Cartesian entry of a weak Hessian as a continuous linear map. -/
def weakHessianEntry (v w : E) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ E v)

set_option maxHeartbeats 950000 in
theorem weakHessianEntry_test_eq_secondSchwartz
    (v w : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    let s := φ.hasCompactSupport.toSchwartzMap φ.contDiff
    ((weakHessianEntry v w).compLpL 2 ν
      (Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := Vol) (p := 2) 2 φ)) : E → ℝ) =ᵐ[Vol]
        fun x => ∂_{v} (∂_{w} s) x := by
  intro s
  have hread := (weakHessianEntry v w).coeFn_compLpL
    (Wkp.iteratedGradient 1 (Wkp.ofTestFunctionₗ (mu := Vol) (p := 2) 2 φ))
  have hg := iteratedGradientTestFunctionLp_apply_ae (mu := Vol) 2 1 φ
  have hr : Vol ≤ ν := by simp only [Opens.coe_top, Measure.restrict_univ, le_rfl]
  filter_upwards [hread.filter_mono (ae_mono hr), hg.filter_mono (ae_mono hr)] with x hx hφx
  rw [hx, Wkp.iteratedGradient_ofTestFunctionₗ 1 φ, hφx, iteratedGradientTestFunction_def,
    iteratedGradientChain_succ, iteratedGradientChain_zero]
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hS : ⇑(∂_{w} s : SchwartzMap E ℝ) = fun y => fderiv ℝ (φ : E → ℝ) y w := by
    funext y
    exact SchwartzMap.lineDerivOp_apply_eq_fderiv w s y
  rw [hS]
  have hd₁ : DifferentiableAt ℝ (fderiv ℝ (φ : E → ℝ)) x :=
    ((φ.contDiff.fderiv_right (by simp) : ContDiff ℝ 1 (fderiv ℝ (φ : E → ℝ))).differentiable one_ne_zero) x
  have hEntry := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd₁.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ (φ : E → ℝ) y w) x =
    (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x) at hEntry
  rw [hEntry]
  change inner ℝ w (fderiv ℝ (∇ (φ : E → ℝ)) x v) =
    fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x v w
  change inner ℝ w (fderiv ℝ ((toDual ℝ E).symm ∘ fderiv ℝ (φ : E → ℝ)) x v) = _
  have hdual := (((toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt).comp x hd₁.hasFDerivAt).fderiv
  change fderiv ℝ ((toDual ℝ E).symm ∘ fderiv ℝ (φ : E → ℝ)) x = _ at hdual
  rw [hdual]
  change inner ℝ w ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ (φ : E → ℝ)) x v)) = _
  rw [show inner ℝ w _ = inner ℝ _ w from real_inner_comm _ _, toDual_symm_apply]

end PLaplaceGenus

#print axioms PLaplaceGenus.weakHessianEntry_test_eq_secondSchwartz
