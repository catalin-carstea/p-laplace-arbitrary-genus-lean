import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Wkp.Laplacian
import Mathlib.MeasureTheory.Function.L2Space
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal Distributions Gradient InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E}
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 3200000 in
/-- The weak Hessian integration by parts tested against any W¹,²₀
potential, by closure from compactly supported smooth tests. -/
theorem integral_gradient_inner_eq_neg_weakHessian_trace
    (u : Wkp μ Ω 2 2) (v : W1p μ Ω 2) (hv : v ∈ w1p0Submodule μ Ω 2) :
    let a := (W1p.gradient (Wkp.firstOrder 1 u) : E → E)
    let tr := fun x => traceCLM ℝ E (Wkp.iteratedGradient 1 u x)
    (∫ x in (Ω : Set E), ⟪W1p.gradient v x, a x⟫_ℝ ∂μ) =
      -(∫ x in (Ω : Set E), W1p.value v x * tr x ∂μ) := by
  intro a tr
  let ν := μ.restrict (Ω : Set E)
  let g := W1p.gradient (Wkp.firstOrder 1 u)
  let D := Wkp.iteratedGradient 1 u
  let T := (traceCLM ℝ E).compLpL 2 ν D
  let F (w : W1p μ Ω 2) := inner ℝ (W1p.gradient w) g
  let G (w : W1p μ Ω 2) := -(inner ℝ (W1p.value w) T)
  have hG (w : W1p μ Ω 2) : G w = -(∫ x, W1p.value w x * tr x ∂ν) := by
    change -(inner ℝ (W1p.value w) T) = _
    rw [L2.inner_def]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [(traceCLM ℝ E).coeFn_compLpL D] with x hx
    change inner ℝ (W1p.value w x) (T x) = _
    rw [hx]
    exact mul_comm _ _
  have hFc : Continuous F :=
    (W1p.gradientL (mu := μ) (Omega := Ω) (p := 2)).continuous.inner continuous_const
  have hGc : Continuous G :=
    ((W1p.valueL (mu := μ) (Omega := Ω) (p := 2)).continuous.inner continuous_const).neg
  have hClosed : IsClosed {w : W1p μ Ω 2 | F w = G w} := isClosed_eq hFc hGc
  have hA : HasWeakFDerivOn μ Ω a D := by
    simpa only [a, D, Wkp.gradient_firstOrder_one] using Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  have hAll : v ∈ {w : W1p μ Ω 2 | F w = G w} :=
    w1p0Submodule_subset_of_isClosed hClosed (fun φ => by
      let w := W1p.ofTestFunctionₗ μ Ω 2 φ
      change F w = G w
      rw [hG, show F w = ∫ x, inner ℝ (W1p.gradient w x) (a x) ∂ν from L2.inner_def _ _]
      have hwG : (W1p.gradient w : E → E) =ᵐ[ν] ∇ (φ : E → ℝ) := by
        dsimp only [w]
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae 2 φ
      have hwV := W1p.value_ofTestFunctionₗ_ae (mu := μ) (p := 2) φ
      have hIBP := hA.integral_inner_gradient_eq_neg_integral_smul_trace φ
      have hvg (x : E) (hx : x ∉ (Ω : Set E)) : inner ℝ (∇ (φ : E → ℝ) x) (a x) = 0 := by
        rw [gradient, fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)), map_zero, inner_zero_left]
      have hvt (x : E) (hx : x ∉ (Ω : Set E)) : (φ : E → ℝ) x * tr x = 0 := by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)), zero_mul]
      change (∫ x, ⟪∇ (φ : E → ℝ) x, a x⟫_ℝ ∂μ) = -(∫ x, φ x * tr x ∂μ) at hIBP
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvg,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hvt] at hIBP
      exact (integral_congr_ae (hwG.mono fun x hx => congrArg (fun y => inner ℝ y (a x)) hx)).trans
        (hIBP.trans (congrArg Neg.neg (integral_congr_ae (hwV.mono fun x hx =>
          congrArg (· * tr x) hx))).symm)) hv
  change F v = G v at hAll
  rw [hG, show F v = ∫ x, inner ℝ (W1p.gradient v x) (a x) ∂ν from L2.inner_def _ _] at hAll
  exact hAll

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_gradient_inner_eq_neg_weakHessian_trace
