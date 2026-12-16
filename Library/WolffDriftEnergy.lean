import WolffDriftIntegration
import TauCeti.Analysis.PDE.DirichletProblem

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Move the distributional drift and mass terms into the scalar
right-hand side of the principal weak energy equation. -/
theorem energyFormH1_eq_scalar_of_mixed_drift
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {a : E → Matrix ι ι ℝ}
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ (μ.restrict Ω))
    (u : W1p μ Ω 2) (H : Lp ℝ 2 (μ.restrict Ω)) {b : E → E} {c : E → ℝ}
    (hb : ContDiff ℝ 1 b)
    (hF : MemLp (fun x => -H x + ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x)
      2 (μ.restrict Ω))
    (hF₀ : MemLp (fun x => -(H x + ((LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap) - c x) *
      W1p.value u x)) 2 (μ.restrict Ω))
    (hMix : ∀ v : W1p0 μ Ω 2, energyFormH1 a 0 0 u v.val =
      (∫ x in Ω, -(H x + (LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap - c x) *
        W1p.value u x) * W1p.value v.val x ∂μ) -
        ∫ x in Ω, ⟪W1p.value u x • b x, W1p.gradient v.val x⟫_ℝ ∂μ)
    (v : W1p0 μ Ω 2) :
    energyFormH1 a 0 0 u v.val =
      ∫ x in Ω, (-H x + ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x) *
        W1p.value v.val x ∂μ := by
  let F (x : E) := -H x + ⟪b x, W1p.gradient u x⟫_ℝ + c x * W1p.value u x
  let F₀ (x : E) := -(H x + (LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap - c x) * W1p.value u x)
  let R (x : E) := ⟪b x, W1p.gradient u x⟫_ℝ + W1p.value u x * LinearMap.trace ℝ E (fderiv ℝ b x).toLinearMap
  let f := hF.toLp F
  have hFae := hF.coeFn_toLp
  refine ((forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff f u).2 (fun φ => ?_) v).trans ?_
  · let q := W1p.ofTestFunctionₗ μ Ω 2 φ
    rw [show energyFormH1 a (fun _ => 0) (fun _ => 0) u q = energyFormH1 a 0 0 u q from rfl,
      hMix ⟨q, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩]
    change (∫ x in Ω, F₀ x * W1p.value q x ∂μ) -
      (∫ x in Ω, ⟪W1p.value u x • b x, W1p.gradient q x⟫_ℝ ∂μ) =
      ∫ x in Ω, f x * φ x ∂μ
    have hD : (∫ x in Ω, ⟪W1p.value u x • b x, W1p.gradient q x⟫_ℝ ∂μ) =
        -∫ x in Ω, φ x * R x ∂μ := by
      calc
        _ = ∫ x in Ω, ⟪W1p.value u x • b x, ∇ (φ : E → ℝ) x⟫_ℝ ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := μ) 2 φ] with x hx
          change ⟪W1p.value u x • b x, W1p.gradient (W1p.ofTestFunctionₗ μ Ω 2 φ) x⟫_ℝ = _
          rw [W1p.gradient_ofTestFunctionₗ, hx]
        _ = _ := by
          rw [φ.setIntegral_inner_gradient_eq_integral_inner_gradient _ φ.tsupport_subset,
            integral_inner_drift_mul_gradient_eq_neg u hb φ]
          congr 1
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            change φ x * R x = 0
            rw [show φ x = 0 from φ.zero_on_compl hx, zero_mul]).symm
    have hVal := W1p.value_ofTestFunctionₗ_ae (p := 2) (mu := μ) φ
    have hF₀I : Integrable (fun x => F₀ x * φ x) (μ.restrict Ω) :=
      (hF₀.integrable_mul (Lp.memLp (W1p.value q))).congr
        (hVal.mono fun x hx => congrArg (F₀ x * ·) hx)
    have hFI : Integrable (fun x => F x * φ x) (μ.restrict Ω) :=
      (hF.integrable_mul (Lp.memLp (W1p.value q))).congr
        (hVal.mono fun x hx => congrArg (F x * ·) hx)
    have hFR (x : E) : φ x * R x = F x * φ x - F₀ x * φ x := by
      dsimp only [R, F, F₀]
      ring
    have hRI : Integrable (fun x => φ x * R x) (μ.restrict Ω) :=
      (hFI.sub hF₀I).congr (Filter.Eventually.of_forall fun x => (hFR x).symm)
    rw [hD, sub_neg_eq_add,
      integral_congr_ae (hVal.mono fun x hx => congrArg (F₀ x * ·) hx),
      ← integral_add hF₀I hRI]
    refine integral_congr_ae ?_
    filter_upwards [hFae] with x hx
    change F₀ x * φ x + φ x * R x = f x * φ x
    rw [hFR, hx]
    ring
  · exact integral_congr_ae (hFae.mono fun x hx => congrArg (fun y => y * W1p.value v.val x) hx)

#print axioms energyFormH1_eq_scalar_of_mixed_drift

end PLaplaceGenus.Wolff
