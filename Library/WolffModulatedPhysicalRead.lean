import Proof.WolffActualPrincipalJets
import Proof.WolffModulatedNormalizedResidual
import WolffAdaptedPzeroForcingRead

noncomputable section

open Function Set Matrix WithLp Filter
open scoped ContDiff Matrix Topology Gradient

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

theorem wolffDevelopedAdaptedMap_eq_euclidean {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0)
    (b θ : Plane → ℝ) :
    wolffDevelopedAdaptedMap hp h b θ = euclideanModulatedAdaptation hp h b θ := by
  funext x
  have hs : (x 1 + h * θ x) / h = x 1/h + θ x := by
    rw [add_div,mul_comm h,mul_div_cancel_right₀ _ hh]
  unfold wolffDevelopedAdaptedMap euclideanModulatedAdaptation adaptedCoordinates
  change toLp 2 (![x 0 + h*b x + h*Real.log (amplitude hp (x 1/h + θ x)),
    (-h / Real.sqrt (p-1)) * phase hp (x 1/h + θ x)] : Covector) =
    toLp 2 (![x 0 + h*b x + h*Real.log (amplitude hp ((x 1 + h*θ x)/h)),
    (-h / Real.sqrt (p-1)) * phase hp ((x 1 + h*θ x)/h)] : Covector)
  rw [hs]

theorem wolffDevelopedProfileDirection_eq_product :
    wolffDevelopedProfileDirection = profileProductDirections (fun i _ => chartAxis i) := by
  funext i
  fin_cases i <;> rfl

/-- The exact physical background covector is the relative profile
covector used in the principal matrix estimates. -/
theorem wolffAdaptedBackgroundCovector_eq_relativeProfile {p h : ℝ} (hp : 1 < p) (hh : 0 < h)
    (b θ : Plane → ℝ) (V : ℝ × (Plane × ℝ) → ℝ) (hV : ContDiff ℝ ∞ V)
    {U : Plane → ℝ} {a : Plane → Plane} {P : Plane → Mat₂} {x : Plane}
    (hU : DifferentiableAt ℝ U (wolffDevelopedAdaptedMap hp h b θ x))
    (hUread : U ∘ wolffDevelopedAdaptedMap hp h b θ =ᶠ[𝓝 x] wolffDevelopedProfileFunction h V)
    (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ)
    (hP : P (wolffDevelopedAdaptedMap hp h b θ x) =
      euclideanJacobian (fderiv ℝ (wolffDevelopedAdaptedMap hp h b θ) x))
    (ha : a (wolffDevelopedAdaptedMap hp h b θ x) =
      (h * Real.exp (-(wolffDevelopedAdaptedMap hp h b θ x 0 / h))) •
      toLp 2 ((P (wolffDevelopedAdaptedMap hp h b θ x))ᵀ *ᵥ
        ofLp (gradient U (wolffDevelopedAdaptedMap hp h b θ x)))) :
    a (wolffDevelopedAdaptedMap hp h b θ x) =
      adaptedRelativeProfileCovector hp b θ V (fun i _ => chartAxis i) (h,x,x 1/h) := by
  have hΦ : DifferentiableAt ℝ (wolffDevelopedAdaptedMap hp h b θ) x :=
    (contDiff_wolffDevelopedAdaptedMap hp h b θ hb hθ).differentiable (by simp) x
  rw [wolffAdaptedBackgroundCovector_of_profile hh V hV hU hΦ hUread hP ha]
  rw [relativeProfile_at_euclideanModulatedAdaptation hp hh.ne',
    wolffDevelopedAdaptedMap_eq_euclidean hp hh.ne',
    wolffDevelopedFastGraph_apply, wolffDevelopedProfileCovector,
    wolffDevelopedProfileDirection_eq_product]
  rfl

/-- The physical background forcing on an inverse chart equals the
fast evaluation of the normalized joint residual. -/
theorem wolffAdaptedPzeroRead_eq_fast_normalizedResidual
    {p h : ℝ} (hp : 1 < p)
    (b θ : Plane → ℝ) (J : Plane → Plane) (V : ℝ × (Plane × ℝ) → ℝ) (γ : Plane → ℝ)
    (β : Plane → Plane) (P : Plane → Mat₂) {x : Plane}
    {σ : ℝ × (Plane × ℝ) → ℝ}
    (hInv : wolffDevelopedAdaptedMap hp h b θ (β x) = x)
    (hP : P x = modulatedAdaptedJointJacobian hp θ (slowModulationJacobian b θ) (h,β x,(β x) 1/h))
    (hh : h ≠ 0)
    (hσ : σ (h,β x,(β x) 1/h) =
      Real.exp ((p-1)*((β x) 0 - euclideanModulatedAdaptation hp h b θ (β x) 0)/h) /
        (Real.sqrt (p-1) * (modulatedAdaptedJointJacobian hp θ
          (slowModulationJacobian b θ) (h,β x,(β x) 1/h)).det)) :
    wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J V γ β P x =
      (σ * jointProfileResidual p J (wolffDevelopedLogConductivity γ) wolffDevelopedProfileDirection V)
        (h, fastPhaseGraph Y h (β x)) := by
  change _ = σ (h,wolffDevelopedFastGraph h (β x)) *
    jointProfileResidual p J (wolffDevelopedLogConductivity γ) wolffDevelopedProfileDirection V
      (h,wolffDevelopedFastGraph h (β x))
  have hΦ : euclideanModulatedAdaptation hp h b θ (β x) = x :=
    (congrFun (wolffDevelopedAdaptedMap_eq_euclidean hp hh b θ) (β x)).symm.trans hInv
  simp only [wolffAdaptedPzeroRead, wolffDevelopedFastGraph_apply, hσ, hΦ, hP]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wolffAdaptedBackgroundCovector_eq_relativeProfile
#print axioms PLaplaceGenus.Wolff.wolffAdaptedPzeroRead_eq_fast_normalizedResidual
