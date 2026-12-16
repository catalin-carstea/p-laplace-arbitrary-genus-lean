import WolffIntrinsicAdaptedOrientation
import WolffIntrinsicPhysicalCoefficients
import WolffModulatedPhysicalRead
import Proof.WolffParametricAdaptedJacobian
import Proof.WolffActualPrincipalJets

noncomputable section

set_option maxHeartbeats 950000

open Function Filter Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Matrix Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The adapted differential and normalized background use the exact
prepared scalar and coordinate germs. -/
theorem intrinsicAdaptedRead_eq_modulated_from_germs {p h : ℝ}
    (hp : 1 < p) (hh : 0 < h)
    (κ Φ : M → E) (u : M → ℝ) {x : M}
    (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (hΦ : ContMDiff HS IE ∞ Φ)
    (b θ : ℝ × E → ℝ) (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ)
    (V : ℝ × (E × ℝ) → ℝ) (hV : ContDiff ℝ ∞ V)
    (hU : u =ᶠ[𝓝 x] wolffDevelopedProfileFunction h V ∘ κ)
    (hGerm : Φ =ᶠ[𝓝 x] euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h) ∘ κ)
    : intrinsicAdaptedJacobian κ Φ x = parametricAdaptedJacobian hp b θ (h,κ x,κ x 1/h) ∧
    intrinsicNormalizedBackground h κ Φ u x =
      adaptedRelativeProfileCovector hp (b.curry h) (θ.curry h) V
        (fun i _ => chartAxis i) (h,κ x,κ x 1/h) := by
  let F := euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h)
  let Q := parametricAdaptedJacobian hp b θ (h,κ x,κ x 1/h)
  let a := adaptedRelativeProfileCovector hp (b.curry h) (θ.curry h) V
    (fun i _ => chartAxis i) (h,κ x,κ x 1/h)
  have hDer := hasFDerivAt_parametricAdaptedJacobian hp hh.ne' b θ hb hθ (κ x)
  have hDF : euclideanJacobian (fderiv ℝ F (κ x)) = Q := by
    change euclideanJacobian (fderiv ℝ
      (euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h)) (κ x)) = Q
    rw [hDer.fderiv,euclideanJacobian_matrixOperator]
  have hQ : intrinsicAdaptedJacobian κ Φ x = Q :=
    (intrinsicAdaptedJacobian_eq_of_germ κ Φ hκ hImm hΦ F hDer.differentiableAt hGerm).trans hDF
  have hA : intrinsicNormalizedBackground h κ Φ u x = a :=
    intrinsicNormalizedBackground_eq_relativeProfile hp hh κ Φ u hImm
      (b.curry h) (θ.curry h) V hV (hκ.mdifferentiableAt (by simp)) hGerm.self_of_nhds hU
  exact ⟨hQ,hA⟩

/-- The actual intrinsic principal equals the coefficient estimated in
the moving chart wherever the normalized background is in its annulus. -/
theorem intrinsicPhysicalPrincipal_eq_modulated_from_germs {p h : ℝ}
    (hp : 1 < p) (hh : 0 < h)
    (κ Φ : M → E) (u : M → ℝ) {x : M}
    (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (hΦ : ContMDiff HS IE ∞ Φ)
    (b θ : ℝ × E → ℝ) (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ)
    (V : ℝ × (E × ℝ) → ℝ) (hV : ContDiff ℝ ∞ V)
    (hU : u =ᶠ[𝓝 x] wolffDevelopedProfileFunction h V ∘ κ)
    (hGerm : Φ =ᶠ[𝓝 x] euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h) ∘ κ)
    (β : E → E) (hβ : β (Φ x) = κ x)
    {r : ℝ} (hr : 0 < r) (J : E → E)
    (hJ : ∀ a, r < ‖a‖ → J =ᶠ[𝓝 a] radialPFlux p)
    (hAnn : r < ‖adaptedRelativeProfileCovector hp (b.curry h) (θ.curry h) V
      (fun i _ => chartAxis i) (h,κ x,κ x 1/h)‖) :
    intrinsicPhysicalPrincipal (Real.sqrt (p-1)) h J κ Φ u x =
      modulatedPrincipalCoefficient hp (b.curry h) (θ.curry h) V
        (fun i _ => chartAxis i) h β (Φ x) := by
  let Q := parametricAdaptedJacobian hp b θ (h,κ x,κ x 1/h)
  let a := adaptedRelativeProfileCovector hp (b.curry h) (θ.curry h) V
    (fun i _ => chartAxis i) (h,κ x,κ x 1/h)
  obtain ⟨hQ,hA⟩ :=
    intrinsicAdaptedRead_eq_modulated_from_germs hp hh κ Φ u hκ hImm hΦ b θ hb hθ V hV hU hGerm
  have hC : intrinsicPhysicalPrincipal (Real.sqrt (p-1)) h J κ Φ u x =
      (Real.sqrt (p-1) * Q.det)⁻¹ •
        (Q * euclideanJacobian (fderiv ℝ (radialPFlux p) a) * Qᵀ) :=
    intrinsicPhysicalPrincipal_eq_read p (Real.sqrt (p-1)) h r hr J hJ κ Φ u Q a hQ hA hAnn
  have hFast : fastPhaseGraph (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) h (κ x) =
      (κ x,κ x 1/h) := by
    change (κ x,h⁻¹ * κ x 1) = _
    rw [div_eq_mul_inv,mul_comm (κ x 1)]
  rw [hC]
  unfold modulatedPrincipalCoefficient
  rw [hβ,hFast]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.intrinsicAdaptedRead_eq_modulated_from_germs

#print axioms PLaplaceGenus.Wolff.intrinsicPhysicalPrincipal_eq_modulated_from_germs
