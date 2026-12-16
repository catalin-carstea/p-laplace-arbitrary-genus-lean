import WolffIntrinsicDevelopedCovector
import WolffModulatedPhysicalRead

noncomputable section

open Function Filter Set
open scoped ContDiff Manifold Topology Gradient

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The approximate covector in the original developing frame, scaled
at the actual adapted first coordinate. -/
def intrinsicNormalizedBackground (h : ℝ) (κ Φ : M → E) (u : M → ℝ) (x : M) : E :=
  (h * Real.exp (-(Φ x 0 / h))) • WithLp.toLp 2 (developedIntrinsicCovector κ u x)

set_option maxHeartbeats 650000 in
/-- The chart's periodic gradient and the intrinsic background are the
same field. This reading uses the original, unmodulated coframe. -/
theorem intrinsicNormalizedBackground_eq_relativeProfile {p h : ℝ}
    (hp : 1 < p) (hh : 0 < h)
    (κ Φ : M → E) (u : M → ℝ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (b θ : E → ℝ) (V : ℝ × (E × ℝ) → ℝ) (hV : ContDiff ℝ ∞ V)
    {x : M} (hκ : MDifferentiableAt I IE κ x)
    (hΦ : Φ x = euclideanModulatedAdaptation hp h b θ (κ x))
    (hu : u =ᶠ[𝓝 x] wolffDevelopedProfileFunction h V ∘ κ) :
    intrinsicNormalizedBackground h κ Φ u x =
      adaptedRelativeProfileCovector hp b θ V (fun i _ => chartAxis i) (h,κ x,(κ x) 1/h) := by
  let X : E →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hExpo : ContDiff ℝ ∞ (fun y : E => Real.exp (X y / h)) :=
    Real.contDiff_exp.comp (X.contDiff.div_const h)
  have hSlice : ContDiff ℝ ∞ (fun z : E × ℝ => V (h,z)) :=
    hV.comp (contDiff_const.prodMk contDiff_id)
  have hFast : ContDiff ℝ ∞ (fun y : E => V (h,wolffDevelopedFastGraph h y)) :=
    hSlice.comp (wolffDevelopedFastGraph h).contDiff
  have hV' : ContDiff ℝ ∞ (wolffDevelopedProfileFunction h V) := hExpo.mul hFast
  have hGrad := developedIntrinsicCovector_eq_of_eventuallyEq κ hImm u
    (wolffDevelopedProfileFunction h V) hκ (hV'.differentiable (by simp) _) hu
  rw [intrinsicNormalizedBackground,hGrad,WithLp.toLp_ofLp,
    wolffDevelopedProfile_gradient hh V hV,smul_smul,hΦ]
  rw [relativeProfile_at_euclideanModulatedAdaptation hp hh.ne']
  have he :
      (h * Real.exp (-(euclideanModulatedAdaptation hp h b θ (κ x) 0 / h))) *
          (h⁻¹ * Real.exp (κ x 0 / h)) =
        Real.exp ((κ x 0 - euclideanModulatedAdaptation hp h b θ (κ x) 0) / h) := by
    rw [sub_div,sub_eq_add_neg,Real.exp_add]
    calc
      _ = (h * h⁻¹) * (Real.exp (κ x 0 / h) *
          Real.exp (-(euclideanModulatedAdaptation hp h b θ (κ x) 0 / h))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hh.ne',one_mul]
  rw [he,wolffDevelopedProfileCovector,wolffDevelopedFastGraph_apply,
    wolffDevelopedProfileDirection_eq_product]
  rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.intrinsicNormalizedBackground_eq_relativeProfile
