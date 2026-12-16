import WolffDevelopedFastDivergence
import Proof.WolffJointProfileResidual
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section

open Function Filter Set InnerProductSpace ContinuousLinearMap
open scoped ContDiff Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "D" => E × ℝ

/-- The joint normalized profile covector with the wavelength held fixed. -/
def wolffDevelopedProfileCovector (h : ℝ) (V : ℝ × D → ℝ) (q : D) : E :=
  profileJetCovector h (profileJetOf wolffDevelopedProfileDirection (fun y => V (h,y)) q)

/-- The actual approximate solution after evaluation of the fast phase. -/
def wolffDevelopedProfileFunction (h : ℝ) (V : ℝ × D → ℝ) (x : E) : ℝ :=
  Real.exp (x 0 / h) * V (h, wolffDevelopedFastGraph h x)

/-- The logarithmic conductivity derivative in the developed frame. -/
def wolffDevelopedLogConductivity (γ : E → ℝ) (x : E) (i : Fin 2) : ℝ :=
  fderiv ℝ (Real.log ∘ γ) x (chartAxis i)

theorem fderiv_conductivity_eq_mul_wolffDevelopedLogConductivity
    {γ : E → ℝ} {x : E} (hγ : DifferentiableAt ℝ γ x) (hγpos : 0 < γ x) (i : Fin 2) :
    fderiv ℝ γ x (chartAxis i) = γ x * wolffDevelopedLogConductivity γ x i := by
  unfold wolffDevelopedLogConductivity
  rw [((Real.hasDerivAt_log hγpos.ne').comp_hasFDerivAt x hγ.hasFDerivAt).fderiv]
  change _ = γ x * ((γ x)⁻¹ * fderiv ℝ γ x (chartAxis i))
  rw [← mul_assoc, mul_inv_cancel₀ hγpos.ne', one_mul]

/-- The developed divergence is the fast evaluation of the actual joint
profile residual, with no derivative acting on a pre-evaluated slow error. -/
theorem wolffDevelopedProfile_divergence_eq_jointResidual
    (p : ℝ) {h : ℝ} (hh : 0 < h) (J : E → E)
    (hJ : ContDiff ℝ ∞ J) (V : ℝ × D → ℝ) (hV : ContDiff ℝ ∞ V)
    (γ : E → ℝ) (x : E) (hγ : DifferentiableAt ℝ γ x) (hγpos : 0 < γ x) :
    coordinateDivergence (fun y => (h ^ (1-p) * Real.exp ((p-1)*y 0/h)) •
        (γ y • J (wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h y)))) x =
      γ x * h ^ (-p) * Real.exp ((p-1)*x 0/h) *
        jointProfileResidual p J (wolffDevelopedLogConductivity γ) wolffDevelopedProfileDirection V
          (h, wolffDevelopedFastGraph h x) := by
  let z := wolffDevelopedFastGraph h x
  let U := fun y => V (h,y)
  let A := J ∘ wolffDevelopedProfileCovector h V
  have hU : ContDiff ℝ ∞ U := hV.comp (contDiff_const.prodMk contDiff_id)
  have hY (i : Fin 3) : ContDiff ℝ ∞ (wolffDevelopedProfileDirection i) := contDiff_const
  have hUD (i : Fin 3) : DifferentiableAt ℝ (profileDirection (wolffDevelopedProfileDirection i) U) z :=
    (((hU.fderiv_right (m := ∞) (by simp)).clm_apply (hY i)).differentiable (by simp)) z
  have hZ : ContDiff ℝ ∞ (wolffDevelopedProfileCovector h V) := by
    exact (contDiff_profileJetCovector.comp (contDiff_const.prodMk
      ((contDiff_joint_profileJetOf wolffDevelopedProfileDirection hY V hV).comp
      (contDiff_const.prodMk contDiff_id))))
  have hA : DifferentiableAt ℝ A z := ((hJ.comp hZ).differentiable (by simp)) z
  have hRes := profileResidualJet_eq_directional p h J (wolffDevelopedLogConductivity γ x)
    (Y := wolffDevelopedProfileDirection) (u := U) (x := z)
    (hU.differentiable (by simp) z) hUD (hJ.differentiable (by simp) _)
  have he := coordinateDivergence_wolffDevelopedFastFlux p hh hγ hA
    (wolffDevelopedLogConductivity γ x) (fderiv_conductivity_eq_mul_wolffDevelopedLogConductivity hγ hγpos)
  change coordinateDivergence (fun y => (h ^ (1-p) * Real.exp ((p-1)*y 0/h)) •
      (γ y • A (wolffDevelopedFastGraph h y))) x = _
  rw [he]
  congr 1
  simpa [jointProfileResidual, U, z, A, Function.comp_def, wolffDevelopedProfileCovector,
    wolffDevelopedFastGraph_apply, wolffDevelopedProfileDirection] using hRes.symm

/-- The normalized gradient of the actual developed approximate solution
is precisely the evaluated joint covector. -/
theorem wolffDevelopedProfile_gradient
    {h : ℝ} (hh : 0 < h) (V : ℝ × D → ℝ) (hV : ContDiff ℝ ∞ V) (x : E) :
    gradient (wolffDevelopedProfileFunction h V) x =
      (h⁻¹ * Real.exp (x 0 / h)) • wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h x) := by
  let U := fun y => V (h,y)
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let S := fun y : E => Real.exp (y 0 / h)
  have hU : ContDiff ℝ ∞ U := hV.comp (contDiff_const.prodMk contDiff_id)
  have hUd : DifferentiableAt ℝ U (wolffDevelopedFastGraph h x) := hU.differentiable (by simp) _
  have hF : DifferentiableAt ℝ (U ∘ wolffDevelopedFastGraph h) x :=
    hUd.comp x (wolffDevelopedFastGraph h).differentiableAt
  have hS : HasFDerivAt S ((Real.exp (x 0 / h) * h⁻¹) • L) x := by
    have hfn : (fun y : E => h⁻¹ * L y) = fun y : E => y 0 / h := by
      funext y
      change h⁻¹ * y 0 = y 0 / h
      rw [div_eq_mul_inv, mul_comm]
    have he := (L.hasFDerivAt (x := x)).const_mul h⁻¹
    change HasFDerivAt (fun y : E => h⁻¹ * L y) (h⁻¹ • L) x at he
    rw [hfn] at he
    simpa only [smul_smul] using he.exp
  have hf := hS.mul hF.hasFDerivAt
  have hread (i : Fin 2) :
      gradient (wolffDevelopedProfileFunction h V) x i =
        fderiv ℝ (wolffDevelopedProfileFunction h V) x (chartAxis i) := by
    rw [← inner_gradient_left, chartAxis, EuclideanSpace.inner_basisFun_real]
  ext i
  rw [hread]
  change fderiv ℝ (fun y => S y * (U ∘ wolffDevelopedFastGraph h) y) x (chartAxis i) = _
  have hf' : HasFDerivAt (fun y => S y * (U ∘ wolffDevelopedFastGraph h) y) _ x := hf
  rw [hf'.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    fderiv_wolffDevelopedFastGraph hUd]
  have hZ₀ : wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h x) 0 =
      U (wolffDevelopedFastGraph h x) + h * fderiv ℝ U (wolffDevelopedFastGraph h x) (chartAxis 0, 0) := rfl
  have hZ₁ : wolffDevelopedProfileCovector h V (wolffDevelopedFastGraph h x) 1 =
      fderiv ℝ U (wolffDevelopedFastGraph h x) (0, 1) +
        h * fderiv ℝ U (wolffDevelopedFastGraph h x) (chartAxis 1, 0) := rfl
  fin_cases i <;>
    simp [S, L, PiLp.smul_apply, hZ₀, hZ₁, chartAxis, EuclideanSpace.basisFun_apply] <;>
    field_simp [hh.ne'] <;> ring

#print axioms wolffDevelopedProfile_divergence_eq_jointResidual
#print axioms wolffDevelopedProfile_gradient
end PLaplaceGenus.Wolff
