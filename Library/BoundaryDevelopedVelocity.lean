import BoundaryOutwardDevelopedLoop
import BoundaryPositiveFrames
import BoundaryCirclePeriod

noncomputable section

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Topology TopologicalSpace TauCeti unitInterval
open scoped ContDiff Manifold

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "HS" => 𝓡∂ 2
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IE" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

local instance : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M

/-- The positive boundary parametrization produces the continuous,
periodic developed velocity, spanning the image of its tangent line. -/
theorem exists_developedBoundaryVelocity
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (Q : E₁ → (HS).boundary M) (hQ : ContMDiff IB IB 2 Q)
    (lb : Manifold.OrientationLift IB ((HS).boundary M) (Fin 1))
    (hPos : ∀ y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb) Q y)
    (hPer : Periodic (fun t : ℝ => Q (surfaceBoundaryCoordinate.symm t)) 1) :
    let c (t : ℝ) := Q (surfaceBoundaryCoordinate.symm t)
    let F (t : ℝ) := euclideanTwoToComplex (κ (c t))
    ∃ T : C(I,ℂ), (∀ t, T t = deriv F t) ∧ (∀ t, T t ≠ 0) ∧ T 0 = T 1 ∧
      ∀ t : I, ∀ v : TangentSpace IB (c t),
        ∃ s : ℝ, euclideanTwoToComplex (mfderiv HS IE κ (c t)
          (mfderiv IB HS (Subtype.val : (HS).boundary M → M) (c t) v)) = s • T t := by
  intro c F
  obtain ⟨frame,hFrame,_⟩ := positiveBoundaryParametrization_exists_frames lb
    (fun _ : Unit => Q) (fun _ => hQ) (fun _ => hPos)
  let b (t : ℝ) := frame () (surfaceBoundaryCoordinate.symm t)
  have hC : ContMDiff IR IB 2 c :=
    hQ.comp surfaceBoundaryCoordinate.symm.contDiff.contMDiff
  have hVal : ContMDiff IB HS 2 (Subtype.val : (HS).boundary M → M) :=
    (isImmersion_subtypeVal_boundary (k := 2) M).contMDiff
  have hK : ContMDiff HS IC 2 (euclideanTwoToComplex ∘ κ) :=
    euclideanTwoToComplex.toContinuousLinearEquiv.contDiff.contMDiff.comp (hκ.of_le (by simp))
  have hF : ContDiff ℝ 2 F := contMDiff_iff_contDiff.mp (hK.comp (hVal.comp hC))
  let T : C(I,ℂ) := ⟨fun t => deriv F t,
    (hF.continuous_deriv (by norm_num)).comp continuous_subtype_val⟩
  let V (t : ℝ) (v : TangentSpace IB (c t)) : ℂ :=
    euclideanTwoToComplex (mfderiv HS IE κ (c t)
      (mfderiv IB HS (Subtype.val : (HS).boundary M → M) (c t) v))
  have hV (t : ℝ) : deriv F t = V t (b t (surfaceBoundaryBasis 0)) := by
    obtain ⟨hDiff,hVel⟩ := boundaryParametrization_real_velocity Q t (b t) (hFrame () _)
    obtain ⟨hSurf,hSurfVel⟩ := boundaryCurve_surface_velocity c t hDiff
    let K : ℝ → E := κ ∘ fun u => (c u : M)
    let τ : TangentSpace IR t := (NormedSpace.fromTangentSpace t).symm 1
    have hκD : MDifferentiableAt HS IE κ (c t) := hκ.mdifferentiableAt (by simp)
    have hKD : DifferentiableAt ℝ K t :=
      mdifferentiableAt_iff_differentiableAt.mp (hκD.comp t hSurf)
    have hChain : mfderiv IR IE K t =
        (mfderiv HS IE κ (c t)).comp
          (mfderiv IR HS (fun u => (c u : M)) t) := mfderiv_comp t hκD hSurf
    have hCart : deriv K t =
        (NormedSpace.fromTangentSpace (K t)) (mfderiv IR IE K t τ) := by
      rw [mfderiv_eq_fderiv]
      change deriv K t = (fderiv ℝ K t) 1
      rfl
    have hTan : deriv K t =
        mfderiv HS IE κ (c t)
          (mfderiv IB HS (Subtype.val : (HS).boundary M → M) (c t) (b t (surfaceBoundaryBasis 0))) := by
      calc
        _ = (NormedSpace.fromTangentSpace (K t)) (mfderiv IR IE K t τ) := hCart
        _ = mfderiv HS IE κ (c t) (mfderiv IR HS (fun u => (c u : M)) t τ) :=
          congrArg (fun D : TangentSpace IR t →L[ℝ] TangentSpace IE (K t) =>
            (NormedSpace.fromTangentSpace (K t)) (D τ)) hChain
        _ = _ := congrArg (mfderiv HS IE κ (c t)) (hSurfVel.symm.trans (congrArg
          (mfderiv IB HS (Subtype.val : (HS).boundary M → M) (c t)) hVel))
    let L := euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.hasFDerivAt.comp_hasDerivAt t hKD.hasDerivAt).deriv.trans
      (congrArg euclideanTwoToComplex hTan)
  have hPerF : Periodic F 1 := fun t => congrArg (fun y : (HS).boundary M => euclideanTwoToComplex (κ y)) (hPer t)
  have hEndpoint : deriv F 0 = deriv F 1 := by
    simpa only [zero_add] using (periodic_boundaryDerivative hPerF (hF.differentiable (by norm_num)) 0).symm
  refine ⟨T,fun _ => rfl,fun t => ?_,hEndpoint,?_⟩
  · let L : TangentSpace IB (c t) →L[ℝ] ℂ :=
      euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((mfderiv HS IE κ (c t)).comp (mfderiv IB HS (Subtype.val : (HS).boundary M → M) (c t)))
    have hL : Injective L := euclideanTwoToComplex.injective.comp ((hImm (c t)).comp
      ((isImmersion_subtypeVal_boundary (k := 1) M).mfderiv_injective one_ne_zero (c t)))
    intro hz
    have hZero : L (b t (surfaceBoundaryBasis 0)) = 0 := (hV t).symm.trans hz
    have hFrameZero : b t (surfaceBoundaryBasis 0) = 0 :=
      hL (hZero.trans (L.map_zero).symm)
    exact surfaceBoundaryBasis.ne_zero 0 ((b t).injective (hFrameZero.trans (map_zero (b t)).symm))
  · intro t v
    let w := (b t).symm v
    let s := surfaceBoundaryBasis.repr w 0
    have hw : s • surfaceBoundaryBasis 0 = w := by
      simpa only [Fin.sum_univ_one,s] using surfaceBoundaryBasis.sum_repr w
    refine ⟨s,?_⟩
    change V t v = s • deriv F t
    have hv' : v = s • b t (surfaceBoundaryBasis 0) := by
      have hx := congrArg (b t) hw
      rw [map_smul] at hx
      exact (ContinuousLinearEquiv.apply_symm_apply (b t) v).symm.trans hx.symm
    rw [hV, hv']
    simp only [V,map_smul]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_developedBoundaryVelocity
