import WolffIntrinsicAdaptedJacobian
import WolffDevelopedMetricFluxTransport

noncomputable section

set_option maxHeartbeats 650000

open Function Matrix Set TauCeti
open scoped Matrix BigOperators ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The intrinsic adapted Jacobian changes the developed coordinates of
the same tangent vector. -/
theorem intrinsicAdaptedJacobian_mulVec
    (κ Φ : M → E) (hΦ : ContMDiff I IE ∞ Φ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x)) (x : M) (v : TangentSpace I x) :
    WithLp.ofLp (show E from mfderiv I IE Φ x v) =
      intrinsicAdaptedJacobian κ Φ x *ᵥ WithLp.ofLp (show E from mfderiv I IE κ x v) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let D := mfderiv I IE κ x
  let w : E := D v
  let DΦ : TangentSpace I x →L[ℝ] E := mfderiv I IE Φ x
  have hRepr : (∑ j : Fin 2, (w j) • surfaceDevelopingDualVector κ j x) = v := by
    apply hImm x
    rw [map_sum]
    simp_rw [map_smul,mfderiv_surfaceDevelopingDualVector κ hImm]
    exact e.sum_repr w
  have hEntry (i j : Fin 2) : intrinsicAdaptedJacobian κ Φ x i j =
      DΦ (surfaceDevelopingDualVector κ j x) i := by
    let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := mfderiv_comp x π.differentiableAt.mdifferentiableAt (hΦ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv,π.fderiv] at h
    change mfderiv I IR (π ∘ Φ) x (surfaceDevelopingDualVector κ j x) = _
    rw [h]
    rfl
  ext i
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
  change π (DΦ v) = ∑ j, intrinsicAdaptedJacobian κ Φ x i j * w j
  conv_lhs => rw [← hRepr]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change w j * DΦ (surfaceDevelopingDualVector κ j x) i = _
  rw [← hEntry i j,mul_comm]

omit [IsManifold I ∞ M] in
/-- The reference Jacobian of the adapted phase is the intrinsic
adapted Jacobian composed with the original reference Jacobian. -/
theorem surfaceDevelopingJacobian_adapted_mul
    (κ Φ : M → E) (hκ : ContMDiff I IE ∞ κ) (hΦ : ContMDiff I IE ∞ Φ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (c : RelativelyCompactSurfaceChart M) (q : E) :
    surfaceDevelopingJacobian Φ c q =
      intrinsicAdaptedJacobian κ Φ (c.chart.symm ((I).symm q)) * surfaceDevelopingJacobian κ c q := by
  let y := (I).symm q
  let v (j : Fin 2) := EuclideanSpace.single j (1 : ℝ)
  ext i j
  have h := intrinsicAdaptedJacobian_mulVec κ Φ hΦ hImm (c.chart.symm y)
    (intrinsicInverseChartDeriv c y (v j))
  rw [developingJacobian_mulVec_reference Φ hΦ c q (v j),
    developingJacobian_mulVec_reference κ hκ c q (v j), Matrix.mulVec_mulVec] at h
  have hColumn := congrFun h i
  simpa only [v,PiLp.ofLp_single,Matrix.mulVec_single_one,Matrix.col_apply,y] using hColumn

omit [IsManifold I ∞ M] in
/-- A smooth planar parametrization of the carrier sees the same
intrinsic change of developing coframe. -/
theorem euclideanJacobian_comp_adapted_mul
    (κ Φ : M → E) (hκ : ContMDiff I IE ∞ κ) (hΦ : ContMDiff I IE ∞ Φ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (r : E → M) (q : E) (hr : MDifferentiableAt IE I r q) :
    euclideanJacobian (fderiv ℝ (Φ ∘ r) q) =
      intrinsicAdaptedJacobian κ Φ (r q) * euclideanJacobian (fderiv ℝ (κ ∘ r) q) := by
  let v (j : Fin 2) := EuclideanSpace.single j (1 : ℝ)
  have hK := mfderiv_comp q (hκ.mdifferentiableAt (by simp)) hr
  have hP := mfderiv_comp q (hΦ.mdifferentiableAt (by simp)) hr
  rw [mfderiv_eq_fderiv] at hK hP
  ext i j
  have h := intrinsicAdaptedJacobian_mulVec κ Φ hΦ hImm (r q) (mfderiv IE I r q (v j))
  have hK' := congrArg (fun L : E →L[ℝ] E => L (v j)) hK
  have hP' := congrArg (fun L : E →L[ℝ] E => L (v j)) hP
  change fderiv ℝ (κ ∘ r) q (v j) =
    mfderiv I IE κ (r q) (mfderiv IE I r q (v j)) at hK'
  change fderiv ℝ (Φ ∘ r) q (v j) =
    mfderiv I IE Φ (r q) (mfderiv IE I r q (v j)) at hP'
  change WithLp.ofLp (mfderiv I IE Φ (r q) (mfderiv IE I r q (v j))) =
    intrinsicAdaptedJacobian κ Φ (r q) *ᵥ
      WithLp.ofLp (mfderiv I IE κ (r q) (mfderiv IE I r q (v j))) at h
  rw [← hK',← hP'] at h
  have hMul (A : E →L[ℝ] E) :
      WithLp.ofLp (A (v j)) = (euclideanJacobian A).col j := by
    funext k
    exact (euclideanJacobian_apply_axis A k j).symm
  rw [hMul,hMul] at h
  simpa only [Matrix.col_apply,Matrix.mul_apply,Matrix.mulVec,dotProduct] using congrFun h i

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.surfaceDevelopingJacobian_adapted_mul
#print axioms PLaplaceGenus.Wolff.euclideanJacobian_comp_adapted_mul
