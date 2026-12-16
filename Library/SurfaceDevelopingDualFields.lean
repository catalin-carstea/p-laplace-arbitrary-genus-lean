import SurfaceDevelopingDualPairing

noncomputable section

set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix
open scoped ContDiff Manifold Matrix Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The vector dual to a component of the developing coframe. Only the
pointwise manifold derivative is inverted. -/
def surfaceDevelopingDualVector (κ : M → E) (k : Fin 2) (x : M) :
    TangentSpace (𝓡∂ 2) x :=
  Function.invFun (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x) (e k)

def surfaceDevelopingDualDerivative (κ : M → E) (k : Fin 2) (f : M → ℝ) (x : M) : ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x (surfaceDevelopingDualVector κ k x)

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem mfderiv_surfaceDevelopingDualVector
    (κ : M → E) (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (k : Fin 2) (x : M) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x (surfaceDevelopingDualVector κ k x) = e k := by
  have hS : Surjective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x) :=
    LinearMap.injective_iff_surjective.1 (hImm x)
  exact Function.rightInverse_invFun hS (e k)

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceDevelopingDualDerivative_apply_coordinate
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (j k : Fin 2) (x : M) :
    surfaceDevelopingDualDerivative κ k (fun y => κ y j) x = if k = j then 1 else 0 := by
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj j
  have hfd := mfderiv_comp x π.differentiableAt.mdifferentiableAt ((hκ x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, π.fderiv] at hfd
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (π ∘ κ) x (surfaceDevelopingDualVector κ k x) = _
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (π ∘ κ) x =
    π.comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x) at hfd
  rw [hfd]
  change π (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x (surfaceDevelopingDualVector κ k x)) = _
  rw [mfderiv_surfaceDevelopingDualVector κ hImm]
  simp [π, EuclideanSpace.basisFun_apply, eq_comm]

variable [T2Space M]

omit [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] in
private theorem surfaceDevelopingJacobian_eq_intrinsic
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (c : RelativelyCompactSurfaceChart M) (q : E) :
    let y := (𝓡∂ 2).symm q
    surfaceDevelopingJacobian κ c q = euclideanJacobian
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ (c.chart.symm y)).comp (intrinsicInverseChartDeriv c y)) := by
  intro y
  let x := c.chart.symm y
  let D : E →L[ℝ] E := (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x).comp (intrinsicInverseChartDeriv c y)
  ext i j
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hderiv := mfderiv_comp x π.differentiableAt.mdifferentiableAt ((hκ x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, π.fderiv] at hderiv
  change surfaceChartDifferential (π ∘ κ) c q (e j) = euclideanJacobian D i j
  unfold surfaceChartDifferential
  change (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (π ∘ κ) x).comp (intrinsicInverseChartDeriv c y) (e j) = _
  rw [hderiv, euclideanJacobian, LinearMap.toMatrix_apply]
  rfl

omit [T2Space M] in
private theorem ofLp_euclideanJacobian_apply (D : E →L[ℝ] E) (v : E) :
    WithLp.ofLp (D v) = euclideanJacobian D *ᵥ WithLp.ofLp v := by
  have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis D.toLinearMap v
  exact h.symm

/-- The chart derivative used in the adapted-volume pairing is the actual
intrinsic dual derivative, including on the closed core. -/
theorem surfaceDevelopingDualDerivative_eq_chart
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
    (f : M → ℝ) (c : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M) (k : Fin 2)
    {q : E} (hq : q ∈ c.coordinateClosure) :
    surfaceDevelopingDualDerivative κ k f (c.coordinates.symm q) =
      surfaceDevelopingDualChartDerivative κ f c k q := by
  let y := (𝓡∂ 2).symm q
  let x := c.chart.symm y
  let P := surfaceDevelopingJacobian κ c q
  let D : E →L[ℝ] E := (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x).comp (intrinsicInverseChartDeriv c y)
  let v : E := WithLp.toLp 2 (P⁻¹ *ᵥ Pi.single k (1 : ℝ))
  have hP : IsUnit P.det := isUnit_iff_ne_zero.mpr
    (surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv κ hκ hImm c hc hq)
  have hD : euclideanJacobian D = P := (surfaceDevelopingJacobian_eq_intrinsic κ hκ c q).symm
  have hv : D v = e k := by
    have hv' : WithLp.ofLp (D v) = WithLp.ofLp (e k) := by
      rw [ofLp_euclideanJacobian_apply D v, hD, show WithLp.ofLp v = P⁻¹ *ᵥ Pi.single k 1 from rfl,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec,
        EuclideanSpace.basisFun_apply]
      rfl
    exact congrArg (WithLp.toLp 2) hv'
  have hDual : surfaceDevelopingDualVector κ k x = intrinsicInverseChartDeriv c y v := by
    apply hImm x
    rw [mfderiv_surfaceDevelopingDualVector κ hImm]
    exact hv.symm
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x (surfaceDevelopingDualVector κ k x) = _
  rw [hDual]
  let L := surfaceChartDifferential f c q
  change L v = (fun i => L (e i)) ⬝ᵥ WithLp.ofLp v
  have hre := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr] at hre
  have hh := congrArg L hre
  simpa only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using hh.symm

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem tsupport_surfaceDevelopingDualDerivative_subset
    (κ : M → E) (k : Fin 2) (f : M → ℝ) :
    tsupport (surfaceDevelopingDualDerivative κ k f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hn
  have h := (notMem_tsupport_iff_eventuallyEq.mp hn).mfderiv_eq
    (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
  apply hx
  change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x (surfaceDevelopingDualVector κ k x) = 0
  have hzero : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (0 : M → ℝ) x = 0 := by
    change mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x = 0
    exact mfderiv_const
  rw [h, hzero]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.mfderiv_surfaceDevelopingDualVector
#print axioms PLaplaceGenus.surfaceDevelopingDualDerivative_apply_coordinate
#print axioms PLaplaceGenus.surfaceDevelopingDualDerivative_eq_chart
#print axioms PLaplaceGenus.tsupport_surfaceDevelopingDualDerivative_subset
