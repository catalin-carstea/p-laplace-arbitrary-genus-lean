import BoundaryCirclePeriod
import BoundarySmoothFaceDerivative
import BoundaryCircleSmooth
import EuclideanComplexForm
import SurfaceChartFluxProduct

noncomputable section

set_option maxHeartbeats 4500000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Filter Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Matrix

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "Cₑ" => euclideanTwoToComplex

variable {M α ι : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

local instance : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M

/-- The derivatives and current calculated on a physical face arc give
the same reads at every real parameter of that circle point. -/
theorem actualMeasuredCircleDerivativeReads
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (e : α → Circle → ((HS).boundary M)) (hSmooth : ∀ i, ContMDiff IB IB 2 (e i))
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (p : ℝ)
    (J : (HS).boundary M → ℝ) (density : α → Circle → ℝ) :
    let x (i : α) (t : ℝ) := e i (standardBoundaryCircle t)
    (∀ i t, ∃ (r : ι) (a : ℝ) (n : ℤ) (s : ℝ),
      a = t+n ∧ 0 < s ∧ (x i a).val ∈ (c r).source ∧
      let y (z : ℝ) := (chartProductCoordinates ((c r).coordinates (x i z).val)).2
      y a ∈ (c r).innerBoundaryWindow ∧ HasDerivAt y (-s) a ∧
      ((c r).coordinates ∘ fun z : ℝ => (x i z).val) =ᶠ[𝓝 a] (fun z => surfaceBoundaryLine (y z)) ∧
      J (x i a) = -s * (surfaceChartFluxVector p g σ r (surfaceChartCovector f (c r)) (0,y a)).1 /
        density i (standardBoundaryCircle a)) →
    ∀ i t, ∃ (r : ι) (s : ℝ), 0 < s ∧ (x i t).val ∈ (c r).source ∧
      let q := (c r).coordinates (x i t).val
      let P := surfaceDevelopingJacobian κ (c r) q
      let v := surfaceChartCovector f (c r) q
      q ∈ (c r).coordinateClosure ∧
      deriv (fun y => Cₑ (κ (x i y))) t = Cₑ ((-s) • WithLp.toLp 2 (P.col 1)) ∧
      J (x i t) = -s * (σ (x i t) * fluxVector p (g.coeff r q) v 0) / density i (standardBoundaryCircle t) ∧
      deriv (fun y => f (x i y)) t = -s * v 1 := by
  intro x hLocal i t
  obtain ⟨r,a,n,s,ha,hs,hSrc,hy,hVel,hRead,hJ⟩ := hLocal i t
  let y (z : ℝ) := (chartProductCoordinates ((c r).coordinates (x i z).val)).2
  let γ (z : ℝ) : M := (x i z).val
  have hPeriod : Periodic (x i) 1 := fun z => congrArg (e i) (periodic_standardBoundaryCircle z)
  have hAngle : standardBoundaryCircle a = standardBoundaryCircle t := by
    simpa only [ha,mul_one] using (periodic_standardBoundaryCircle.int_mul n) t
  have hXa : x i a = x i t := congrArg (e i) hAngle
  have hSrcT : (x i t).val ∈ (c r).source := hXa ▸ hSrc
  let q := (c r).coordinates (x i t).val
  have hq : q ∈ (c r).coordinateClosure := ⟨(x i t).val,subset_closure hSrcT,rfl⟩
  have hFlat : chartProductCoordinates.symm (0,y a) = q := by
    have hAt : (c r).coordinates (x i a).val = surfaceBoundaryLine (y a) := hRead.eq_of_nhds
    rw [SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary]
    exact hAt.symm.trans (congrArg (fun b : (HS).boundary M => (c r).coordinates b.val) hXa)
  have hxSmooth : ContMDiff IR IB 2 (x i) := by
    have h := euclideanBoundaryCircleParam_contMDiff (e i) (hSmooth i)
    have hComp : (fun z : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate z))) ∘
        surfaceBoundaryCoordinate.symm = x i := by
      funext t
      change e i (standardBoundaryCircle (surfaceBoundaryCoordinate (surfaceBoundaryCoordinate.symm t))) =
        e i (standardBoundaryCircle t)
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [← hComp]
    exact h.comp surfaceBoundaryCoordinate.symm.contDiff.contMDiff
  have hIncl : ContMDiff IB HS 2 (Subtype.val : (HS).boundary M → M) :=
    (isImmersion_subtypeVal_boundary (k := 2) M).contMDiff
  have hγ : ContMDiff IR HS 2 γ := hIncl.comp hxSmooth
  let F (z : ℝ) := Cₑ (κ (γ z))
  let φ := f ∘ γ
  let L := euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap
  let P := surfaceDevelopingJacobian κ (c r) q
  let v := surfaceChartCovector f (c r) q
  have hK : ContMDiff HS IC 2 (Cₑ ∘ κ) :=
    L.contDiff.contMDiff.comp (hκ.of_le (by simp))
  have hFS : ContDiff ℝ 2 F := contMDiff_iff_contDiff.mp (hK.comp hγ)
  have hφS : ContDiff ℝ 1 φ := contMDiff_iff_contDiff.mp (hf.comp (hγ.of_le (by norm_num)))
  have hFPer : Periodic F 1 := fun z => congrArg (fun b : (HS).boundary M => Cₑ (κ b)) (hPeriod z)
  have hφPer : Periodic φ 1 := fun z => congrArg (fun b : (HS).boundary M => f b) (hPeriod z)
  have hFSame : deriv F a = deriv F t := by
    simpa only [ha,mul_one] using (periodic_boundaryDerivative hFPer (hFS.differentiable (by norm_num))).int_mul n t
  have hφSame : deriv φ a = deriv φ t := by
    simpa only [ha,mul_one] using (periodic_boundaryDerivative hφPer (hφS.differentiable one_ne_zero)).int_mul n t
  have hDevelop := hasDerivAt_developedBoundaryCurve_of_face (c r) (hc r) κ hκ γ y
    hγ.continuous.continuousAt hSrc hy hVel hRead
  have hDevelop' : HasDerivAt F (Cₑ ((-s) • WithLp.toLp 2 (P.col 1))) a := by
    have hDev := L.hasFDerivAt.comp_hasDerivAt a hDevelop
    change HasDerivAt F
      (Cₑ ((-s) • WithLp.toLp 2
        ((surfaceDevelopingJacobian κ (c r) (chartProductCoordinates.symm (0,y a))).col 1))) a at hDev
    rw [hFlat] at hDev
    exact hDev
  have hTrace := hasDerivAt_actualBoundaryCurve_of_face (c r) (hc r) f hf γ y
    hγ.continuous.continuousAt hSrc hy hVel hRead
  have hInv : (c r).coordinates.symm q = (x i t).val :=
    (c r).coordinates.left_inv (by
      simpa only [coordinates,OpenPartialHomeomorph.extend_source] using (c r).source_subset hSrcT)
  refine ⟨r,s,hs,hSrcT,hq,hFSame.symm.trans hDevelop'.deriv,?_,?_⟩
  · change J (x i a) = -s *
        (surfaceChartFluxVector p g σ r (surfaceChartCovector f (c r)) (0,y a)).1 /
        density i (standardBoundaryCircle a) at hJ
    unfold surfaceChartFluxVector at hJ
    rw [hFlat] at hJ
    change J (x i a) = -s * (σ ((c r).coordinates.symm q) *
      fluxVector p (g.coeff r q) (surfaceChartCovector f (c r) q) 0) /
      density i (standardBoundaryCircle a) at hJ
    rw [hInv,hXa,hAngle] at hJ
    exact hJ
  · have hTraceA := hTrace.deriv
    change deriv φ a = -s *
      surfaceChartCovector f (c r) (chartProductCoordinates.symm (0,y a)) 1 at hTraceA
    rw [hFlat] at hTraceA
    exact hφSame.symm.trans hTraceA

end PLaplaceGenus

#print axioms PLaplaceGenus.actualMeasuredCircleDerivativeReads
