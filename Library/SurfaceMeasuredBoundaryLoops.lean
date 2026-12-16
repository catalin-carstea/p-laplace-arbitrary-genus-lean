import BoundaryCirclePeriod
import SurfaceCommonTraceDevelopedField
import SurfaceDevelopingOrientationSign
import BoundaryDevelopedVelocity
import BoundaryDevelopingCovectorRead
import BoundaryMeasuredReadingLoop
import BoundaryMeasuredDevelopedSigns
import SurfaceDevelopingPositiveClosedCore
import SurfaceMinimizerCovectorResponse

noncomputable section

set_option maxHeartbeats 5400000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Function Matrix Set Topology TopologicalSpace TauCeti unitInterval
open scoped ContDiff InnerProductSpace Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Cₑ" => euclideanTwoToComplex

variable {M α ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]

local instance : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M

/-- Physical face reads identify the measured loops with the continuous
developed outward frame, including the positive tangential scale and
the boundary admissibility condition. -/
theorem exists_actualMeasuredBoundaryLoops
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k) (o : Manifold.Orientation HS M (Fin 2))
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation k x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (k ∘ (c j).coordinates.symm) q).det)
    (lb : Manifold.OrientationLift IB ((HS).boundary M) (Fin 1))
    (e : α → Circle → ((HS).boundary M)) (hesmooth : ∀ i, ContMDiff IB IB 2 (e i))
    (hPos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun z : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y)
    (g : SurfaceMetricInCharts c) (weight : M → ℝ) (hWeight : ∀ x, 0 < weight x) (p : ℝ)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (J : C((HS).boundary M,ℝ)) (density : α → C(Circle,ℝ)) (hDensity : ∀ i z, 0 < density i z) :
    let x (i : α) (t : ℝ) := e i (standardBoundaryCircle t)
    (∀ i t, ∃ (r : ι) (s : ℝ), 0 < s ∧ (x i t).val ∈ (c r).source ∧
      let q := (c r).coordinates (x i t).val
      let P := surfaceDevelopingJacobian k (c r) q
      let v := surfaceChartCovector f (c r) q
      q ∈ (c r).coordinateClosure ∧
      deriv (fun y => Cₑ (k (x i y))) t = Cₑ ((-s) • WithLp.toLp 2 (P.col 1)) ∧
      J (x i t) = -s * (weight (x i t) * fluxVector p (g.coeff r q) v 0) / density i (standardBoundaryCircle t) ∧
      deriv (fun y => f (x i y)) t = -s * v 1) →
    ∃ (z : α → Circle) (n : ∀ i, Path (z i) (z i)) (j a b dt : α → C(I,ℝ)),
      (∀ i, j i 0 = j i 1) ∧ (∀ i, a i 0 = a i 1) ∧ (∀ i, b i 0 = b i 1) ∧ (∀ i, dt i 0 = dt i 1) ∧
      (∀ i (t : I), j i t = J (x i t) ∧ dt i t = deriv (fun y => f (x i y)) t / density i (standardBoundaryCircle t)) ∧
      (∀ i (t : I), ∀ v : TangentSpace IB (x i t), ⟪(n i t : ℂ),
        Cₑ (mfderiv HS (𝓡 2) k (x i t) (mfderiv IB HS (Subtype.val : (HS).boundary M → M) (x i t) v))⟫_ℝ = 0) ∧
      (∀ i (t : I), surfaceDevelopingCovector k f (x i t) = (n i t : ℂ) * Complex.mk (a i t) (b i t)) ∧
      (∀ i t, ∃ s : ℝ, 0 < s ∧ dt i t = s * b i t) ∧
      (∀ i (t : I), (j i t,dt i t) ≠ (0,0) ↔ mfderiv HS IR f (x i t) ≠ 0) ∧
      (∀ i (t : I), mfderiv HS IR f (x i t) ≠ 0 → b i t ≠ 0 ∨ 0 < j i t * a i t) := by
  classical
  intro x hLocal
  let Q (i : α) (y : E₁) := e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))
  have hQ (i : α) := euclideanBoundaryCircleParam_contMDiff (e i) (hesmooth i)
  have hPer (i : α) : Periodic (x i) 1 := fun t => congrArg (e i) (periodic_standardBoundaryCircle t)
  have hQEq (i : α) : Q i ∘ surfaceBoundaryCoordinate.symm = x i := by
    funext t
    change e i (standardBoundaryCircle (surfaceBoundaryCoordinate (surfaceBoundaryCoordinate.symm t))) =
      e i (standardBoundaryCircle t)
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hQPer (i : α) : Periodic (fun t : ℝ => Q i (surfaceBoundaryCoordinate.symm t)) 1 := by
    change Periodic (Q i ∘ surfaceBoundaryCoordinate.symm) 1
    rw [hQEq i]
    exact hPer i
  have hImm (y : M) := (hko y).isInvertible_mfderiv.injective
  choose T hT hTne hTend hSpan using fun i =>
    exists_developedBoundaryVelocity k hk hImm (Q i) (hQ i) lb (hPos i) (hQPer i)
  have hc₁ (i : α) : ContMDiff IR IB 1 (x i) := by
    rw [← hQEq i]
    exact ((hQ i).of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
      surfaceBoundaryCoordinate.symm.contDiff.contMDiff
  have hFcont := continuous_surfaceDevelopingCovector_of_c1 k hk hImm hf
  let F (i : α) : C(I,ℂ) := ⟨fun t => surfaceDevelopingCovector k f (x i t),
    (hFcont.comp (continuous_subtype_val.comp (hc₁ i).continuous)).comp continuous_subtype_val⟩
  have hEnds (i : α) : x i 0 = x i 1 := congrArg (e i) standardBoundaryCircle_endpoints
  choose z n a b ha hb hNormal hAB hFrame using fun i =>
    exists_outwardDevelopedFrameLoop (T i) (F i) (hTne i) (hTend i)
      (congrArg (fun y : (HS).boundary M => surfaceDevelopingCovector k f y) (hEnds i))
  let D (i : α) : C(I,ℝ) := ⟨fun t => density i (standardBoundaryCircle t),
    (density i).continuous.comp ((Circle.exp.continuous.comp (continuous_const.mul continuous_id)).comp
      continuous_subtype_val)⟩
  choose j dt hj hdt hjRead hdtRead using fun i =>
    exists_boundaryMeasuredReadingLoop (x i) (hc₁ i) (hPer i) f hf J (D i)
      (fun t => hDensity i (standardBoundaryCircle t))
      (congrArg (density i) standardBoundaryCircle_endpoints)
  have hDeriv (i : α) (t : I) : T i t = deriv (fun y => Cₑ (k (x i y))) t := by
    simpa only [Q,x,ContinuousLinearEquiv.apply_symm_apply] using hT i t
  have hNormalLine (i : α) (t : I) (v : TangentSpace IB (x i t)) :
      ⟪(n i t : ℂ),Cₑ (mfderiv HS (𝓡 2) k (x i t)
        (mfderiv IB HS (Subtype.val : (HS).boundary M → M) (x i t) v))⟫_ℝ = 0 := by
    let line (y : (HS).boundary M) : Prop :=
      ∀ v : TangentSpace IB y, ∃ s : ℝ,
        Cₑ (mfderiv HS (𝓡 2) k y
          (mfderiv IB HS (Subtype.val : (HS).boundary M → M) y v)) = s • T i t
    have hAt : Q i (surfaceBoundaryCoordinate.symm (t : ℝ)) = x i t := congrFun (hQEq i) (t : ℝ)
    have hSp : line (Q i (surfaceBoundaryCoordinate.symm (t : ℝ))) := hSpan i t
    have hLine : line (x i t) := hAt ▸ hSp
    obtain ⟨s,hs⟩ := hLine v
    exact (congrArg₂ (fun a b : ℂ => ⟪a,b⟫_ℝ) (hNormal i t) hs).trans
      (outward_normalized_tangent_orthogonal (T i t) s)
  have hPoint (i : α) (t : I) :
      (∃ s : ℝ, 0 < s ∧ dt i t = s * b i t) ∧
      ((j i t,dt i t) ≠ (0,0) ↔ mfderiv HS IR f (x i t) ≠ 0) ∧
      (mfderiv HS IR f (x i t) ≠ 0 → b i t ≠ 0 ∨ 0 < j i t * a i t) := by
    obtain ⟨r,s,hs,hSrc,hq,hV,hJ,hDt⟩ := hLocal i t
    let q := (c r).coordinates (x i t).val
    let P := surfaceDevelopingJacobian k (c r) q
    let v : E := WithLp.toLp 2 (surfaceChartCovector f (c r) q)
    have hInv : (c r).coordinates.symm q = (x i t).val :=
      (c r).coordinates.left_inv (by
        simpa only [coordinates,OpenPartialHomeomorph.extend_source] using (c r).source_subset hSrc)
    have hP : 0 < P.det := surfaceDevelopingJacobian_pos_closed_core k hk hImm (c r) (hc r) (hRef r) q hq
    have hI : (mfderiv HS (𝓡 2) k ((c r).chart.symm ((HS).symm q))).IsInvertible :=
      (hko _).isInvertible_mfderiv
    have hFF : F i t = Cₑ (WithLp.toLp 2 (P⁻¹ᵀ *ᵥ WithLp.ofLp v)) := by
      change surfaceDevelopingCovector k f (x i t) = _
      rw [← hInv]
      exact surfaceDevelopingCovector_eq_chart_inverseTranspose k hk f (c r) q hI hP.ne'
    have hJread : j i t = -s * (weight (x i t) * fluxVector p (g.coeff r q) (WithLp.ofLp v) 0) /
        density i (standardBoundaryCircle t) := (hjRead i t).trans hJ
    have hDtread : dt i t = -s * v 1 / density i (standardBoundaryCircle t) :=
      (hdtRead i t).trans (congrArg (· / density i (standardBoundaryCircle t)) hDt)
    have ⟨hPair,hScale,hSgn⟩ := boundaryMeasured_developed_sign_and_scale (g.posDef r q hq)
      hP (hWeight _) hs (hDensity i _) p v (T i t) (n i t) (F i t)
      ((hDeriv i t).trans hV) (hNormal i t) hFF hJread hDtread
    have hv : v ≠ 0 ↔ mfderiv HS IR f (x i t) ≠ 0 := by
      constructor
      · intro hv hz
        apply hv
        apply WithLp.ofLp_injective 2
        funext l
        change mfderiv HS IR f ((c r).coordinates.symm q)
          (intrinsicInverseChartDeriv (c r) ((HS).symm q) (EuclideanSpace.basisFun (Fin 2) ℝ l)) = 0
        rw [hInv,hz,zero_apply]
      · intro hD hv
        have hCov := surfaceChartCovector_ne_zero_at (c r) (hc r) f hq (hInv.symm ▸ hD)
        exact hCov (WithLp.toLp_injective 2 hv)
    exact ⟨by simpa only [(hAB i t).2] using hScale, hPair.trans hv,
      fun hD => by simpa only [(hAB i t).1,(hAB i t).2] using hSgn (hv.mpr hD)⟩
  exact ⟨z,n,j,a,b,dt,hj,ha,hb,hdt,fun i t => ⟨hjRead i t,hdtRead i t⟩,hNormalLine,hFrame,
    fun i t => (hPoint i t).1,fun i t => (hPoint i t).2.1,fun i t => (hPoint i t).2.2⟩

omit [T2Space M] [IsManifold HS ∞ M] in
/-- Checking admissibility on the full periods is equivalent to
nonvanishing of the differential on the physical boundary. -/
theorem measuredBoundaryLoops_admissible_iff
    (e : α → Circle → ((HS).boundary M)) (he : ∀ x, ∃ i z, e i z = x)
    (f : M → ℝ) (j dt : α → C(I,ℝ))
    (hPair : ∀ i (t : I), (j i t,dt i t) ≠ (0,0) ↔
      mfderiv HS IR f (e i (standardBoundaryCircle t)) ≠ 0) :
    (∀ i (t : I), (j i t,dt i t) ≠ (0,0)) ↔
      ∀ x ∈ (HS).boundary M, mfderiv HS IR f x ≠ 0 := by
  constructor
  · intro h x hx
    obtain ⟨i,z,hz⟩ := he ⟨x,hx⟩
    obtain ⟨t,ht⟩ := standardBoundaryCircle_surj_unitInterval z
    have hPoint : e i (standardBoundaryCircle t) = ⟨x,hx⟩ := (congrArg (e i) ht).trans hz
    have hNZ := (hPair i t).mp (h i t)
    rwa [hPoint] at hNZ
  · intro h i t
    exact (hPair i t).mpr (h _ (e i (standardBoundaryCircle t)).property)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_actualMeasuredBoundaryLoops
#print axioms PLaplaceGenus.measuredBoundaryLoops_admissible_iff
