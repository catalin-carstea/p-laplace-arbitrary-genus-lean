import SurfaceCanonicalBoundaryCurrentC1
import SurfaceMeasuredCurrentFaceReads
import SurfaceWeakMeasuredWinding
import SurfaceSmoothIntrinsicMetricRead
import SurfaceWeakPChartCoefficientRegularity

noncomputable section

set_option maxHeartbeats 9200000
set_option synthInstance.maxHeartbeats 300000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Bundle Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti unitInterval
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Elementwise NNReal

namespace PLaplaceGenus.SurfaceExtension

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((HS).boundary M)

variable {M ι α : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Fintype α] [Nonempty (Bd M)]
  [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]

local instance canonicalMeasuredBoundaryManifold : IsManifold IB ∞ ((HS).boundary M) :=
  isManifold_boundary M

private theorem surfaceBoundaryCoordinate_eq_evalZero
    (y : E₁) : surfaceBoundaryCoordinate y = y 0 := by
  have hOne : surfaceBoundaryCoordinate (surfaceBoundaryBasis 0) = 1 := by
    rw [← surfaceBoundaryCoordinate_symm_one, surfaceBoundaryCoordinate.apply_symm_apply]
  have hy : y 0 • surfaceBoundaryBasis 0 = y := by
    simpa only [Fin.sum_univ_one, surfaceBoundaryBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using
      surfaceBoundaryBasis.sum_repr y
  calc
    _ = surfaceBoundaryCoordinate (y 0 • surfaceBoundaryBasis 0) :=
      congrArg surfaceBoundaryCoordinate hy.symm
    _ = _ := by rw [map_smul, hOne, smul_eq_mul, mul_one]

/-- For one smooth voltage, construct the measured boundary current of its canonical weak
minimizer. The trace read identifies every continuous compatible extension of a smooth datum.
For an admissible measured pair, its winding gives the signed critical index sum. -/
theorem Data.exists_canonicalMeasuredWinding
    (d : Data M) (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hRoot : (c root).center.val 0 = 0)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (weight : M → ℝ) (hWeight : ContMDiff HS IR ∞ weight) (hPos : ∀ x, 0 < weight x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k)
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      standardDevelopingOrientation k x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (k ∘ (c j).coordinates.symm) q).det)
    (hlb : boundaryOrientation (Manifold.Orientation.mk l) = Manifold.Orientation.mk l.boundary)
    {eligible : Type*} (j₀ : eligible → ι) (base : eligible → Bd M)
    (hcPref : ∀ j, (c (j₀ j)).chart = chartAt H (base j).val)
    (hcCover : ∀ x : Bd M, ∃ i, x.val ∈ (c (j₀ i)).innerSource)
    (hcSign : ∀ j (x : Bd M), x.val ∈ (c (j₀ j)).innerSource →
      ∀ hx : x.val ∈ (chartAt H (base j).val).source, l.sign (base j).val ⟨x.val, hx⟩ = 1)
    (e : α → Circle → Bd M) (he : ∀ j, IsLocalDiffeomorph IB IB ∞ (e j))
    (heInj : ∀ j, Injective (e j)) (heDis : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (heCover : (⋃ i, range (e i)) = univ)
    (heOr :
      letI : IsManifold (𝓡 1) 1 ((HS).boundary M) := isManifold_boundary M
      ∀ j z, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
        (Manifold.Orientation.mk l.boundary)
        (fun y : E₁ => e j (standardBoundaryCircle (surfaceBoundaryCoordinate y))) z)
    (density : α → Circle → ℝ≥0) (hdensity : ∀ i, Continuous (density i))
    (hdPos : ∀ i z, 0 < density i z) (b : C^∞⟮IB, Bd M; IR, ℝ⟯) : (by
      exact
        let pₑ := ENNReal.ofReal p
        let a := toSobolevChartFamily c hc ho
        let V := a.compatibleSubmodule (p := pₑ) ENNReal.ofReal_ne_top
        let T := surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
        let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
        let part := surfaceWeightedPartition c hc ho g₀ weight ρ hρ
        let bulk (w : V) := ∑ i, ∫ x in (a.domain i : Set E),
          part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (w.val i) x
        let Test := C^∞⟮IB, Bd M; IR, ℝ⟯
        let Trace := BoundaryTraceSpace (p := pₑ) c hc
        let x (i : α) (t : ℝ) := e i (standardBoundaryCircle t)
        ∃ (u : V) (F : M → ℝ) (Λ : Trace →L[ℝ] ℝ)
          (J : C(Bd M,ℝ)) (L : Test →ₗ[ℝ] Trace) (j dt : α → C(I,ℝ)),
          ContMDiff HS IR 1 F ∧ (∀ y : Bd M, F y.val = b y) ∧
          (∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[a.chartMeasure i] F ∘ (c i).coordinates.symm) ∧
          (∀ w : V, T w = T u → bulk u ≤ bulk w) ∧
          (∀ w : V, Λ (T w) = a.metricFluxIntegral part.metric part.weighted u.val w.val) ∧
          (∀ φ : Test, Λ (L φ) = ∫ y, φ y * J y ∂circleComponentMeasuredBoundary e density) ∧
          (∀ (φ : Test) (F₀ : M → ℝ) (z : V), Continuous F₀ →
            (∀ y : Bd M, F₀ y.val = φ y) →
            (∀ i, (W1p.value (z.val i) : E → ℝ) =ᵐ[a.chartMeasure i]
              F₀ ∘ (c i).coordinates.symm) → L φ = T z) ∧
          L b = T u ∧
          (∀ i (t : I), j i t = J (x i t) ∧
            dt i t = deriv (fun s : ℝ => b (x i s)) t / (density i (standardBoundaryCircle t) : ℝ)) ∧
          ((∀ i (t : I), (j i t,dt i t) ≠ (0,0)) ↔ ∀ y ∈ (HS).boundary M, mfderiv HS IR F y ≠ 0) ∧
          ((∀ i (t : I), (j i t,dt i t) ≠ (0,0)) →
            ∃ (critical : Finset M) (index : M → ℤ) (hCW : FiniteCWType M)
              (z : α → Circle) (m : ∀ i, Path (z i) (z i)),
              (∀ y, y ∈ critical ↔ mfderiv HS IR F y = 0) ∧
              (∀ y ∈ critical, index y < 0) ∧
              (∀ i t, (m i t : ℂ) = Complex.mk (j i t) (dt i t) / ‖Complex.mk (j i t) (dt i t)‖) ∧
              (∑ i, circleWinding (m i)) = (∑ y ∈ critical, index y) - @eulerChar M _ hCW)) := by
  intro pₑ a V T g₀ part bulk Test Trace x
  let _ : IsManifold IB 1 ((HS).boundary M) := isManifold_boundary M
  obtain ⟨u,F,Λ,hF,hFb,hRead,hMin,hWeak,hΛ⟩ :=
    exists_canonicalBoundaryCurrentC1 c hc ho hp hCover root hRoot g weight hWeight hPos ρ hρ b
  have heAll (y : Bd M) : ∃ j z, e j z = y :=
    mem_iUnion.mp (heCover.symm ▸ mem_univ y)
  obtain ⟨J,L,hPair,hTrace,hFace⟩ :=
    exists_surfaceMeasuredCurrent_faceReads_of_weak hc ho (ENNReal.one_lt_ofReal.mpr hp)
      ENNReal.ofReal_ne_top l hl j₀ base hcPref hcCover hcSign surfaceBoundaryCoordinate
      surfaceBoundaryCoordinate_eq_evalZero e he heInj heDis heAll heOr density hdensity hdPos
      g₀ weight hWeight.continuous (fun y => (hPos y).le) ρ hρ u Λ hΛ F hF hRead
  let w (i : α) : C(Circle,ℝ) :=
    ⟨fun z => (density i z : ℝ),NNReal.continuous_coe.comp (hdensity i)⟩
  have hw (i : α) (z : Circle) : 0 < w i z := NNReal.coe_pos.mpr (hdPos i z)
  have hC : ∀ i, ContDiffOn ℝ 3 (g₀.coeff i) (c i).domain := by
    intro i
    exact ((contDiffOn_intrinsicChartPlaneMetric_of_smooth g (c i) (hc i)).mono
      (((c i).domain_subset_coordinateClosure (hc i)).trans (c i).coordinateClosure_subset_extendedTarget)).of_le (by simp)
  have hA := contDiffOn_surface_weightedPChartMatrix (p := p) hc g₀ weight hWeight hPos hC
  obtain ⟨y⟩ := ‹Nonempty (Bd M)›
  have hNonempty : ((HS).boundary M).Nonempty := ⟨y.val,y.property⟩
  obtain ⟨j,dt,hReadout,hAdm,hCount⟩ :=
    d.exists_weakMeasuredWinding_of_faceReads c hc ho hCover hp g₀ weight hWeight.continuous
      hPos ρ hρ u hWeak hA k hk (Manifold.Orientation.mk l) hko hRef l.boundary hlb
      e heInj heDis heCover (fun i => (he i).contMDiff.of_le (by simp)) heOr F hF hRead
      hNonempty J w hw (by
        simpa only [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le, standardBoundaryCircle, w,
          ContinuousMap.coe_mk] using hFace)
  refine ⟨u,F,Λ,J,L,j,dt,hF,hFb,hRead,hMin,hΛ,hPair,hTrace,hTrace b F u hF.continuous hFb hRead,?_,hAdm,hCount⟩
  intro i t
  have hEq : (fun s : ℝ => F (x i s)) = (fun s : ℝ => b (x i s)) :=
    funext fun s => hFb (x i s)
  refine ⟨(hReadout i t).1, ?_⟩
  have hDerivative : dt i t = deriv (fun s : ℝ => F (x i s)) t /
      (density i (standardBoundaryCircle t) : ℝ) := (hReadout i t).2
  rwa [hEq] at hDerivative

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_canonicalMeasuredWinding
