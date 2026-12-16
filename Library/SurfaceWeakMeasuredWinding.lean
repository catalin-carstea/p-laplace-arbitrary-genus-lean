import SurfaceAdmittedMeasuredWinding
import SurfaceMeasuredBoundaryLoops
import SurfaceMeasuredCircleDerivativeReads

noncomputable section

set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 260000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti unitInterval
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Elementwise

namespace PLaplaceGenus.SurfaceExtension

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι α : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Fintype α]

local instance : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M

/-- The continuous measured current and the tangential derivative of the
same weak solution give the admissibility test and, when admitted, the
winding and all signed interior indices. -/
theorem Data.exists_weakMeasuredWinding_of_faceReads
    (d : Data M) (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (weight : M → ℝ) (hWeight : Continuous weight)
    (hWeightPos : ∀ x, 0 < weight x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : (toSobolevChartFamily c hc ho).compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top)
    (hWeak :
      let a := toSobolevChartFamily c hc ho
      let part := surfaceWeightedPartition c hc ho g weight ρ hρ
      ∀ w : a.compatibleSubmodule (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top,
        surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top w = 0 →
        a.metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (hA : ∀ j, ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (weight ((c j).coordinates.symm q)) (g.coeff j q)) (c j).domain)
    (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k)
    (o : Manifold.Orientation HS M (Fin 2))
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation k x)
    (hRef : ∀ j q, q ∈ (c j).domain → 0 < (fderiv ℝ (k ∘ (c j).coordinates.symm) q).det)
    (lb : Manifold.OrientationLift IB ((HS).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (e : α → Circle → ((HS).boundary M)) (heinj : ∀ i, Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hecover : (⋃ i, range (e i)) = univ) (hesmooth : ∀ i, ContMDiff IB IB 2 (e i))
    (hPos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun z : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (hRead : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)] f ∘ (c i).coordinates.symm)
    (hNonempty : ((HS).boundary M).Nonempty)
    (J : C((HS).boundary M,ℝ)) (density : α → C(Circle,ℝ)) (hDensity : ∀ i z, 0 < density i z) :
    let x (i : α) (t : ℝ) := e i (standardBoundaryCircle t)
    (∀ i t, ∃ (r : ι) (t' : ℝ) (n : ℤ) (s : ℝ),
      t' = t+n ∧ 0 < s ∧ (x i t').val ∈ (c r).source ∧
      let y (z : ℝ) := (chartProductCoordinates ((c r).coordinates (x i z).val)).2
      y t' ∈ (c r).innerBoundaryWindow ∧ HasDerivAt y (-s) t' ∧
      ((c r).coordinates ∘ fun z : ℝ => (x i z).val) =ᶠ[𝓝 t'] (fun z => surfaceBoundaryLine (y z)) ∧
      J (x i t') = -s * (surfaceChartFluxVector p g weight r (surfaceChartCovector f (c r)) (0,y t')).1 /
        density i (standardBoundaryCircle t')) →
    ∃ j dt : α → C(I,ℝ),
      (∀ i (t : I), j i t = J (x i t) ∧ dt i t = deriv (fun y => f (x i y)) t / density i (standardBoundaryCircle t)) ∧
      ((∀ i (t : I), (j i t,dt i t) ≠ (0,0)) ↔ ∀ y ∈ (HS).boundary M, mfderiv HS IR f y ≠ 0) ∧
      ((∀ i (t : I), (j i t,dt i t) ≠ (0,0)) →
        ∃ (critical : Finset M) (index : M → ℤ) (hCW : FiniteCWType M)
          (z : α → Circle) (m : ∀ i, Path (z i) (z i)),
          (∀ y, y ∈ critical ↔ mfderiv HS IR f y = 0) ∧
          (∀ y ∈ critical, index y < 0) ∧
          (∀ i t, (m i t : ℂ) = Complex.mk (j i t) (dt i t) / ‖Complex.mk (j i t) (dt i t)‖) ∧
          (∑ i, circleWinding (m i)) = (∑ y ∈ critical, index y) - @eulerChar M _ hCW) := by
  intro x hLocal
  have he : ∀ y, ∃ i z, e i z = y := fun y =>
    mem_iUnion.mp (hecover.symm ▸ mem_univ y)
  have hDerivatives := actualMeasuredCircleDerivativeReads c hc e hesmooth k hk f hf
    g weight p J (fun i z => density i z) hLocal
  obtain ⟨z,n,j,a,b,dt,hj,ha,hb,hdt,hReadout,hn,hFrame,hScale,hPair,hSign⟩ :=
    exists_actualMeasuredBoundaryLoops c hc k hk o hko hRef lb e hesmooth hPos
      g weight hWeightPos p f hf J density hDensity hDerivatives
  have hAdm := measuredBoundaryLoops_admissible_iff e he f j dt hPair
  refine ⟨j,dt,hReadout,hAdm,?_⟩
  intro hMeasured
  have hAdmitted := hAdm.mp hMeasured
  exact d.exists_actualMeasuredWinding_of_admittedWeak c hc ho hCover hp g weight hWeight hWeightPos
    ρ hρ u hWeak hA k hk o hko hRef lb hlb e heinj hedisj hecover hesmooth hPos n hn
    f hf hRead hNonempty hAdmitted j a b dt hj ha hb hdt (fun i t => hSign i t (hAdmitted _ (x i t).property))
    hScale hFrame

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_weakMeasuredWinding_of_faceReads
