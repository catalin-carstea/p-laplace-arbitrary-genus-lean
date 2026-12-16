import SurfaceAdmittedWeakIndex
import SurfaceActualMeasuredWinding

noncomputable section

set_option maxHeartbeats 3600000
set_option cleanup.letToHave false

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti unitInterval
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix.Norms.Elementwise

namespace PLaplaceGenus.SurfaceExtension

open RelativelyCompactSurfaceChart

local notation "HS" => 𝓡∂ 2
local notation "H" => EuclideanHalfSpace 2
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Fintype κ]

local instance : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M

set_option linter.defProp false in
set_option synthInstance.maxHeartbeats 400000 in
/-- The measured winding of an admissible datum uses the same actual
weak solution for its chart indices and its positively scaled boundary reads. -/
def Data.exists_actualMeasuredWinding_of_admittedWeak
    (d : Data M) (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (hCover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : SurfaceMetricInCharts c) (weight : M → ℝ) (hweight : Continuous weight) (hweightpos : ∀ x, 0 < weight x)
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
    (e : κ → Circle → ((HS).boundary M)) (heinj : ∀ i, Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hecover : (⋃ i, range (e i)) = univ) (hesmooth : ∀ i, ContMDiff IB IB 2 (e i))
    (hPos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y)
    {n₀ : κ → Circle} (n : ∀ i, Path (n₀ i) (n₀ i))
    (hn : ∀ i (t : I),
      let x := e i (standardBoundaryCircle t)
      ∀ v : TangentSpace (𝓡 1) x,
        ⟪(n i t : ℂ),euclideanTwoToComplex (mfderiv HS (𝓡 2) k x
          (mfderiv (𝓡 1) HS (Subtype.val : (HS).boundary M → M) x v))⟫_ℝ = 0)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (hRead : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[volume.restrict ((c i).domain : Set E)] f ∘ (c i).coordinates.symm)
    (hNonempty : ((HS).boundary M).Nonempty)
    (hAdmitted : ∀ x ∈ (HS).boundary M, mfderiv HS IR f x ≠ 0)
    (j a b dt : κ → C(I,ℝ))
    (hj : ∀ i, j i 0 = j i 1) (ha : ∀ i, a i 0 = a i 1)
    (hb : ∀ i, b i 0 = b i 1) (hdt : ∀ i, dt i 0 = dt i 1)
    (hSgn : ∀ i t, b i t ≠ 0 ∨ 0 < j i t * a i t)
    (hScale : ∀ i t, ∃ s : ℝ, 0 < s ∧ dt i t = s * b i t)
    (hFrame : ∀ i (t : I), surfaceDevelopingCovector k f (e i (standardBoundaryCircle t)) =
      (n i t : ℂ) * Complex.mk (a i t) (b i t)) :=
  let hImm (x : M) := (hko x).isInvertible_mfderiv.injective
  let xB := hNonempty.choose
  let hSeed := exists_interior_developingCovector_ne_zero k hk hImm f hf
    (hAdmitted xB hNonempty.choose_spec)
  let analytic := surfaceWeakPChart_globalC1_offCritical_and_negative_indices hc ho hp hCover
    g weight hweight hweightpos ρ hρ u hWeak hA f hf hRead hSeed.choose_spec.1 hSeed.choose_spec.2
  d.exists_actualMeasuredWinding_eq_indexSum_sub_euler c hc hCover k hk o hko hRef lb hlb
    e heinj hedisj hecover hesmooth hPos n hn f hf analytic.1 hAdmitted
    analytic.2.choose analytic.2.choose_spec j a b dt hj ha hb hdt hSgn hScale hFrame

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_actualMeasuredWinding_of_admittedWeak
