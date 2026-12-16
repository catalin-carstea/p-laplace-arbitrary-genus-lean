import SurfaceCanonicalMeasuredApplication
import SurfaceCanonicalMeasuredConformalPhase

noncomputable section

set_option maxHeartbeats 9200000
set_option synthInstance.maxHeartbeats 300000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true

open AlgebraicTopology Bundle Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti unitInterval
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Elementwise NNReal

namespace PLaplaceGenus.SurfaceExtension

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E" => ChartPlane
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((HS).boundary M)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]
  [Nonempty (Bd M)]
  [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]

local instance measuredDevelopingBoundaryManifold17EC : IsManifold IB ∞ ((HS).boundary M) :=
  isManifold_boundary M

/-- Variant of `G17Endpoint` (also exporting a root chart). Copy of `Data.exists_canonicalMeasuredMaximum_of_developing` (SurfaceCanonicalMeasuredApplication)
that also exports the inner-source cover and the positivity of `k` in the chosen charts.
Choose the positively oriented preferred atlas and actual positive boundary
circles for the measured maximum. The seed is produced in exactly the chosen
weighted trace problem, and the circle density reads the prescribed measure. -/
theorem Data.exists_canonicalMeasuredMaximum_of_developing_rooted
    (d : Data M)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (weight : M → ℝ) (hWeight : ContMDiff HS IR ∞ weight) (hPos : ∀ x, 0 < weight x)
    (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k)
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      standardDevelopingOrientation k x)
    (hPreferred : ∀ y q, q ∈ (extChartAt HS y).target →
      0 < (fderivWithin ℝ (k ∘ (extChartAt HS y).symm) (extChartAt HS y).target q).det)
    (μ : Measure (Bd M))
    (hDensity : ∀ (finite : Fintype (ConnectedComponents (Bd M)))
      (e : ConnectedComponents (Bd M) → C(Circle, Bd M)),
      (∀ i, IsLocalDiffeomorph IB IB ∞ (e i)) →
      (∀ i, Injective (e i)) → Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) →
      (⋃ i, range (e i)) = univ →
      letI := finite
      ∃ density : ConnectedComponents (Bd M) → Circle → ℝ≥0,
        (∀ i, Continuous (density i)) ∧ (∀ i z, 0 < density i z) ∧
        circleComponentMeasuredBoundary (fun i => e i) density = μ)
    (hSeed : ∀ (s : Finset M) (sB : Finset (Bd M))
      (c : (s ⊕ sB) → RelativelyCompactSurfaceChart M)
      (hc : ∀ i, (c i).chart ∈ atlas H M)
      (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
        0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det),
      (⋃ i, (c i).innerSource) = univ →
      (∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (k ∘ (c i).coordinates.symm) q).det) →
      ∀ root : s ⊕ sB, (c root).center.val 0 = 0 →
      ∀ (ρ : SmoothPartitionOfUnity (s ⊕ sB) HS M univ)
        (hρ : ρ.IsSubordinate (fun i => (c i).source)),
      let pₑ := ENNReal.ofReal p
      let a := toSobolevChartFamily c hc ho
      let V := a.compatibleSubmodule (p := pₑ) ENNReal.ofReal_ne_top
      let T := surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
      let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
      let part := surfaceWeightedPartition c hc ho g₀ weight ρ hρ
      let bulk (w : V) := ∑ i, ∫ x in (a.domain i : Set E),
        part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (w.val i) x
      ∃ (uSeed : V) (FSeed : M → ℝ), ContMDiff HS IR ∞ FSeed ∧
        (∀ y, mfderiv HS IR FSeed y ≠ 0) ∧
        (∀ i, (W1p.value (uSeed.val i) : E → ℝ) =ᵐ[a.chartMeasure i]
          FSeed ∘ (c i).coordinates.symm) ∧
        (∀ w : V, T w = T uSeed → bulk uSeed ≤ bulk w)) : (by
      exact
        let K := ConnectedComponents (Bd M)
        ∃ (s : Finset M) (sB : Finset (Bd M))
          (c : (s ⊕ sB) → RelativelyCompactSurfaceChart M)
          (hc : ∀ i, (c i).chart ∈ atlas H M)
          (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
            0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
              ((c i).coordinateChange (c j)).source q).det)
          (ρ : SmoothPartitionOfUnity (s ⊕ sB) HS M univ)
          (hρ : ρ.IsSubordinate (fun i => (c i).source))
          (finite : Fintype K) (e : K → C(Circle, Bd M))
          (density : K → Circle → ℝ≥0),
          letI := finite
          (⋃ i, (c i).innerSource) = univ ∧ (∃ root, (c root).center.val 0 = 0) ∧
          (∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (k ∘ (c i).coordinates.symm) q).det) ∧
          circleComponentMeasuredBoundary (fun i => e i) density = μ ∧
          (∀ i, IsLocalDiffeomorph IB IB ∞ (e i)) ∧
          (∀ i, Injective (e i)) ∧ Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧
          (⋃ i, range (e i)) = univ ∧
          (∀ i, Continuous (density i)) ∧ (∀ i z, 0 < density i z) ∧
          letI : IsManifold (𝓡 1) 1 ((HS).boundary M) := isManifold_boundary M
          (∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
            (Manifold.Orientation.mk l.boundary)
            (fun z : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y) ∧
          let pₑ := ENNReal.ofReal p
          let a := toSobolevChartFamily c hc ho
          let V := a.compatibleSubmodule (p := pₑ) ENNReal.ofReal_ne_top
          let T := surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
          let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
          let part := surfaceWeightedPartition c hc ho g₀ weight ρ hρ
          let bulk (w : V) := ∑ i, ∫ x in (a.domain i : Set E),
            part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (w.val i) x
          ∃ (uSeed : V) (FSeed : M → ℝ), ContMDiff HS IR ∞ FSeed ∧
            (∀ y, mfderiv HS IR FSeed y ≠ 0) ∧
            (∀ i, (W1p.value (uSeed.val i) : E → ℝ) =ᵐ[a.chartMeasure i]
              FSeed ∘ (c i).coordinates.symm) ∧
            (∀ w : V, T w = T uSeed → bulk uSeed ≤ bulk w) ∧
            CanonicalMeasuredMaximum c hc ho hp g weight ρ hρ e density μ FSeed) := by
  let _ : IsManifold (𝓡 1) ∞ ((HS).boundary M) := isManifold_boundary M
  let _ : IsManifold (𝓡 1) 1 ((HS).boundary M) := isManifold_boundary M
  let _ : CompactSpace ((HS).boundary M) :=
    isCompact_iff_compactSpace.mp ((HS).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact
  let anchor : Bd M := Classical.choice inferInstance
  obtain ⟨s,sB,c,hc,ho,hCover,⟨root,hRoot⟩,⟨ρ,hρ⟩,hRef,hcPref,hcCover,hcSign⟩ :=
    exists_measuredPreferredAtlas_of_developing k hk l hl hko hPreferred anchor
  obtain ⟨finite,e,he,heInj,heDis,heCover,heOr⟩ :=
    exists_positiveBoundaryCircleFamily (N := ((HS).boundary M)) (Manifold.Orientation.mk l.boundary)
  let _ := finite
  obtain ⟨density,hdensity,hdPos,hMeasure⟩ := hDensity finite e he heInj heDis heCover
  obtain ⟨uSeed,FSeed,hSeedSmooth,hSeedNZ,hSeedRead,hSeedMin⟩ :=
    hSeed s sB c hc ho hCover hRef root hRoot ρ hρ
  have hMaximum := d.exists_canonicalMeasuredMaximum_of_noncritical c hc ho hCover root hRoot hp
    g weight hWeight hPos ρ hρ k hk l hl hko hRef (boundaryOrientation_mk l)
    Sum.inr (fun j : sB => j.val) hcPref hcCover hcSign e he heInj heDis heCover heOr
    density hdensity hdPos μ hMeasure uSeed FSeed hSeedSmooth hSeedNZ hSeedRead hSeedMin
  refine ⟨s,sB,c,hc,ho,ρ,hρ,finite,e,density,hCover,⟨root,hRoot⟩,hRef,hMeasure,he,heInj,heDis,heCover,hdensity,hdPos,heOr,
    uSeed,FSeed,hSeedSmooth,hSeedNZ,hSeedRead,hSeedMin,?_⟩
  exact hMaximum


set_option backward.isDefEq.respectTransparency false in
/-- Copy of `Data.exists_canonicalMeasuredMaximum_of_conformalPhase` exporting the inner-source
cover and the positivity of `k` in the chosen charts.  The weighted Wolff seed in the selected atlas attains the canonical measured winding maximum. -/
theorem Data.exists_canonicalMeasuredMaximum_of_conformalPhase_rooted
    (d : Data M)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (weight : M → ℝ) (hWeight : ContMDiff HS IR ∞ weight) (hPos : ∀ x, 0 < weight x)
    (U : Opens d.Space) (hU : range d.inclusion ⊆ U)
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ y, Injective (mfderiv IA IA κ y))
    (logFactor : U → ℝ) (hlog : ContMDiff IA IR ∞ logFactor)
    (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k)
    (hDeveloping : k = fun x => κ ⟨d.inclusion x,hU (mem_range_self x)⟩)
    (hMetric : ∀ x (v w : TangentSpace HS x), g.toContinuousRiemannianMetric.inner x v w =
      Real.exp (2 * logFactor ⟨d.inclusion x,hU (mem_range_self x)⟩) *
        @inner ℝ E _ (mfderiv HS IA k x v) (mfderiv HS IA k x w))
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt (Manifold.Orientation.mk l)
      standardDevelopingOrientation k x)
    (hPreferred : ∀ y q, q ∈ (extChartAt HS y).target →
      0 < (fderivWithin ℝ (k ∘ (extChartAt HS y).symm) (extChartAt HS y).target q).det)
    (μ : Measure (Bd M))
    (hDensity : ∀ (finite : Fintype (ConnectedComponents (Bd M)))
      (e : ConnectedComponents (Bd M) → C(Circle, Bd M)),
      (∀ i, IsLocalDiffeomorph IB IB ∞ (e i)) →
      (∀ i, Injective (e i)) → Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) →
      (⋃ i, range (e i)) = univ →
      letI := finite
      ∃ density : ConnectedComponents (Bd M) → Circle → ℝ≥0,
        (∀ i, Continuous (density i)) ∧ (∀ i z, 0 < density i z) ∧
        circleComponentMeasuredBoundary (fun i => e i) density = μ) : (by
      exact
        let K := ConnectedComponents (Bd M)
        ∃ (s : Finset M) (sB : Finset (Bd M))
          (c : (s ⊕ sB) → RelativelyCompactSurfaceChart M)
          (hc : ∀ i, (c i).chart ∈ atlas H M)
          (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
            0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
              ((c i).coordinateChange (c j)).source q).det)
          (ρ : SmoothPartitionOfUnity (s ⊕ sB) HS M univ)
          (hρ : ρ.IsSubordinate (fun i => (c i).source))
          (finite : Fintype K) (e : K → C(Circle, Bd M))
          (density : K → Circle → ℝ≥0),
          letI := finite
          (⋃ i, (c i).innerSource) = univ ∧ (∃ root, (c root).center.val 0 = 0) ∧
          (∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ (k ∘ (c i).coordinates.symm) q).det) ∧
          circleComponentMeasuredBoundary (fun i => e i) density = μ ∧
          (∀ i, IsLocalDiffeomorph IB IB ∞ (e i)) ∧
          (∀ i, Injective (e i)) ∧ Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧
          (⋃ i, range (e i)) = univ ∧
          (∀ i, Continuous (density i)) ∧ (∀ i z, 0 < density i z) ∧
          letI : IsManifold (𝓡 1) 1 ((HS).boundary M) := isManifold_boundary M
          (∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
            (Manifold.Orientation.mk l.boundary)
            (fun z : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y) ∧
          let pₑ := ENNReal.ofReal p
          let a := toSobolevChartFamily c hc ho
          let V := a.compatibleSubmodule (p := pₑ) ENNReal.ofReal_ne_top
          let T := surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
          let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
          let part := surfaceWeightedPartition c hc ho g₀ weight ρ hρ
          let bulk (w : V) := ∑ i, ∫ x in (a.domain i : Set E),
            part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (w.val i) x
          ∃ (uSeed : V) (FSeed : M → ℝ), ContMDiff HS IR ∞ FSeed ∧
            (∀ y, mfderiv HS IR FSeed y ≠ 0) ∧
            (∀ i, (W1p.value (uSeed.val i) : E → ℝ) =ᵐ[a.chartMeasure i]
              FSeed ∘ (c i).coordinates.symm) ∧
            (∀ w : V, T w = T uSeed → bulk uSeed ≤ bulk w) ∧
            CanonicalMeasuredMaximum c hc ho hp g weight ρ hρ e density μ FSeed) := by
  subst k
  refine d.exists_canonicalMeasuredMaximum_of_developing_rooted hp g weight hWeight hPos
    _ hk l hl hko hPreferred μ hDensity ?_
  intro s sB c hc ho hCover hRef root hRoot ρ hρ
  exact d.exists_noncriticalPrescribedWeightSeed (ENNReal.one_lt_ofReal.mpr hp)
    ENNReal.ofReal_ne_top U hU κ hκ hImm logFactor hlog weight hWeight hPos
    c hc ho hCover g ρ hρ hRef hMetric

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_canonicalMeasuredMaximum_of_developing_rooted
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_canonicalMeasuredMaximum_of_conformalPhase_rooted
