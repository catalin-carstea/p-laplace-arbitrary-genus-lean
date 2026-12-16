import SurfaceCanonicalMeasuredWinding
import SurfaceMeasuredAdmissibleMaximum
import SurfaceWeakRepresentativeUniqueness
import SurfaceWeightedTraceEnergyUniqueness

noncomputable section

set_option maxHeartbeats 9200000
set_option synthInstance.maxHeartbeats 300000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open AlgebraicTopology Bundle Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti unitInterval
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

variable {M : Type} {ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι]
  [Fintype (ConnectedComponents (Bd M))] [Nonempty (Bd M)]
  [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]

local instance canonicalMaximumBoundaryManifold : IsManifold IB ∞ ((HS).boundary M) :=
  isManifold_boundary M

/-- The measured maximum data and its identification with the bulk solutions. -/
def CanonicalMeasuredMaximum
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type _))
    (weight : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (e : ConnectedComponents (Bd M) → C(Circle, Bd M))
    (density : ConnectedComponents (Bd M) → Circle → ℝ≥0)
    (μ : Measure (Bd M)) (FSeed : M → ℝ) : Prop := (by
  exact
        let K := ConnectedComponents (Bd M)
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
        let x (i : K) (t : ℝ) := e i (standardBoundaryCircle t)
          ∃ (u : Test → V) (F : Test → M → ℝ) (Λ : Test → Trace →L[ℝ] ℝ)
            (J : Test → C(Bd M,ℝ)) (L : Test → Test →ₗ[ℝ] Trace) (j dt : Test → K → C(I,ℝ)),
            (∀ b : Test, ContMDiff HS IR 1 (F b) ∧ (∀ y : Bd M, F b y.val = b y) ∧
              (∀ i, (W1p.value ((u b).val i) : E → ℝ) =ᵐ[a.chartMeasure i] F b ∘ (c i).coordinates.symm) ∧
              (∀ w : V, T w = T (u b) → bulk (u b) ≤ bulk w) ∧
              (∀ w : V, Λ b (T w) = a.metricFluxIntegral part.metric part.weighted (u b).val w.val) ∧
              (∀ φ : Test, Λ b (L b φ) = ∫ y, φ y * J b y ∂μ) ∧
              (∀ φ : Test, L b φ = T (u φ)) ∧
              L b b = T (u b) ∧
              (∀ i (t : I), j b i t = J b (x i t) ∧ dt b i t =
                deriv (fun s : ℝ => b (x i s)) t / (density i (standardBoundaryCircle t) : ℝ)) ∧
              ((∀ i (t : I), (j b i t,dt b i t) ≠ (0,0)) ↔
                ∀ y ∈ (HS).boundary M, mfderiv HS IR (F b) y ≠ 0)) ∧
            let A := {b : Test // ∀ i (t : I), (j b i t,dt b i t) ≠ (0,0)}
            let genus := (surfaceGenus (BoundaryCappedSpace capBoundaryInclusion e) : ℤ)
            let count := (Fintype.card K : ℤ)
            ∃ (hCW : FiniteCWType M) (b₀ : A) (z : A → K → Circle) (m : ∀ b i, Path (z b i) (z b i)),
              (∀ y : Bd M, b₀.val y = FSeed y.val) ∧
              (∀ (b : A) i t, (m b i t : ℂ) = Complex.mk (j b.val i t) (dt b.val i t) /
                ‖Complex.mk (j b.val i t) (dt b.val i t)‖) ∧
              let wind (b : A) := ∑ i, circleWinding (m b i)
              wind b₀ = -@eulerChar M _ hCW ∧ wind b₀ = 2*genus+count-2 ∧
              (∀ b, wind b ≤ wind b₀) ∧
              (∀ b, wind b = wind b₀ ↔ ∀ y, mfderiv HS IR (F b.val) y ≠ 0))

/-- The measured winding of the full smooth voltage family attains the
Euler-characteristic maximum at the trace of an actual noncritical
minimizer in the same weighted problem. -/
theorem Data.exists_canonicalMeasuredMaximum_of_noncritical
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
    (e : ConnectedComponents (Bd M) → C(Circle, Bd M)) (he : ∀ j, IsLocalDiffeomorph IB IB ∞ (e j))
    (heInj : ∀ j, Injective (e j)) (heDis : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (heCover : (⋃ i, range (e i)) = univ)
    (heOr :
      letI : IsManifold (𝓡 1) 1 ((HS).boundary M) := isManifold_boundary M
      ∀ j z, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
        (Manifold.Orientation.mk l.boundary)
        (fun y : E₁ => e j (standardBoundaryCircle (surfaceBoundaryCoordinate y))) z)
    (density : ConnectedComponents (Bd M) → Circle → ℝ≥0)
    (hdensity : ∀ i, Continuous (density i)) (hdPos : ∀ i z, 0 < density i z)
    (μ : Measure (Bd M)) (hMeasure : circleComponentMeasuredBoundary (fun i => e i) density = μ) : (by
      exact
        let pₑ := ENNReal.ofReal p
        let a := toSobolevChartFamily c hc ho
        let V := a.compatibleSubmodule (p := pₑ) ENNReal.ofReal_ne_top
        let T := surfaceBoundaryTraceL c hc ho (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top
        let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
        let part := surfaceWeightedPartition c hc ho g₀ weight ρ hρ
        let bulk (w : V) := ∑ i, ∫ x in (a.domain i : Set E),
          part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (w.val i) x
        ∀ (uSeed : V) (FSeed : M → ℝ), ContMDiff HS IR ∞ FSeed →
          (∀ y, mfderiv HS IR FSeed y ≠ 0) →
          (∀ i, (W1p.value (uSeed.val i) : E → ℝ) =ᵐ[a.chartMeasure i]
            FSeed ∘ (c i).coordinates.symm) →
          (∀ w : V, T w = T uSeed → bulk uSeed ≤ bulk w) →
          CanonicalMeasuredMaximum c hc ho hp g weight ρ hρ e density μ FSeed) := by
  intro pₑ a V T g₀ part bulk uSeed FSeed hSeedSmooth hSeedNZ hSeedRead hSeedMin
  let Test := C^∞⟮IB, Bd M; IR, ℝ⟯
  choose u F Λ J L j dt hF hFB hRead hMin hFlux hPair hTrace hOwn hMeasured hAdmit hCount using
    fun b : Test => d.exists_canonicalMeasuredWinding c hc ho hCover root hRoot hp
      g weight hWeight hPos ρ hρ k hk l hl hko hRef hlb j₀ base hcPref hcCover hcSign
      (fun i => e i) he heInj heDis heCover heOr density hdensity hdPos b
  have hIncl : ContMDiff IB HS ∞ (Subtype.val : Bd M → M) :=
    (isImmersion_subtypeVal_boundary (k := ∞) M).contMDiff
  let bSeed : Test := ⟨fun y : Bd M => FSeed y.val,hSeedSmooth.comp hIncl⟩
  have hT : T (u bSeed) = T uSeed := (hOwn bSeed).symm.trans
    (hTrace bSeed bSeed FSeed uSeed hSeedSmooth.continuous (fun _ => rfl) hSeedRead)
  have hu : u bSeed = uSeed :=
    eq_of_weightedSurfaceTraceEnergy_minimizers c hc ho (ENNReal.one_lt_ofReal.mpr hp)
      ENNReal.ofReal_ne_top hCover root hRoot g₀ weight hWeight.continuous hPos ρ hρ
      (u bSeed) uSeed hT (hMin bSeed) hSeedMin
  have hAE (i : ι) : F bSeed ∘ (c i).coordinates.symm =ᵐ[volume.restrict ((c i).domain : Set E)]
      FSeed ∘ (c i).coordinates.symm := by
    have hSeedChart := hSeedRead i
    rw [← hu] at hSeedChart
    exact (hRead bSeed i).symm.trans hSeedChart
  have hFEq : F bSeed = FSeed :=
    continuousSurface_eq_of_chartAE c hc hCover (hF bSeed).continuous hSeedSmooth.continuous hAE
  have hSeed : ∀ y, mfderiv HS IR (F bSeed) y ≠ 0 :=
    (congrArg (fun G : M → ℝ => ∀ y, mfderiv HS IR G y ≠ 0) hFEq).mpr hSeedNZ
  obtain ⟨hCW,b₀,z,m,hb₀,hm,hMax⟩ := d.exists_measuredAdmissibleMaximum (Manifold.Orientation.mk l)
    e heInj heDis heCover he F j dt hAdmit hCount bSeed hSeed
  unfold CanonicalMeasuredMaximum
  refine ⟨u,F,Λ,J,L,j,dt,?_,hCW,b₀,z,m,?_,hm,hMax⟩
  · intro b
    refine ⟨hF b,hFB b,hRead b,hMin b,hFlux b,?_,?_,hOwn b,hMeasured b,hAdmit b⟩
    · intro φ
      rw [← hMeasure]
      exact hPair b φ
    · intro φ
      exact hTrace b φ (F φ) (u φ) (hF φ).continuous (hFB φ) (hRead φ)
  · intro y
    rw [hb₀]
    rfl

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_canonicalMeasuredMaximum_of_noncritical
