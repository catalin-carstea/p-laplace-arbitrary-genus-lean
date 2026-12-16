import SurfaceIsometryCurrent
import SurfaceFixedBoundaryCharts
import SurfaceCoverBoundaryCoordinates
import SurfaceCommonCoverFlux

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-- The graph of a boundary current represented by a bulk solution. -/
def IntrinsicCurrentGraph {V X : Type*} (trace : V → X) (flux : V → V → ℝ)
    (f : X) (Λ : X → ℝ) : Prop :=
  ∃ u, trace u = f ∧ ∀ w, Λ (trace w) = flux u w


/-- Two transports through a common current problem induce the same boundary graph. -/
private theorem intrinsicCurrentGraph_iff_of_common_transport {V W X Y : Type*}
    (T : V → X) (S : W → Y) (F₁ F₂ : V → V → ℝ) (F' : W → W → ℝ)
    (f : X) (Λ : X → ℝ) (Λ' : Y → ℝ) (D : X → Y) (hD : Function.Injective D)
    (A E : V → W) (hA : Function.Surjective A) (hE : Function.Surjective E)
    (htrace : ∀ u, D (T u) = S (A u)) (hflux : ∀ u w, F₁ u w = F' (A u) (A w))
    (hcurrent : ∀ x, Λ' (D x) = Λ x)
    (hiso : ∀ u, (T u = f ∧ ∀ w, Λ (T w) = F₂ u w) ↔
      (S (E u) = D f ∧ ∀ w, Λ' (S w) = F' (E u) w)) :
    IntrinsicCurrentGraph T F₁ f Λ ↔ IntrinsicCurrentGraph T F₂ f Λ := by
  have htransport (u : V) : (T u = f ∧ ∀ w, Λ (T w) = F₁ u w) ↔
      (S (A u) = D f ∧ ∀ w, Λ' (S w) = F' (A u) w) := by
    constructor
    · rintro ⟨huf, hu⟩
      refine ⟨(htrace u).symm.trans (congrArg D huf), ?_⟩
      intro w
      obtain ⟨v, rfl⟩ := hA w
      rw [← htrace, hcurrent, ← hflux, hu]
    · rintro ⟨hu, hw⟩
      refine ⟨hD ((htrace u).trans hu), ?_⟩
      intro v
      rw [← hcurrent, htrace, hflux, hw]
  unfold IntrinsicCurrentGraph
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hE (A u)
    refine ⟨v, (hiso v).mpr ?_⟩
    rw [hv]
    exact (htransport u).mp hu
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := hA (E u)
    refine ⟨v, (htransport v).mpr ?_⟩
    rw [hv]
    exact (hiso u).mp hu

section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

/-- The surface trace as a function on compatible Sobolev sections. -/
noncomputable def intrinsicTraceFunction (hp : 1 < p)
    (u : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    BoundaryTraceSpace (p := p) c hc :=
  surfaceBoundaryTraceL c hc horient hp hpTop u

/-- The unweighted intrinsic flux in a finite surface atlas. -/
noncomputable def intrinsicAtlasFlux
    (g : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u w : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) : ℝ :=
  let a := toSobolevChartFamily c hc horient
  let part := surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g)
    (fun _ => 1) ρ hρ
  a.metricFluxIntegral part.metric part.weighted u.1 w.1

set_option maxHeartbeats 100000 in
noncomputable def intrinsicSurfaceCurrentGraph (hp : 1 < p)
    (g : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := p) c hc) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ) :
    Prop :=
  @IntrinsicCurrentGraph ↥((toSobolevChartFamily c hc horient).compatibleSubmodule hpTop)
    (BoundaryTraceSpace (p := p) c hc)
    (intrinsicTraceFunction (p := p) c hc horient hpTop hp)
    (intrinsicAtlasFlux (p := p) c hc horient hpTop g ρ hρ) f (fun h => Λ h)

include horient in
omit [ChartedSpace (EuclideanHalfSpace 2) M] [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι] in
private theorem restrictOrientation {κ : Type*} (s : κ → ι) : 
    ∀ i j, ∀ q ∈ ((c (s i)).coordinateChange (c (s j))).source,
      0 < (fderivWithin ℝ ((c (s i)).coordinateChange (c (s j)))
        ((c (s i)).coordinateChange (c (s j))).source q).det :=
  fun i j => horient (s i) (s j)

variable [CompactSpace M]
  (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (d' : ι → RelativelyCompactSurfaceChart M)
  (hcharts' : d' = (fun i => pullbackChart (c i) e.toHomeomorph))
  (hp : 1 < p)

local notation "V" => (SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient) hpTop)
local notation "T" => surfaceBoundaryTraceL (p := p) c hc horient hp hpTop

set_option maxHeartbeats 1800000 in
include hcharts' in
private theorem isometryCurrentTransport
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g₁ g₂ : IntrinsicMetric M)
    (hiso : PreservesIntrinsicMetric e.toHomeomorph g₁ g₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := p) c hc) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ)
    : ∀
      (hdc : ∀ i, (d' i).chart ∈ atlas (EuclideanHalfSpace 2) M)
      (hdir : ∀ i j, ∀ q ∈ ((d' i).coordinateChange (d' j)).source,
        0 < (fderivWithin ℝ ((d' i).coordinateChange (d' j)) ((d' i).coordinateChange (d' j)).source q).det)
      (hη' : (ρ.pullbackSurface e).IsSubordinate (fun i => (d' i).source)),
      ∃ (E : V ≃L[ℝ] (SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily d' hdc hdir) hpTop))
        (D : BoundaryTraceSpace (p := p) c hc ≃L[ℝ] BoundaryTraceSpace (p := p) d' hdc),
      (∀ g i, (boundaryTraceCoordinatesL (p := p) d' hdc (D g) i : ℝ → ℝ)
        =ᵐ[volume.restrict (c i).innerBoundaryWindow]
          (boundaryTraceCoordinatesL (p := p) c hc g i : ℝ → ℝ)) ∧
      (∀ u : V, (T u = f ∧ ∀ w : V, Λ (T w) =
        intrinsicAtlasFlux (p := p) c hc horient hpTop g₂ ρ hρ u w) ↔
        ((surfaceBoundaryTraceL (p := p) d' hdc hdir hp hpTop) (E u) = D f ∧ ∀ w : (SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily d' hdc hdir) hpTop),
          (Λ.comp D.symm.toContinuousLinearMap) ((surfaceBoundaryTraceL (p := p) d' hdc hdir hp hpTop) w) =
          intrinsicAtlasFlux (p := p) d' hdc hdir hpTop g₁ (ρ.pullbackSurface e) hη' (E u) w)) := by
  subst d'
  intro hdc hdir hη'
  obtain ⟨E, D, hD, hE⟩ := exists_isometry_atlasCurrentEquiv e c hc hdc horient hp hpTop hcover
    g₁ g₂ hiso (fun _ => 1) ρ hρ
  exact ⟨E, D, hD, fun u => hE f u Λ⟩

end

section

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (e : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
  (C : ι ⊕ ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (C i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((C i).coordinateChange (C j)).source,
    0 < (fderivWithin ℝ ((C i).coordinateChange (C j)) ((C i).coordinateChange (C j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "c" => (fun i => C (Sum.inl i))
local notation "d" => (fun i => C (Sum.inr i))
local notation "hlc" => (fun i => hc (Sum.inl i))
local notation "hrc" => (fun i => hc (Sum.inr i))
local notation "hl" => (fun i j => horient (Sum.inl i) (Sum.inl j))
local notation "hr" => (fun i j => horient (Sum.inr i) (Sum.inr j))
local notation "a" => toSobolevChartFamily c hlc hl
local notation "b" => toSobolevChartFamily d hrc hr
local notation "V" => (SobolevChartFamily.compatibleSubmodule (p := p) a hpTop)
local notation "W" => (SobolevChartFamily.compatibleSubmodule (p := p) b hpTop)
local notation "T" => surfaceBoundaryTraceL (p := p) c hlc hl hp hpTop
local notation "S" => surfaceBoundaryTraceL (p := p) d hrc hr hp hpTop

set_option maxHeartbeats 1400000 in
omit [CompactSpace M] in
private theorem intrinsicAtlasFlux_eq_of_commonSections (hp : 1 < p)
    (g : IntrinsicMetric M)
    (ρ η : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hη : η.IsSubordinate (fun i => (d i).source))
    (u w : V) (u' w' : W)
    (v z : (toSobolevChartFamily C hc horient).compatibleSubmodule hpTop)
    (hvl : ∀ i, v.1 (Sum.inl i) = u.1 i) (hzl : ∀ i, z.1 (Sum.inl i) = w.1 i)
    (hvr : ∀ i, v.1 (Sum.inr i) = u'.1 i) (hzr : ∀ i, z.1 (Sum.inr i) = w'.1 i) :
    intrinsicAtlasFlux (p := p) c hlc hl hpTop g ρ hρ u w =
      intrinsicAtlasFlux (p := p) d hrc hr hpTop g η hη u' w' := by
  unfold intrinsicAtlasFlux
  exact metricFluxIntegral_eq_of_commonSections C hc horient hpTop hp
    (SurfaceMetricInCharts.ofIntrinsic C hc g) (fun _ => 1) continuous_const (fun _ => zero_le_one)
    ρ η hρ hη u w u' w' v z hvl hzl hvr hzr

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 180000 in
private theorem boundaryCurrent_iff_of_isometryTransport
    (hcharts : d = (fun i => pullbackChart (c i) e.toHomeomorph))
    (hfix : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → e x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g₁ g₂ : IntrinsicMetric M)
    (_hiso : PreservesIntrinsicMetric e.toHomeomorph g₁ g₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := p) c hlc) (Λ : BoundaryTraceSpace (p := p) c hlc →L[ℝ] ℝ)
    (hIsometry : ∀ hη' : (ρ.pullbackSurface e).IsSubordinate (fun i => (d i).source),
      ∃ (E : V ≃L[ℝ] W)
        (D : BoundaryTraceSpace (p := p) c hlc ≃L[ℝ] BoundaryTraceSpace (p := p) d hrc),
      (∀ g i, (boundaryTraceCoordinatesL (p := p) d hrc (D g) i : ℝ → ℝ)
        =ᵐ[volume.restrict (c i).innerBoundaryWindow]
          (boundaryTraceCoordinatesL (p := p) c hlc g i : ℝ → ℝ)) ∧
      (∀ u : V, (T u = f ∧ ∀ w : V, Λ (T w) =
        intrinsicAtlasFlux (p := p) c hlc hl hpTop g₂ ρ hρ u w) ↔
        (S (E u) = D f ∧ ∀ w : W, (Λ.comp D.symm.toContinuousLinearMap) (S w) =
          intrinsicAtlasFlux (p := p) d hrc hr hpTop g₁ (ρ.pullbackSurface e) hη' (E u) w))) :
    intrinsicSurfaceCurrentGraph (p := p) c hlc hl hpTop hp g₁ ρ hρ f Λ ↔
    intrinsicSurfaceCurrentGraph (p := p) c hlc hl hpTop hp g₂ ρ hρ f Λ := by
  unfold intrinsicSurfaceCurrentGraph
  have hchart (i : ι) : d i = pullbackChart (c i) e.toHomeomorph := congrFun hcharts i
  let η := ρ.pullbackSurface e
  have hη : η.IsSubordinate (fun i => (d i).source) := by
    simp only [hchart]
    simpa only [pullbackChart_source, Diffeomorph.coe_toHomeomorph] using ρ.pullbackSurface_isSubordinate e hρ
  obtain ⟨E, D, hD, hE⟩ := hIsometry hη
  have hcover' : (⋃ i, (d i).innerSource) = univ := by
    simp only [hchart]
    exact pullbackChart_innerSource_cover c e.toHomeomorph hcover
  obtain ⟨A, B, hB, hcommon, hcoord⟩ :=
    exists_atlasCoverTraceEquiv_preservingCoordinates C hc horient hp hpTop hcover hcover'
      (by simp only [hchart]; exact fun i => (c i).pullbackChart_innerBoundaryWindow e.toHomeomorph)
      (by simp only [hchart]; exact fun i => (c i).innerBoundaryOverlap_pullbackChart_eq e.toHomeomorph (hlc i) hfix)
      (by simp only [hchart]; exact fun i => (c i).surfaceBoundaryTransition_pullbackChart_eqOn_id e.toHomeomorph (hlc i) hfix)
  have hAll : B = D := by
    apply ContinuousLinearEquiv.ext
    funext g
    apply boundaryTraceCoordinatesL_injective (p := p) d hrc
    funext i
    apply Lp.ext
    have hAE := Filter.EventuallyEq.trans (hcoord g i).symm (hD g i).symm
    have hwindow : (d i).innerBoundaryWindow = (c i).innerBoundaryWindow := by
      simp only [hchart]
      exact (c i).pullbackChart_innerBoundaryWindow e.toHomeomorph
    exact ae_mono (Measure.restrict_mono_set volume hwindow.le) hAE
  rw [hAll] at hB
  let F₁ := intrinsicAtlasFlux c hlc hl hpTop g₁ ρ hρ
  let F' := intrinsicAtlasFlux d hrc hr hpTop g₁ η hη
  have hflux (u w : V) : F₁ u w = F' (A u) (A w) := by
    obtain ⟨v, hvl, hvr⟩ := hcommon u
    obtain ⟨z, hzl, hzr⟩ := hcommon w
    exact intrinsicAtlasFlux_eq_of_commonSections C hc horient hpTop hp g₁
      ρ η hρ hη u w (A u) (A w) v z hvl hzl hvr hzr
  exact intrinsicCurrentGraph_iff_of_common_transport
    (intrinsicTraceFunction (p := p) c hlc hl hpTop hp)
    (intrinsicTraceFunction (p := p) d hrc hr hpTop hp)
    F₁ (intrinsicAtlasFlux (p := p) c hlc hl hpTop g₂ ρ hρ) F'
    f (fun h => Λ h) (fun h => (Λ.comp D.symm.toContinuousLinearMap) h)
    D D.injective A E A.surjective E.surjective hB hflux
    (fun x => congrArg Λ (D.symm_apply_apply x)) hE

set_option maxHeartbeats 1600000 in
/-- A boundary-fixing isometry preserves the weak current graph in the original
trace space. The right half of the combined atlas consists of pullback charts. -/
theorem boundaryCurrent_iff_of_boundaryFixingIsometry
    (hcharts : d = (fun i => pullbackChart (c i) e.toHomeomorph))
    (hfix : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → e x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g₁ g₂ : IntrinsicMetric M)
    (hiso : PreservesIntrinsicMetric e.toHomeomorph g₁ g₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := p) c hlc) (Λ : BoundaryTraceSpace (p := p) c hlc →L[ℝ] ℝ) :
    intrinsicSurfaceCurrentGraph (p := p) c hlc hl hpTop hp g₁ ρ hρ f Λ ↔
    intrinsicSurfaceCurrentGraph (p := p) c hlc hl hpTop hp g₂ ρ hρ f Λ := by
  apply boundaryCurrent_iff_of_isometryTransport e C hc horient hp hpTop
    hcharts hfix hcover g₁ g₂ hiso ρ hρ f Λ
  exact fun hη => isometryCurrentTransport c hlc hl hpTop e d hcharts hp
    hcover g₁ g₂ hiso ρ hρ f Λ hrc hr hη

end

#print axioms boundaryCurrent_iff_of_boundaryFixingIsometry

end PLaplaceGenus
