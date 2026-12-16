import SurfaceMeasuredCirclePeriodicRead
import SurfaceMinimizerCovectorResponse

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set Topology TauCeti
open scoped ContDiff ENNReal Manifold NNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓘(ℝ,E₁)
local notation "IR" => 𝓘(ℝ,ℝ)
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((HS).boundary M)

variable {M ι α : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Fintype α] [Nonempty (Bd M)]
  [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]
  {c : ι → RelativelyCompactSurfaceChart M} (hc : ∀ i, (c i).chart ∈ atlas H M)
  (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local instance measuredCurrentFaceReadsBoundaryManifold : IsManifold IB ∞ (Bd M) := isManifold_boundary M
variable [IsManifold IB 1 (Bd M)]

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop
local notation "Trace" => BoundaryTraceSpace (p := p) c hc
local notation "Test" => C^∞⟮IB, Bd M; IR, ℝ⟯

include hp in
/-- Read the continuous representative of the measured weak current on
every real parameter of the actual component circles. The same scalar
supplies the continuous chart covectors on the closed chart cores. -/
theorem exists_surfaceMeasuredCurrent_faceReads_of_weak
    (l : Manifold.OrientationLift HS M (Fin 2))
    (hl : l.modelOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation)
    {eligible : Type*} (j₀ : eligible → ι) (base : eligible → Bd M)
    (hcPref : ∀ j, (c (j₀ j)).chart = chartAt H (base j).val)
    (hcCover : ∀ x : Bd M, ∃ i, x.val ∈ (c (j₀ i)).innerSource)
    (hcSign : ∀ j (x : Bd M), x.val ∈ (c (j₀ j)).innerSource →
      ∀ hx : x.val ∈ (chartAt H (base j).val).source, l.sign (base j).val ⟨x.val, hx⟩ = 1)
    (C : E₁ ≃L[ℝ] ℝ) (hC : ∀ y, C y = y 0)
    (e : α → Circle → Bd M) (he : ∀ j, IsLocalDiffeomorph IB IB ∞ (e j))
    (heInj : ∀ j, Injective (e j)) (heDis : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (heCover : ∀ x, ∃ i z, e i z = x)
    (heOr : ∀ j z, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.model (I := IB) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation (by simp))
      (Manifold.Orientation.mk l.boundary)
      (fun y : E₁ => e j (Circle.exp ((2 * Real.pi) * C y))) z)
    (density : α → Circle → ℝ≥0) (hdensity : ∀ i, Continuous (density i))
    (hdPos : ∀ i z, 0 < density i z)
    (g : SurfaceMetricInCharts c) (weight : M → ℝ) (hweight : Continuous weight) (hweight₀ : ∀ x, 0 ≤ weight x)
    (ρ : SmoothPartitionOfUnity ι HS M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (Λ : Trace →L[ℝ] ℝ)
    (hΛ : let part := surfaceWeightedPartition c hc ho g weight ρ hρ
      ∀ z : V, Λ (T z) = (a).metricFluxIntegral part.metric part.weighted u.val z.val)
    (f : M → ℝ) (hf : ContMDiff HS IR 1 f)
    (hfRead : ∀ i, (W1p.value (u.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
      f ∘ (c i).coordinates.symm) :
    ∃ (J : C(Bd M,ℝ)) (L : Test →ₗ[ℝ] Trace),
      (∀ k : Test, Λ (L k) = ∫ x, k x * J x ∂circleComponentMeasuredBoundary e density) ∧
      (∀ (k : Test) (F : M → ℝ) (z : V), Continuous F →
        (∀ x : Bd M, F x.val = k x) →
        (∀ i, (W1p.value (z.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
          F ∘ (c i).coordinates.symm) → L k = T z) ∧
      let x (i : α) (t : ℝ) := e i (Circle.exp ((2 * Real.pi) * t))
      ∀ i t, ∃ (r : ι) (t' : ℝ) (m : ℤ) (s : ℝ),
        t' = t+m ∧ 0 < s ∧ (x i t').val ∈ (c r).source ∧
        let y (z : ℝ) := (chartProductCoordinates ((c r).coordinates (x i z).val)).2
        y t' ∈ (c r).innerBoundaryWindow ∧ HasDerivAt y (-s) t' ∧
        ((c r).coordinates ∘ fun z : ℝ => (x i z).val) =ᶠ[𝓝 t'] (fun z => surfaceBoundaryLine (y z)) ∧
        J (x i t') = -s * (surfaceChartFluxVector p.toReal g weight r (surfaceChartCovector f (c r)) (0,y t')).1 /
          (density i (Circle.exp ((2 * Real.pi) * t')) : ℝ) := by
  let v (i : ι) := surfaceChartCovector f (c i)
  have hv := weakSection_closedChartCovectors hc ho hpTop u hf hfRead
  obtain ⟨S,B,i,A,sp,hCover,hArc,_,hsp,hFace⟩ :=
    exists_measuredCurrentRectangleCover_of_circles hc ho hp hpTop
      l hl j₀ base hcPref hcCover hcSign C hC
      e he heInj heDis heCover heOr density hdensity hdPos g weight hweight u
      v (fun j => (hv j).2) (fun j => (hv j).1)
  obtain ⟨J,L,hJ,hPair,hNormal,hTrace⟩ :=
    exists_surfaceMeasuredCurrent_on_circleArcs hc ho hp hpTop e
      (fun j => (he j).isLocalHomeomorph.continuous) heCover density hdensity hdPos
      g weight hweight hweight₀ ρ hρ u Λ hΛ v B hCover i A sp (fun j => (hArc j).2)
      (fun j t ht => (hFace j t ht).2.2.2.2)
  refine ⟨⟨J,hJ⟩,L,hPair,hTrace,?_⟩
  intro x i₀ t
  obtain ⟨j,t',m,ht',hComponent,hm,_,_,hSpeed,_,hInner,hy,_,hGerm,hVel,_⟩ :=
    exists_surfaceMeasuredCircle_periodicFaceRead hc ho hpTop e heInj heDis
      density hdPos g weight u v J B i A sp hCover hArc hsp hFace hNormal i₀ t
  refine ⟨(B j).chart,t',m,sp j t',hm,hSpeed,
    (c (B j).chart).innerSource_subset_source hInner,hy,hVel,hGerm,?_⟩
  have hJ' := hNormal j t' ht'
  dsimp only at hJ'
  rw [hComponent] at hJ'
  exact hJ'

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceMeasuredCurrent_faceReads_of_weak
