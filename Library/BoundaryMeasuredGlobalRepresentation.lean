import BoundaryContinuousCurrentGlue
import BoundaryMeasuredRectangleDensity

noncomputable section

open Function MeasureTheory Set Metric TauCeti
open scoped ContDiff Manifold ENNReal Topology NNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)
private abbrev Plane := ℝ × ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Fintype ι] [Nonempty (Bd M)]
    [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "Test" => C^∞⟮𝓡 1, Bd M; 𝓘(ℝ), ℝ⟯
local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc ho hp hpTop

/-- An actual face of a Sobolev chart, with the prescribed measured
boundary measure in its coordinates and its localized smooth tests. -/
structure MeasuredCurrentRectangle
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (u : V) (μ : Measure (Bd M)) where
  chart : ι
  rectangle : SurfaceBoundaryRectangle (c chart)
  window : Set (Bd M)
  open_window : IsOpen window
  gradient : ChartPlane → Covector
  gradient_read : ∀ᵐ q ∂(a).chartMeasure chart,
    WithLp.ofLp (W1p.gradient (u.val chart) q) = gradient q
  continuous_flux : ContinuousOn (surfaceChartFluxVector p.toReal g σ chart gradient)
    rectangle.closedPositive
  read : ℝ → Bd M
  read_mem : MapsTo read rectangle.face window
  ratio : ℝ → ℝ≥0
  measurable_ratio : Measurable ratio
  measurable_read : AEMeasurable read (((volume : Measure ℝ).restrict rectangle.face).withDensity
    (fun y => (ratio y : ℝ≥0∞)))
  measure_read : Measure.map read (((volume : Measure ℝ).restrict rectangle.face).withDensity
    (fun y => (ratio y : ℝ≥0∞))) = μ.restrict window
  current : Bd M → ℝ
  continuous_current : ContinuousOn current window
  current_read : ∀ y ∈ rectangle.face, (ratio y : ℝ) * current (read y) =
    -(surfaceChartFluxVector p.toReal g σ chart gradient (0,y)).1
  local_test : ∀ k : Test, tsupport k ⊆ window →
    ∃ φ : Plane → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ rectangle.ambient ∧
      (∀ x : Bd M, surfaceRectangleTest (c := c) chart φ x.val = k x) ∧
      (∀ y ∈ rectangle.face, φ (0,y) = k (read y))

set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual weak Sobolev boundary current is represented by a
continuous scalar on the physical boundary with its prescribed measure,
once its rectangle coordinate data have been supplied on a finite cover. -/
theorem exists_surfaceMeasuredCurrent_of_rectangles
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσ₀ : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι HS M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V) (Λ : BoundaryTraceSpace (p := p) c hc →L[ℝ] ℝ)
    (hΛ : let part := surfaceWeightedPartition c hc ho g σ ρ hρ
      ∀ z : V, Λ (T z) = (a).metricFluxIntegral part.metric part.weighted u.val z.val)
    (μ : Measure (Bd M)) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {κ : Type*} [Fintype κ]
    (Q : κ → MeasuredCurrentRectangle hc ho hpTop g σ u μ)
    (hCover : (univ : Set (Bd M)) ⊆ ⋃ i, (Q i).window) :
    ∃ (S : Test →ₗ[ℝ] BoundaryTraceSpace (p := p) c hc) (J : Bd M → ℝ),
      Continuous J ∧ (∀ i, EqOn J (Q i).current (Q i).window) ∧
      (∀ i y, y ∈ (Q i).rectangle.face →
        ((Q i).ratio y : ℝ) * J ((Q i).read y) =
          -(surfaceChartFluxVector p.toReal g σ (Q i).chart (Q i).gradient (0,y)).1) ∧
      (∀ k : Test, Λ (S k) = ∫ x, k x * J x ∂μ) ∧
      (∀ (k : Test) (f : M → ℝ) (z : V), Continuous f →
        (∀ x : Bd M, f x.val = k x) →
        (∀ i, (W1p.value (z.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
          f ∘ (c i).coordinates.symm) → S k = T z) := by
  let : CompactSpace (Bd M) :=
    isCompact_iff_compactSpace.mp (((HS).isClosed_boundary (n := ∞) (by simp)).isCompact)
  let : IsManifold (𝓡 1) ∞ (Bd M) := isManifold_boundary M
  obtain ⟨S, hS⟩ := exists_intrinsicSmoothDatum_traceLinear c hc ho hp hpTop
  let L := Λ.toLinearMap.comp S
  have hLocal (i : κ) (k : Test) (hk : tsupport k ⊆ (Q i).window) :
      L k = ∫ x in (Q i).window, k x * (Q i).current x ∂μ := by
    let q := Q i
    obtain ⟨φ, hφ, hφs, hTrace, hφread⟩ := q.local_test k hk
    exact surfaceBoundaryCurrent_localMeasured_pairing hc ho hp hpTop g σ hσ hσ₀
      ρ hρ u Λ hΛ S hS q.chart q.rectangle q.gradient q.gradient_read q.continuous_flux
      μ q.open_window q.read q.ratio q.measurable_ratio q.measurable_read q.measure_read
      q.current q.continuous_current q.current_read k φ hφ hφs hTrace hφread
  obtain ⟨J, hJ, hAgree, hPair⟩ := exists_continuousCurrent_of_local_pairings μ
    (fun i => (Q i).window) (fun i => (Q i).open_window) hCover L
    (fun i => (Q i).current) (fun i => (Q i).continuous_current) hLocal
  refine ⟨S, J, hJ, hAgree, ?_, hPair, hS⟩
  intro i y hy
  rw [hAgree i ((Q i).read_mem hy)]
  exact (Q i).current_read y hy

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceMeasuredCurrent_of_rectangles
