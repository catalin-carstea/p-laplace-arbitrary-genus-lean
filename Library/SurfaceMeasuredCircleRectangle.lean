import SurfaceMeasuredArcDensity
import SurfaceCircleArcBranch

noncomputable section

open Function MeasureTheory Set Metric TauCeti
open scoped ContDiff Manifold ENNReal NNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] := ↥((𝓡∂ 2).boundary M)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Bd M)]
    [MeasurableSpace (Bd M)] [BorelSpace (Bd M)]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas H M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc ho
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop

include hp in
set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- Build the actual weak rectangle's measured-current data from its
circle branch and fixed prescribed density, with the exact speed factor
at every eligible boundary parameter. -/
theorem exists_measuredCurrentRectangle_of_circleArc
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (u : V)
    (j : ι) (r : SurfaceBoundaryRectangle (c j)) (A : SurfaceMeasuredFaceCoordinates (c j) r)
    (v : ChartPlane → Covector)
    (hv : ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = v q)
    (hvC : ContinuousOn v (c j).coordinateClosure)
    (Q : ℝ → Bd M) (hQ : Continuous Q)
    (b : OpenPartialHomeomorph ℝ (Bd M)) (hb : EqOn Q b b.source)
    (hAb : A.window ⊆ b.target)
    (s : ℝ → ℝ) (hs : ContinuousOn s (b.source ∩ Q ⁻¹' A.window))
    (hsPos : ∀ t ∈ b.source ∩ Q ⁻¹' A.window, 0 < s t)
    (hD : ∀ t ∈ b.source ∩ Q ⁻¹' A.window, HasDerivAt (A.coordinate ∘ Q) (-s t) t)
    (density : ℝ → ℝ≥0) (hdensity : ContinuousOn density (b.source ∩ Q ⁻¹' A.window))
    (hdensityPos : ∀ t ∈ b.source ∩ Q ⁻¹' A.window, 0 < density t)
    (μ : Measure (Bd M))
    (hμ : Measure.map Q ((volume.restrict (b.source ∩ Q ⁻¹' A.window)).withDensity
      (fun t => (density t : ℝ≥0∞))) = μ.restrict A.window) :
    ∃ B : MeasuredCurrentRectangle hc ho hpTop g σ u μ,
      B.window = A.window ∧
      (∀ t ∈ b.source ∩ Q ⁻¹' A.window, (B.ratio (A.coordinate (Q t)) : ℝ) =
        (density t : ℝ) / s t) ∧
      (∀ t ∈ b.source ∩ Q ⁻¹' A.window, B.read (A.coordinate (Q t)) = Q t) ∧
      (∀ t ∈ b.source ∩ Q ⁻¹' A.window, B.current (Q t) =
        -s t * (surfaceChartFluxVector p.toReal g σ j v (0, A.coordinate (Q t))).1 /
          (density t : ℝ)) ∧
      B.chart = j := by
  let T := b.source ∩ Q ⁻¹' A.window
  have hT : IsOpen T := b.open_source.inter (A.open_window.preimage hQ)
  have hBInv : LeftInvOn b.symm Q T := by
    intro t ht
    rw [hb ht.1, b.left_inv ht.1]
  have hInj : InjOn Q T := hBInv.injOn
  have hImg : Q '' T = A.window := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht.2
    · intro hx
      have hs₀ := b.map_target (hAb hx)
      have hq : Q (b.symm x) = x := (hb hs₀).trans (b.right_inv (hAb hx))
      exact ⟨b.symm x, ⟨hs₀, by change Q (b.symm x) ∈ A.window; rwa [hq]⟩, hq⟩
  have hInvM : MapsTo b.symm A.window T := by
    intro x hx
    have hs₀ := b.map_target (hAb hx)
    exact ⟨hs₀, by change Q (b.symm x) ∈ A.window; rwa [(hb hs₀).trans (b.right_inv (hAb hx))]⟩
  obtain ⟨ratio, hRatio, hRatioC, hRatioPos, hReadM, hArea, hRatioEq⟩ :=
    A.exists_arc_density Q hQ hT hInj hImg b.symm (b.symm.continuousOn.mono hAb)
      hInvM hBInv s hs hsPos hD density hdensity hdensityPos μ hμ
  let B := measuredCurrentRectangle_of_face hc ho hp hpTop g σ hσ u j r v hv hvC
    μ A.open_window A.read A.coordinate A.smooth_read A.continuous_coordinate A.coordinate_maps
    A.coordinate_read A.read_coordinate A.read_maps A.source_read A.chart_read
    ratio hRatio hRatioC hRatioPos hReadM hArea
  refine ⟨B, rfl, hRatioEq, fun _ ht => A.read_coordinate ht.2, ?_, rfl⟩
  intro t ht
  have hy : A.coordinate (Q t) ∈ r.face := A.coordinate_maps ht.2
  have h := B.current_read (A.coordinate (Q t)) hy
  change (ratio (A.coordinate (Q t)) : ℝ) * B.current (A.read (A.coordinate (Q t))) =
    -(surfaceChartFluxVector p.toReal g σ j v (0, A.coordinate (Q t))).1 at h
  rw [A.read_coordinate ht.2, hRatioEq t ht] at h
  have hd := (show 0 < (density t : ℝ) by exact_mod_cast hdensityPos t ht).ne'
  have hs₀ := (hsPos t ht).ne'
  apply (eq_div_iff hd).2
  field_simp [hs₀] at h
  linarith

#print axioms exists_measuredCurrentRectangle_of_circleArc

end PLaplaceGenus
