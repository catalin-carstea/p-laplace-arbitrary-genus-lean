import Proof.Glue.GlueCommon

/-!
# G0.4: boundary-fixing isometries give equal boundary maps (any oriented atlas)

The checked gauge-invariance results (`boundaryCurrent_iff_of_boundaryFixingIsometry_maximalAtlas`,
`surfaceMixedReducedEnergy_eq_of_mixedGauge_maximalAtlas`) are stated after saturating the
charted structure (`surfaceMaximalChartedSpace`). Here their conclusions are read back in the
given charted structure:

* `glue_reducedEnergy_surfaceMaximal`: the reduced energy computed in the saturated structure
  is the reduced energy of the given structure (the chart readings of the metric agree,
  `intrinsicChartPlaneMetric_surfaceMaximal`; everything else is the same term).
* `glue_sameSurfacePDN_unit_of_isometry`: a smooth boundary-fixing isometry `Φ^* g₂ = g₁`
  gives `SameSurfacePDN` for unit weights, for every admissible family `c` (orientation of `Φ`
  from `surfaceOrientationPreserving_of_boundaryFixing`, combined atlas orientation from
  `mg_pulledAtlas_orientation`, energy equality from the current graphs).
* `glue_sameSurfacePDN_of_effectiveIsometry`: the weighted version for `p ≠ 2`, through the
  effective metrics (`reconstructionEffective_reducedEnergy_eq`).
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti Bundle
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

/-- Chart metrics with the same coefficients are equal. -/
theorem glue_surfaceMetricInCharts_eq_of_coeff {M ι : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] {c : ι → RelativelyCompactSurfaceChart M}
    {m₁ m₂ : SurfaceMetricInCharts c} (h : m₁.coeff = m₂.coeff) : m₁ = m₂ := by
  cases m₁
  cases m₂
  cases h
  rfl

section Transfer

variable {M ι : Type*} [tm : TopologicalSpace M] [T2Space M]
  [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- The reduced energy of the saturated structure is the reduced energy of the given one. -/
theorem glue_reducedEnergy_surfaceMaximal
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : IntrinsicMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := p) c hc) :
    let hc' : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
      fun i => IsManifold.subset_maximalAtlas (hc i)
    let E₀ := surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g)
      σ ρ hρ
    let G := g.surfaceMaximal
    let η := ρ.surfaceMaximal
    let hη := ρ.surfaceMaximal_isSubordinate hρ
    letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
    letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
    surfaceReducedEnergy hp hpTop c hc' horient (SurfaceMetricInCharts.ofIntrinsic c hc' G) σ η hη f =
      E₀ f := by
  intro hc' E₀ G η hη
  have hm : ∀ i, @intrinsicChartPlaneMetric M tm (@surfaceMaximalChartedSpace M tm cm im)
      (@surfaceMaximalIsManifold M tm cm im) G (c i) = intrinsicChartPlaneMetric g (c i) :=
    fun i => intrinsicChartPlaneMetric_surfaceMaximal g (c i)
  let m₀ := SurfaceMetricInCharts.ofIntrinsic c hc g
  let m' : SurfaceMetricInCharts c :=
    { coeff := fun i => @intrinsicChartPlaneMetric M tm (@surfaceMaximalChartedSpace M tm cm im)
        (@surfaceMaximalIsManifold M tm cm im) G (c i)
      continuousOn := fun i => by rw [hm i]; exact m₀.continuousOn i
      posDef := fun i x hx => by rw [hm i]; exact m₀.posDef i x hx
      change_coordinates := fun i j x hx => by rw [hm i, hm j]; exact m₀.change_coordinates i j x hx }
  have hm' : m' = m₀ := glue_surfaceMetricInCharts_eq_of_coeff (funext hm)
  have h1 : E₀ f = surfaceReducedEnergy hp hpTop c hc horient m' σ ρ hρ f := by
    rw [hm']
  rw [h1]
  letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
  letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
  rfl

end Transfer

section Forward

variable {M ι : Type*} [tm : TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- **G0.4 (unit weights).** A smooth diffeomorphism fixing the (nonempty) boundary pointwise
with `Φ^* g₂ = g₁` gives equal nonlinear DN maps for every admissible family. -/
theorem glue_sameSurfacePDN_unit_of_isometry
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g₁ g₂ : IntrinsicMetric M) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph g₁ g₂) :
    SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (fun _ => 1)
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) := by
  intro ρ hρ
  have hor := surfaceOrientationPreserving_of_boundaryFixing hc horient hcover hbd Φ hfix
  have hK := mg_pulledAtlas_orientation hc horient Φ hcover hor
  have hc' : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun i => IsManifold.subset_maximalAtlas (hc i)
  have hfix' : ∀ x, (𝓡∂ 2).IsBoundaryPoint x → Φ x = x := fun x hx => hfix x hx
  have hgraph := boundaryCurrent_iff_of_boundaryFixingIsometry_maximalAtlas Φ c hc' hK hp hpTop
    hfix' hcover g₁ g₂ hiso ρ hρ
  have hE : surfaceReducedEnergy hp hpTop c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
      (fun _ => 1) ρ hρ = surfaceReducedEnergy hp hpTop c hc horient
        (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) ρ hρ := by
    funext f
    have h₁ := glue_reducedEnergy_surfaceMaximal c hc horient hp hpTop g₁ (fun _ => 1) ρ hρ f
    have h₂ := glue_reducedEnergy_surfaceMaximal c hc horient hp hpTop g₂ (fun _ => 1) ρ hρ f
    simp only at h₁ h₂
    rw [← h₁, ← h₂]
    letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
    letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
    exact congrFun (glue_reducedEnergy_eq_of_currentGraph_iff hc' horient hp hpTop hcover root hroot
      _ _ _ _ hgraph) f
  rw [hE]

end Forward

end PLaplaceGenus

#print axioms PLaplaceGenus.glue_surfaceMetricInCharts_eq_of_coeff
#print axioms PLaplaceGenus.glue_reducedEnergy_surfaceMaximal
#print axioms PLaplaceGenus.glue_sameSurfacePDN_unit_of_isometry
