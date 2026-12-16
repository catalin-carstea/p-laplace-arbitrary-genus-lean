import Proof.Glue.GlueSaturated

/-!
# G0.4, weighted and mixed versions

* `glue_sameSurfacePDN_of_effectiveIsometry`: for `p ≠ 2`, a smooth boundary-fixing isometry of
  the effective metrics `σ^{2/(2-p)} g` gives `SameSurfacePDN` of the weighted data.
* `glue_mixedReducedEnergy_surfaceMaximal`: the mixed reduced energy of the saturated structure
  is that of the given structure.
* `glue_mixedReducedEnergy_eq_of_mixedGauge`: the converse of Theorem 11.5 in the given
  structure, for every admissible family (no saturation hypothesis, no orientation hypothesis).
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti Bundle
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

section Transfer

variable {M ι : Type*} [tm : TopologicalSpace M] [T2Space M]
  [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- The mixed reduced energy of the saturated structure is that of the given one. -/
theorem glue_mixedReducedEnergy_surfaceMaximal
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpTop : p ≠ ⊤) (hq : 1 < q) (hqTop : q ≠ ⊤)
    (hpq : p ≤ q)
    (g : IntrinsicMetric M) (σp σq : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := q) c hc) :
    let hc' : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
      fun i => IsManifold.subset_maximalAtlas (hc i)
    let E₀ := surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient
      (SurfaceMetricInCharts.ofIntrinsic c hc g) σp σq ρ hρ
    let G := g.surfaceMaximal
    let η := ρ.surfaceMaximal
    let hη := ρ.surfaceMaximal_isSubordinate hρ
    letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
    letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
    surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc' horient
        (SurfaceMetricInCharts.ofIntrinsic c hc' G) σp σq η hη f = E₀ f := by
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
  have h1 : E₀ f = surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient m' σp σq ρ hρ f := by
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
/-- **G0.4 (weights, `p ≠ 2`).** A smooth boundary-fixing isometry of the effective metrics gives
equal weighted nonlinear DN maps. -/
theorem glue_sameSurfacePDN_of_effectiveIsometry
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g₁ g₂ : IntrinsicMetric M) (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g₁.effectiveMetric p.toReal σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric p.toReal σ₂ hσ₂ hσ₂pos)) :
    SameSurfacePDN hc horient hp hpTop (SurfaceMetricInCharts.ofIntrinsic c hc g₁) σ₁
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂) σ₂ := by
  intro ρ hρ
  rw [reconstructionEffective_reducedEnergy_eq hc horient hp hpTop hp₂ g₁ σ₁ hσ₁ hσ₁pos ρ hρ,
    reconstructionEffective_reducedEnergy_eq hc horient hp hpTop hp₂ g₂ σ₂ hσ₂ hσ₂pos ρ hρ]
  exact glue_sameSurfacePDN_unit_of_isometry c hc horient hcover root hroot hbd hp hpTop _ _ Φ
    hfix hiso ρ hρ

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 11.5, converse, any admissible family.** A smooth diffeomorphism fixing the
nonempty boundary pointwise with `α₂ ∘ Φ = α₁` and `Φ^*(σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁`
gives equal mixed reduced energies (hence equal mixed boundary maps) for every partition. -/
theorem glue_mixedReducedEnergy_eq_of_mixedGauge
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (g₁ g₂ : IntrinsicMetric M) (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : Continuous α₁) (hα₁pos : ∀ x, 0 < α₁ x)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g₁.effectiveMetric r σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric r σ₂ hσ₂ hσ₂pos))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient
        (SurfaceMetricInCharts.ofIntrinsic c hc g₁)
        (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ =
      surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc horient
        (SurfaceMetricInCharts.ofIntrinsic c hc g₂)
        (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ := by
  have hor := surfaceOrientationPreserving_of_boundaryFixing hc horient hcover hbd Φ hfix
  have hK := mg_pulledAtlas_orientation hc horient Φ hcover hor
  have hc' : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun i => IsManifold.subset_maximalAtlas (hc i)
  have h := surfaceMixedReducedEnergy_eq_of_mixedGauge_maximalAtlas Φ c hc' hK hfix hcover hp
    hpTop hq hqTop hpq hr hpType hqType g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₁pos hσ₁ hσ₂ hσ₁pos hσ₂pos hα
    hiso ρ hρ
  funext f
  have h₁ := glue_mixedReducedEnergy_surfaceMaximal c hc horient hpTop hq hqTop hpq g₁
    (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ f
  have h₂ := glue_mixedReducedEnergy_surfaceMaximal c hc horient hpTop hq hqTop hpq g₂
    (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ f
  simp only at h₁ h₂
  rw [← h₁, ← h₂]
  exact congrFun h f

end Forward

end PLaplaceGenus

#print axioms PLaplaceGenus.glue_mixedReducedEnergy_surfaceMaximal
#print axioms PLaplaceGenus.glue_sameSurfacePDN_of_effectiveIsometry
#print axioms PLaplaceGenus.glue_mixedReducedEnergy_eq_of_mixedGauge
