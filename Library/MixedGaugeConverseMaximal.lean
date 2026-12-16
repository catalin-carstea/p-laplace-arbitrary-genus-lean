import MixedGaugeConverse
import SurfaceMaximalCharts
import SurfacePulledChartMaximal

/-!
# Theorem 11.5, converse: the saturated atlas

`surfaceMixedReducedEnergy_eq_of_mixedGauge` asks that the pulled-back charts `(c i).pullbackChart Φ`
belong to `atlas`. For the given charted structure this holds only in the maximal smooth atlas, so
here the conclusion is stated after saturating the atlas (`surfaceMaximalChartedSpace`), exactly as
in `boundaryCurrent_iff_of_boundaryFixingIsometry_maximalAtlas`. The original charts need only lie
in the maximal atlas; the pulled-back charts then do so automatically
(`pullbackChart_mem_maximalAtlas`). The data `Φ`, `g_k`, `ρ` are transported by the
`surfaceMaximal` views, which keep the underlying functions.

* `surfaceMixedReducedEnergy_eq_of_mixedGauge_maximalAtlas`
* `surfaceMixedCurrent_eq_of_mixedGauge_maximalAtlas`
-/

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [tm : TopologicalSpace M] [T2Space M] [CompactSpace M]
  [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 11.5, converse (energies), saturated atlas.** For a smooth boundary-fixing `Φ`
satisfying `eq:mixgauge` (intrinsic form) and charts `c` in the maximal atlas whose union with their
pullbacks is orientation-compatible, the mixed reduced energies of `(g₁, α₁, σ₁)` and
`(g₂, α₂, σ₂)` coincide on the full trace space `X_q(c)` of the saturated structure. -/
theorem surfaceMixedReducedEnergy_eq_of_mixedGauge_maximalAtlas
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (horient :
      let d := Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)
      ∀ i j, ∀ q ∈ ((d i).coordinateChange (d j)).source,
        0 < (fderivWithin ℝ ((d i).coordinateChange (d j))
          ((d i).coordinateChange (d j)).source q).det)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (g₁ g₂ : IntrinsicMetric M) (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : Continuous α₁) (hα₁pos : ∀ x, 0 < α₁ x)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g₁.effectiveMetric r σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric r σ₂ hσ₂ hσ₂pos))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let G₁ := g₁.surfaceMaximal
    let G₂ := g₂.surfaceMaximal
    let η := ρ.surfaceMaximal
    let hη := ρ.surfaceMaximal_isSubordinate hρ
    letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
    letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
    surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc
        (fun i j => horient (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c hc G₁)
        (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) η hη =
      surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc
        (fun i j => horient (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c hc G₂)
        (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) η hη := by
  have hiso' := hiso.surfaceMaximal
  let Φ' := Φ.surfaceMaximal
  have hd := fun i => (c i).pullbackChart_mem_maximalAtlas Φ (hc i)
  intro G₁ G₂ η hη
  let _ : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
  let _ : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
  have hC : ∀ i, (Sum.elim c (fun j => (c j).pullbackChart Φ'.toHomeomorph) i).chart ∈
      atlas (EuclideanHalfSpace 2) M := by
    intro i
    cases i with
    | inl i => exact hc i
    | inr i => exact hd i
  exact surfaceMixedReducedEnergy_eq_of_mixedGauge Φ' c _ rfl hC horient hfix hcover hp hpTop hq
    hqTop hpq hr hpType hqType G₁ G₂ α₁ α₂ σ₁ σ₂ hα₁ hα₁pos hσ₁ hσ₂
    hσ₁pos hσ₂pos hα hiso' η hη

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 190000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Theorem 11.5, converse (boundary maps), saturated atlas.** The mixed boundary maps agree
on the full trace space `X_q(c)`. -/
theorem surfaceMixedCurrent_eq_of_mixedGauge_maximalAtlas
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M)
    (horient :
      let d := Sum.elim c (fun j => (c j).pullbackChart Φ.toHomeomorph)
      ∀ i j, ∀ q ∈ ((d i).coordinateChange (d j)).source,
        0 < (fderivWithin ℝ ((d i).coordinateChange (d j))
          ((d i).coordinateChange (d j)).source q).det)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hpq : p ≤ q)
    {r : ℝ} (hr : r ≠ 2) (hpType : p.toReal = 2 ∨ p.toReal = r)
    (hqType : q.toReal = 2 ∨ q.toReal = r)
    (g₁ g₂ : IntrinsicMetric M) (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : Continuous α₁) (hα₁pos : ∀ x, 0 < α₁ x)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g₁.effectiveMetric r σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric r σ₂ hσ₂ hσ₂pos))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let G₁ := g₁.surfaceMaximal
    let G₂ := g₂.surfaceMaximal
    let η := ρ.surfaceMaximal
    let hη := ρ.surfaceMaximal_isSubordinate hρ
    letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
    letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
    fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc
        (fun i j => horient (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c hc G₁)
        (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) η hη) =
      fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hpq c hc
        (fun i j => horient (Sum.inl i) (Sum.inl j))
        (SurfaceMetricInCharts.ofIntrinsic c hc G₂)
        (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) η hη) := by
  have h := surfaceMixedReducedEnergy_eq_of_mixedGauge_maximalAtlas Φ c hc
    horient hfix hcover hp hpTop hq hqTop hpq hr hpType hqType g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₁pos hσ₁
    hσ₂ hσ₁pos hσ₂pos hα hiso ρ hρ
  intro G₁ G₂ η hη
  exact congrArg (fderiv ℝ) h

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMixedReducedEnergy_eq_of_mixedGauge_maximalAtlas
#print axioms PLaplaceGenus.surfaceMixedCurrent_eq_of_mixedGauge_maximalAtlas
