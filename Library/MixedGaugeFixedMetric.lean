import WeightRecoveryIntrinsic

/-!
# Theorem 11.5 (`th:mixedrecovery`): the gauge on a fixed metric

`eq:mixgauge` asks for one smooth boundary-fixing diffeomorphism `Φ` with
`α₂ ∘ Φ = α₁` and `Φ^* (σ₂^{2/(2-p)} g₂) = σ₁^{2/(2-p)} g₁`. When `g₁ = g₂ = g` is a known
smooth metric and `p ≠ 2`, the second identity makes `Φ` a boundary-fixing conformal
self-map of `g`, hence `Φ = id` (`lem:conf`); then both identities read `α₁ = α₂` and
`σ₁ = σ₂`. Both `p < 2` and `p > 2` are covered (only `p ≠ 2` is used).

The metric identity is taken in the chart form `MetricPullbackInCharts` (positive chart
Jacobians, `Jᵀ h₂(Φ x) J = h₁(x)` at interior points), as in `WeightRecoveryEffective.lean`
and `MixedCommonMap.lean`; an intrinsic form for orientation-preserving `Φ` is also given.

* `mixedGauge_fixedMetric` : chart form.
* `mixedGauge_fixedMetric_of_lt_two`, `mixedGauge_fixedMetric_of_two_lt` : the two regimes.
* `mixedGauge_fixedMetric_intrinsic` : intrinsic form (`PreservesIntrinsicMetric`).
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [Fintype ι] in
/-- **Theorem 11.5, fixed metric (chart form).** Let `g` be a smooth chart metric, `p ≠ 2`,
and `α₁, α₂, σ₁, σ₂` continuous positive weights. A smooth boundary-fixing diffeomorphism `Φ`
with `α₂ ∘ Φ = α₁` and `Φ^* (σ₂^{2/(2-p)} g) = σ₁^{2/(2-p)} g` (chart form, positive
Jacobians) is the identity, and `α₁ = α₂`, `σ₁ = σ₂`. -/
theorem mixedGauge_fixedMetric [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : SurfaceMetricInCharts c) (hg : g.IsSmooth) {p : ℝ} (hp : p ≠ 2)
    (α₁ α₂ σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (h : MetricPullbackInCharts c Φ (g.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    (Φ : M → M) = id ∧ α₁ = α₂ ∧ σ₁ = σ₂ := by
  obtain ⟨hid, hσ⟩ := eq_id_and_weight_eq_of_effectiveMetricPullback hc horient hcover hbd g hg hp
    σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos Φ hfix h
  refine ⟨hid, funext fun x => ?_, hσ⟩
  have hx : Φ x = x := congrFun hid x
  rw [← hα x, hx]

omit [Fintype ι] in
/-- The fixed-metric gauge statement in the sublinear regime `p < 2`. -/
theorem mixedGauge_fixedMetric_of_lt_two [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : SurfaceMetricInCharts c) (hg : g.IsSmooth) {p : ℝ} (hp : p < 2)
    (α₁ α₂ σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (h : MetricPullbackInCharts c Φ (g.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    (Φ : M → M) = id ∧ α₁ = α₂ ∧ σ₁ = σ₂ :=
  mixedGauge_fixedMetric hc horient hcover hbd g hg hp.ne α₁ α₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos
    Φ hfix hα h

omit [Fintype ι] in
/-- The fixed-metric gauge statement in the superlinear regime `p > 2`. -/
theorem mixedGauge_fixedMetric_of_two_lt [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : SurfaceMetricInCharts c) (hg : g.IsSmooth) {p : ℝ} (hp : 2 < p)
    (α₁ α₂ σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (h : MetricPullbackInCharts c Φ (g.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    (Φ : M → M) = id ∧ α₁ = α₂ ∧ σ₁ = σ₂ :=
  mixedGauge_fixedMetric hc horient hcover hbd g hg hp.ne' α₁ α₂ σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos
    Φ hfix hα h

omit [Fintype ι] in
/-- **Theorem 11.5, fixed metric (intrinsic form).** For an intrinsic metric `g` with smooth
chart readings, `p ≠ 2`, and an orientation-preserving smooth boundary-fixing `Φ` with
`α₂ ∘ Φ = α₁` and `Φ^* (σ₂^{2/(2-p)} g) = σ₁^{2/(2-p)} g`, one has `Φ = id`, `α₁ = α₂`,
`σ₁ = σ₂`. -/
theorem mixedGauge_fixedMetric_intrinsic [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : IntrinsicMetric M) (hg : (SurfaceMetricInCharts.ofIntrinsic c hc g).IsSmooth)
    {p : ℝ} (hp : p ≠ 2)
    (α₁ α₂ σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hor : SurfaceOrientationPreserving c Φ)
    (hα : ∀ x, α₂ (Φ x) = α₁ x)
    (hiso : PreservesIntrinsicMetric Φ.toHomeomorph (g.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    (Φ : M → M) = id ∧ α₁ = α₂ ∧ σ₁ = σ₂ := by
  obtain ⟨hid, hσ⟩ := eq_id_and_weight_eq_of_preserves_effectiveMetric hc horient hcover hbd g hg
    hp σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos Φ hfix hor hiso
  refine ⟨hid, funext fun x => ?_, hσ⟩
  have hx : Φ x = x := congrFun hid x
  rw [← hα x, hx]

end PLaplaceGenus

#print axioms PLaplaceGenus.mixedGauge_fixedMetric
#print axioms PLaplaceGenus.mixedGauge_fixedMetric_of_lt_two
#print axioms PLaplaceGenus.mixedGauge_fixedMetric_of_two_lt
#print axioms PLaplaceGenus.mixedGauge_fixedMetric_intrinsic
