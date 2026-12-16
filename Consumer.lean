import Solution

/-!
# Frozen caller

Two short applications of the commissioned statements.

* `PLaplaceGenus.Consumer.knownMetric_weight_eq`: on a known smooth metric the weighted boundary
  map determines the weight, at every exponent `1 < p < ∞` including `p = 2` (Theorem 1.3 (ii)).
* `PLaplaceGenus.Consumer.sameDN_of_boundaryFixingIsometry`: the gauge invariance `eq:gauge`,
  `Λ_{p,(Φ⁻¹)^* g} = Λ_{p,g}`, in the form "a boundary-fixing orientation-preserving isometry
  `Φ^* g₂ = g₁` gives equal unweighted maps" (Theorem 1.1, reverse implication), followed by the
  forward implication recovering an isometry from the maps.
-/

noncomputable section

open Set TopologicalSpace TauCeti Bundle
open scoped Manifold ContDiff ENNReal

set_option autoImplicit false

namespace PLaplaceGenus.Consumer

open RelativelyCompactSurfaceChart

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- On a known metric the weighted boundary map determines the weight, for every exponent. -/
theorem knownMetric_weight_eq
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hDN : SameSurfacePDN hc horient hp hpTop
      (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ₁
      (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ₂) :
    σ₁ = σ₂ :=
  (theorem_1_3 c hc horient hcover root hroot hbd hp hpTop g g σ₁ σ₂ hσ₁ hσ₂ hσ₁pos
    hσ₂pos).2 rfl hDN

/-- A boundary-fixing orientation-preserving isometry `Φ^* g₂ = g₁` gives equal unweighted
boundary maps, and conversely the equal maps return a boundary-fixing isometry. -/
theorem sameDN_of_boundaryFixingIsometry
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hor : SurfaceOrientationPreserving c Φ)
    (hiso : ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
      g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
        g₁.inner x v w) :
    SameSurfacePDN hc horient hp hpTop
        (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric) (fun _ => 1)
        (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric) (fun _ => 1) ∧
      ∃ Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Ψ x = x) ∧
        ∀ (x : M) (v : TangentSpace (𝓡∂ 2) x),
          g₂.inner (Ψ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Ψ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Ψ x v) =
            g₁.inner x v v := by
  have h := theorem_1_1 c hc horient hcover root hroot hbd hp hpTop hp₂ g₁ g₂
  have hDN := h.2 ⟨Φ, hfix, hor, hiso⟩
  obtain ⟨Ψ, hΨfix, -, hΨ⟩ := h.1 hDN
  exact ⟨hDN, Ψ, hΨfix, fun x v => hΨ x v v⟩

end PLaplaceGenus.Consumer
