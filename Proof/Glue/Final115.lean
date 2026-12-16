import Proof.Glue.Immersion115W
import Proof.Glue.WitnessGlue

/-! Unconditional `theorem_11_5`, statement copied from Reference.lean. -/

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- **Theorem 11.5.**  Let `p < q` be the exponents `2` and `r ≠ 2` in increasing order, so the
common trace space is that of `r* = max(2, r) = q`.  For smooth data `(gⱼ, αⱼ, σⱼ)` the mixed
energy is `½ ∫ αⱼ |du|²_{gⱼ} dV_{gⱼ} + r⁻¹ ∫ σⱼ |du|^r_{gⱼ} dV_{gⱼ}` (weight `α` on the exponent
`2`, weight `σ` on the exponent `r`).  Equality of the full mixed boundary maps holds if and only
if a single smooth diffeomorphism fixing `∂M` pointwise satisfies `α₂ ∘ Φ = α₁` and
`Φ^*(σ₂^{2/(2-r)} g₂) = σ₁^{2/(2-r)} g₁`.  For a known metric both coefficients are
determined. -/
theorem Glue.theorem_11_5
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hq : 1 < q) (hqTop : q ≠ ⊤) (hlt : p < q) {r : ℝ} (hr : r ≠ 2)
    (hexp : (p.toReal = 2 ∧ q.toReal = r) ∨ (p.toReal = r ∧ q.toReal = 2))
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hα₁pos : ∀ x, 0 < α₁ x) (hα₂pos : ∀ x, 0 < α₂ x)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) :
    let sameMixedDN : Prop :=
      ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
        (hρ : ρ.IsSubordinate (fun i => (c i).source)),
        fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₁.toContinuousRiemannianMetric)
            (mixedWeight α₁ σ₁ p.toReal) (mixedWeight α₁ σ₁ q.toReal) ρ hρ) =
          fderiv ℝ (surfaceMixedReducedEnergy hpTop hq hqTop hlt.le c hc horient
            (SurfaceMetricInCharts.ofIntrinsic c hc g₂.toContinuousRiemannianMetric)
            (mixedWeight α₂ σ₂ p.toReal) (mixedWeight α₂ σ₂ q.toReal) ρ hρ)
    (sameMixedDN ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        (∀ x, α₂ (Φ x) = α₁ x) ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          σ₂ (Φ x) ^ (2 / (2 - r)) *
              g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            σ₁ x ^ (2 / (2 - r)) * g₁.inner x v w) ∧
    (g₁ = g₂ → sameMixedDN → α₁ = α₂ ∧ σ₁ = σ₂) := by
  exact theorem_11_5_of_witness c hc horient hcover root hroot hbd hp hpTop hq hqTop hlt hr hexp
    (witnessPremise_of_orientedAtlas hc horient hcover hbd hp hpTop)
    (witnessPremise_of_orientedAtlas hc horient hcover hbd hq hqTop) g₁ g₂ α₁ α₂ σ₁ σ₂ hα₁ hα₂
    hσ₁ hσ₂ hα₁pos hα₂pos hσ₁pos hσ₂pos

end PLaplaceGenus

#print axioms PLaplaceGenus.Glue.theorem_11_5
