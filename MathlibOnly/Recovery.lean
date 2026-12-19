module

public import MathlibOnly.SurfaceEnergy

@[expose] public noncomputable section

open Bundle Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- The transition expression of the self-map in each pair of oriented surface charts has
a positive Jacobian wherever the pair covers an interior point and its image. -/
def PreservesOrientation (c : ι → RelativelyCompactSurfaceChart M) (Φ : M → M) : Prop :=
  ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
    let ei := (c i).chart.extend (𝓡∂ 2)
    let ej := (c j).chart.extend (𝓡∂ 2)
    0 < (fderiv ℝ (ej ∘ Φ ∘ ei.symm) (ei x)).det

/-- The intrinsic statement of Theorem 1.1 using reduced energies. -/
def Theorem11
    (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (_hroot : (c root).center.val 0 = 0)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : 1 < p) (_hpTop : p ≠ ⊤) (_hp₂ : p ≠ 2)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)) : Prop :=
    SameReducedEnergy (p := p) c g₁ g₂ (fun _ => 1) (fun _ => 1) ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        PreservesOrientation c Φ ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            g₁.inner x v w

/-- The intrinsic statement of Theorem 1.3 using reduced energies. -/
def Theorem13
    (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (_hroot : (c root).center.val 0 = 0)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : 1 < p) (_hpTop : p ≠ ⊤)
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ₁ σ₂ : M → ℝ) (_hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (_hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (_hσ₁pos : ∀ x, 0 < σ₁ x) (_hσ₂pos : ∀ x, 0 < σ₂ x) : Prop :=
    (p ≠ 2 →
      (SameReducedEnergy (p := p) c g₁ g₂ σ₁ σ₂ ↔
        ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
          ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
            σ₂ (Φ x) ^ (2 / (2 - p.toReal)) *
                g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
              σ₁ x ^ (2 / (2 - p.toReal)) * g₁.inner x v w)) ∧
    (g₁ = g₂ →
      SameReducedEnergy (p := p) c g₁ g₂ σ₁ σ₂ →
        σ₁ = σ₂)

end PLaplaceGenus.MathlibOnly
