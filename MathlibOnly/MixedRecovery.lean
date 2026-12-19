module

public import MathlibOnly.SurfaceEnergy

@[expose] public noncomputable section

open Bundle Matrix MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- Select the linear weight at exponent two and the nonlinear weight at the other exponent. -/
def mixedWeight (α σ : M → ℝ) (r : ℝ) : M → ℝ := if r = 2 then α else σ

/-- The energy at exponent `r` on the chart jets of the larger Sobolev space. -/
def mixedTerm (c : ι → RelativelyCompactSurfaceChart M) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (g : SurfaceMetric M) (σ : M → ℝ) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (r : ℝ) (J : LocalJets c q) : ℝ :=
  ∑ i, ∫ z in (c i).domain,
    let x := ((c i).chart.extend (𝓡∂ 2)).symm z
    let G := chartMetric g (c i) z
    let v := WithLp.ofLp (jetGradient (J i) z)
    (ρ i x * σ x) * (Real.sqrt G.det * (v ⬝ᵥ G⁻¹ *ᵥ v) ^ (r / 2) / r)

/-- The two energy terms minimize over the same trace fibre of the larger exponent. -/
def mixedReducedEnergy (c : ι → RelativelyCompactSurfaceChart M) (p : ℝ≥0∞)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (g : SurfaceMetric M) (α σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (K : LocalJets c q) : ℝ :=
  sInf ((fun J ↦ bulkEnergy c g (mixedWeight α σ q.toReal) ρ J +
    mixedTerm c g (mixedWeight α σ p.toReal) ρ p.toReal J) ''
    {J | CompatibleJets c J ∧ SameTrace c J K})

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The mixed recovery theorem, with boundary data expressed by the reduced energy. -/
def Theorem115
    (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (_hroot : (c root).center.val 0 = 0)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (_hp : 1 < p) (_hpTop : p ≠ ⊤)
    (_hq : 1 < q) (_hqTop : q ≠ ⊤) (_hlt : p < q) {r : ℝ} (_hr : r ≠ 2)
    (_hexp : (p.toReal = 2 ∧ q.toReal = r) ∨ (p.toReal = r ∧ q.toReal = 2))
    (g₁ g₂ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (α₁ α₂ σ₁ σ₂ : M → ℝ)
    (_hα₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₁) (_hα₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ α₂)
    (_hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (_hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (_hα₁pos : ∀ x, 0 < α₁ x) (_hα₂pos : ∀ x, 0 < α₂ x)
    (_hσ₁pos : ∀ x, 0 < σ₁ x) (_hσ₂pos : ∀ x, 0 < σ₂ x) : Prop :=
    let sameMixedDN : Prop :=
      ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
        (_ : ρ.IsSubordinate (fun i ↦ (c i).source)) (K : LocalJets c q),
        CompatibleJets c K →
        mixedReducedEnergy c p g₁ α₁ σ₁ ρ K = mixedReducedEnergy c p g₂ α₂ σ₂ ρ K
    (sameMixedDN ↔
      ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
        (∀ x, α₂ (Φ x) = α₁ x) ∧
        ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          σ₂ (Φ x) ^ (2 / (2 - r)) *
              g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
            σ₁ x ^ (2 / (2 - r)) * g₁.inner x v w) ∧
    (g₁ = g₂ → sameMixedDN → α₁ = α₂ ∧ σ₁ = σ₂)

end PLaplaceGenus.MathlibOnly
