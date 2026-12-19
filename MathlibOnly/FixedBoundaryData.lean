module

public import MathlibOnly.LinearRecovery
public import MathlibOnly.SecondResponse
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public noncomputable section

open Bundle ENNReal Function Matrix Metric MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- The coordinate Gram matrix of a continuous metric, using the inverse chart derivative. -/
def continuousChartMetric
    (g : ContinuousRiemannianMetric SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (a : RelativelyCompactSurfaceChart M) (z : SurfacePlane) : CoordinateMatrix :=
  let y := (𝓡∂ 2).symm z
  let A := mfderiv (𝓡∂ 2) (𝓡∂ 2) a.chart.symm y
  Matrix.of fun i j ↦ g.inner (a.chart.symm y)
    (A (EuclideanSpace.basisFun (Fin 2) ℝ i)) (A (EuclideanSpace.basisFun (Fin 2) ℝ j))

/-- The variational energy on the given low-regularity metric. -/
def continuousMetricEnergy (c : ι → RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : ContinuousRiemannianMetric SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (J : LocalJets c p) : ℝ :=
  ∑ i, ∫ z in (c i).domain,
    let x := ((c i).chart.extend (𝓡∂ 2)).symm z
    let G := continuousChartMetric g (c i) z
    let v := WithLp.ofLp (jetGradient (J i) z)
    ρ i x * (Real.sqrt G.det * (v ⬝ᵥ G⁻¹ *ᵥ v) ^ (p.toReal / 2) / p.toReal)

/-- The `C^{k,α}` norm of a scalar function `f` on a set `S` of the coordinate plane, with
derivatives taken within `S`: the sum of the suprema over `S` of the derivatives of order
`0, …, k` and the `α`-Hölder seminorm of the derivative of order `k`. -/
def holderNormWithin (k : ℕ) (α : ℝ) (S : Set SurfacePlane) (f : SurfacePlane → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (k + 1), ⨆ x ∈ S, ‖iteratedFDerivWithin ℝ j f S x‖ₑ) +
    ⨆ x ∈ S, ⨆ y ∈ S,
      ‖iteratedFDerivWithin ℝ k f S x - iteratedFDerivWithin ℝ k f S y‖ₑ / edist x y ^ α

/-- The `C^{k,α}` norm of a function on `M` in the fixed finite atlas `c`: the maximum over the
charts of the `C^{k,α}` norm of its coordinate reading on the closed chart core. -/
def atlasHolderNorm {M ι : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    (c : ι → RelativelyCompactSurfaceChart M) (k : ℕ) (α : ℝ) (f : M → ℝ) : ℝ≥0∞ :=
  ⨆ i, holderNormWithin k α (c i).coordinateCore (f ∘ ((c i).chart.extend (𝓡∂ 2)).symm)

/-- The `C^{k,α}` distance in the fixed finite atlas `c` of two metrics given by their chart
coefficient matrices: the maximum over the charts of the sum over the four entries. -/
def atlasMetricHolderDist {M ι : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M) (k : ℕ) (α : ℝ)
    (G₁ G₂ : ι → SurfacePlane → Matrix (Fin 2) (Fin 2) ℝ) : ℝ≥0∞ :=
  ⨆ i, ∑ a : Fin 2, ∑ b : Fin 2,
    holderNormWithin k α (c i).coordinateCore (fun q => G₁ i q a b - G₂ i q a b)

/-- The single affine boundary datum yields uniformly noncritical solutions near
the flat immersion metric over the full interval of exponents. -/
def Theorem14
    (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (_hroot : (c root).center.val 0 = 0)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (κ : M → SurfacePlane) (_hκ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ κ)
    (_hκimm : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) κ x))
    (G₀ : Matrix (Fin 2) (Fin 2) ℝ) (_hG₀ : G₀.PosDef) (a : Fin 2 → ℝ) (_ha : a ≠ 0)
    (g₀ : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (_hg₀ : ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x), g₀.inner x v w =
      WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x v) ⬝ᵥ
        G₀ *ᵥ WithLp.ofLp (mfderiv (𝓡∂ 2) (𝓡 2) κ x w))
    {α : ℝ} (_hα : 0 < α) (_hα₁ : α < 1) {p₀ p₁ : ℝ} (hp₀ : 1 < p₀) (_hp₀₁ : p₀ ≤ p₁) : Prop :=
    let ℓ : M → ℝ := fun x => a ⬝ᵥ WithLp.ofLp (κ x)
    let s₀ : ℝ := Real.sqrt (a ⬝ᵥ G₀⁻¹ *ᵥ a)
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (p : ℝ) (hpI : p ∈ Icc p₀ p₁)
        (g : ContMDiffRiemannianMetric (𝓡∂ 2) 1 SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type)),
        let δ := atlasMetricHolderDist c 1 α
          (fun i ↦ continuousChartMetric g.toContinuousRiemannianMetric (c i))
          (fun i ↦ continuousChartMetric g₀.toContinuousRiemannianMetric (c i))
        δ < ENNReal.ofReal ε →
        ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
          (_hρ : ρ.IsSubordinate (fun i ↦ (c i).source)),
          haveI : Fact (1 ≤ ENNReal.ofReal p) :=
            ⟨(ENNReal.one_lt_ofReal.mpr (lt_of_lt_of_le hp₀ hpI.1)).le⟩
          let E := continuousMetricEnergy (p := ENNReal.ofReal p) c g.toContinuousRiemannianMetric ρ
          ∃ (z u : LocalJets c (ENNReal.ofReal p)) (U : M → ℝ),
            CompatibleJets c z ∧ CompatibleJets c u ∧ Represents c z ℓ ∧
            SameTrace c u z ∧ (∀ w, CompatibleJets c w → SameTrace c w z → E u ≤ E w) ∧
            ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 2 U ∧ Represents c u U ∧
            atlasHolderNorm c 2 α (fun x ↦ U x - ℓ x) ≤ ENNReal.ofReal C * δ ∧
            ∀ x : M, ∃ v : TangentSpace (𝓡∂ 2) x,
              g₀.inner x v v ≤ 1 ∧ s₀ / 2 ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x v

end PLaplaceGenus.MathlibOnly
