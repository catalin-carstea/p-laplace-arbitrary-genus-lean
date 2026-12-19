module

public import MathlibOnly.SurfaceEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public noncomputable section

open Bundle Filter Function Matrix MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A function represents the scalar component of every local jet. -/
def Represents (J : LocalJets c p) (u : M → ℝ) : Prop :=
  ∀ i, (jetValue (J i) : SurfacePlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set SurfacePlane)]
    u ∘ ((c i).chart.extend (𝓡∂ 2)).symm

/-- The trace is represented by a smooth real function on the surface. -/
def IsSmoothTrace (J : LocalJets c p) : Prop :=
  ∃ K : LocalJets c p, CompatibleJets c K ∧ SameTrace c K J ∧
    ∃ u : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ∧ Represents c K u

/-- The weak current evaluated on any lift of a test trace. -/
def weakCurrent (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (J K : LocalJets c p) : ℝ :=
  ∑ i, ∫ z in (c i).domain,
    let x := ((c i).chart.extend (𝓡∂ 2)).symm z
    let G := chartMetric g (c i) z
    let v := WithLp.ofLp (jetGradient (J i) z)
    let w := WithLp.ofLp (jetGradient (K i) z)
    (ρ i x * σ x) * (w ⬝ᵥ fluxVector p.toReal G v)

/-- The weak equation against every compatible test jet with zero trace. -/
def IsWeakSolution (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (J : LocalJets c p) : Prop :=
  ∀ K : LocalJets c p, CompatibleJets c K → SameTrace c K 0 → weakCurrent c g σ ρ J K = 0

/-- The symmetric second difference of the reduced energy along the two trace lifts. -/
def secondQuotient (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (J K : LocalJets c p) (t : ℝ) : ℝ :=
  (reducedEnergy c g σ ρ (J + t • K) + reducedEnergy c g σ ρ (J - t • K) -
    2 * reducedEnergy c g σ ρ J) / t ^ 2

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Metric recovery from all smooth symmetric second responses at one noncritical trace. -/
def Theorem16
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (_hroot : (c root).center.val 0 = 0)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty) (_hp : 1 < p) (_hpTop : p ≠ ⊤) (_hp₂ : p ≠ 2)
    (g₁ g₂ : SurfaceMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (_hρ : ρ.IsSubordinate (fun i ↦ (c i).source))
    (f : LocalJets c p) (_hf : CompatibleJets c f ∧ IsSmoothTrace c f)
    (_hnoncritical : ∃ (u : LocalJets c p) (F : M → ℝ),
      CompatibleJets c u ∧ SameTrace c u f ∧ IsWeakSolution c g₁ (fun _ ↦ 1) ρ u ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F x ≠ 0) ∧
      Represents c u F)
    (_hresponse : ∀ k : LocalJets c p, CompatibleJets c k → IsSmoothTrace c k → ∃ r : ℝ,
      Tendsto (secondQuotient c g₁ (fun _ ↦ 1) ρ f k) (𝓝[≠] 0) (𝓝 r) ∧
      Tendsto (secondQuotient c g₂ (fun _ ↦ 1) ρ f k) (𝓝[≠] 0) (𝓝 r)) : Prop :=
  ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
    ∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
      g₂.inner (Φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x v) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x w) =
        g₁.inner x v w

end PLaplaceGenus.MathlibOnly
