module

public import MathlibOnly.SmoothBoundary
public import MathlibOnly.SurfaceTopology
public import MathlibOnly.SecondResponse
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology PLaplaceGenus.MathlibOnly

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- The winding of the measured boundary current and the tangential derivative recovers the
surface genus. -/
def Theorem17
    (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (_hroot : (c root).center.val 0 = 0)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (_hp : 1 < p) (_hpTop : p ≠ ⊤)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (_hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (_hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (_hρ : ρ.IsSubordinate (fun i => (c i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (_hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k))
    (_hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (_hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (_hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (_hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y)
    (_hγpositive : ∀ k t i, γ k t ∈ (c i).source →
      deriv (fun s => ((c i).chart.extend (𝓡∂ 2)) (γ k s) 1) t < 0)
    (dens : κ → ℝ → ℝ) (_hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (_hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (_hdenspos : ∀ k t, 0 < dens k t) : Prop :=
    let Smooth : (M → ℝ) → Prop := fun F ↦ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F
    let E := reducedEnergy (p := p) c g σ ρ
    let CurrentDensity : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J ↦
      (∀ k, Continuous (J k)) ∧ (∀ k t, J k (t + 1) = J k t) ∧
      ∃ zF : LocalJets c p, CompatibleJets c zF ∧ Represents c zF F ∧
        ∀ (K : M → ℝ) (zK : LocalJets c p), Smooth K → CompatibleJets c zK → Represents c zK K →
        deriv (fun s : ℝ ↦ E (zF + s • zK)) 0 = ∑ k, ∫ t in (0 : ℝ)..1, K (γ k t) * J k t * dens k t
    let tangential : (M → ℝ) → κ → ℝ → ℝ := fun F k t => deriv (fun s => F (γ k s)) t / dens k t
    let Defined : (M → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J =>
      ∀ k t, (J k t, tangential F k t) ≠ (0, 0)
    let ArgumentLift : (M → ℝ) → (κ → ℝ → ℝ) → (κ → ℝ → ℝ) → Prop := fun F J θ =>
      ∀ k, Continuous (θ k) ∧ ∀ t,
        (⟨J k t, tangential F k t⟩ : ℂ) =
          (‖(⟨J k t, tangential F k t⟩ : ℂ)‖ : ℂ) * Complex.exp ((θ k t : ℂ) * Complex.I)
    let wind : (κ → ℝ → ℝ) → ℝ := fun θ => ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi)
    let Noncritical : (M → ℝ) → Prop := fun F ↦
      ∃ (zF u : LocalJets c p) (U : M → ℝ),
        CompatibleJets c zF ∧ CompatibleJets c u ∧ Represents c zF F ∧ SameTrace c u zF ∧
        (∀ w : LocalJets c p, CompatibleJets c w → SameTrace c w zF →
          bulkEnergy c g σ ρ u ≤ bulkEnergy c g σ ρ w) ∧
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 U ∧ (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) U x ≠ 0) ∧
        Represents c u U
    ∃ hCW : FiniteCWType M,
    let χ : ℤ := @eulerCharacteristic M _ hCW
    (∀ F, Smooth F → ∃! J, CurrentDensity F J) ∧
    (∃ F J θ, Smooth F ∧ CurrentDensity F J ∧ Defined F J ∧ ArgumentLift F J θ ∧
      wind θ = -χ) ∧
    (∀ F J θ, Smooth F → CurrentDensity F J → Defined F J → ArgumentLift F J θ →
      wind θ ≤ -χ ∧ (wind θ = -χ ↔ Noncritical F)) ∧
    (∀ F J, Smooth F → CurrentDensity F J → Noncritical F → Defined F J) ∧
    (∃ e : ConnectedComponents ((𝓡∂ 2).boundary M) → C(Circle, (𝓡∂ 2).boundary M),
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) ∧ (∀ i, Injective (e i)) ∧
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧ (⋃ i, range (e i)) = univ) ∧
    ∀ e : ConnectedComponents ((𝓡∂ 2).boundary M) → C(Circle, (𝓡∂ 2).boundary M),
      (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) → (∀ i, Injective (e i)) →
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) → (⋃ i, range (e i)) = univ →
      -χ = 2 * (cappedGenus (CappedSurface (⟨Subtype.val, continuous_subtype_val⟩ :
        C((𝓡∂ 2).boundary M, M)) e) : ℤ) +
        Fintype.card κ - 2

end PLaplaceGenus.MathlibOnly
