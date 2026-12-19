module

public import MathlibOnly.SurfaceSobolev
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public noncomputable section

open Bundle Function Matrix MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The chart jets of a smooth function supported in the surface interior. -/
def SmoothInteriorJets (J : LocalJets c p) : Prop :=
  CompatibleJets c J ∧ ∃ u : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ∧ HasCompactSupport u ∧
    tsupport u ⊆ (𝓡∂ 2).interior M ∧
    ∀ i, (jetValue (J i) : SurfacePlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set SurfacePlane)]
      u ∘ ((c i).chart.extend (𝓡∂ 2)).symm

/-- Equality of boundary traces is expressed by a zero-trace difference. The zero-trace space is
the closure of the smooth interior jets in the finite product of chart `L^p` jet norms. -/
def SameTrace (J K : LocalJets c p) : Prop :=
  J - K ∈ closure {v : LocalJets c p | SmoothInteriorJets c v}

abbrev SurfaceMetric (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] :=
  ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type _)

/-- The metric matrix obtained by pulling back along the inverse chart. -/
def chartMetric (g : SurfaceMetric M) (a : RelativelyCompactSurfaceChart M) (z : SurfacePlane) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let y := (𝓡∂ 2).symm z
  let A := mfderiv (𝓡∂ 2) (𝓡∂ 2) a.chart.symm y
  Matrix.of (fun i j ↦ g.inner (a.chart.symm y)
    (A (EuclideanSpace.basisFun (Fin 2) ℝ i)) (A (EuclideanSpace.basisFun (Fin 2) ℝ j)))

/-- The integral of `σ |du|_g^p / p`, using the partition and chart density. -/
def bulkEnergy (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (J : LocalJets c p) : ℝ :=
  ∑ i, ∫ z in (c i).domain,
    let x := ((c i).chart.extend (𝓡∂ 2)).symm z
    let G := chartMetric g (c i) z
    let v := WithLp.ofLp (jetGradient (J i) z)
    (ρ i x * σ x) * (Real.sqrt G.det * (v ⬝ᵥ G⁻¹ *ᵥ v) ^ (p.toReal / 2) / p.toReal)

/-- The infimum over all compatible jets having the prescribed boundary trace. -/
def reducedEnergy (g : SurfaceMetric M) (σ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (K : LocalJets c p) : ℝ :=
  sInf (bulkEnergy c g σ ρ '' {J | CompatibleJets c J ∧ SameTrace c J K})

/-- The two energies give the same value on every trace and for every subordinate partition. -/
def SameReducedEnergy (g₁ g₂ : SurfaceMetric M) (σ₁ σ₂ : M → ℝ) : Prop :=
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (_ : ρ.IsSubordinate (fun i ↦ (c i).source))
    (K : LocalJets c p), CompatibleJets c K →
    reducedEnergy c g₁ σ₁ ρ K = reducedEnergy c g₂ σ₂ ρ K

end PLaplaceGenus.MathlibOnly
