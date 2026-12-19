module

public import MathlibOnly.SurfaceEnergy

@[expose] public noncomputable section

open Bundle Function Matrix MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace PLaplaceGenus.MathlibOnly

variable {M ι : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

abbrev CoordinateMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- Read an ordinary Euclidean derivative in the standard orthonormal basis. -/
def coordinateJacobian (D : SurfacePlane →L[ℝ] SurfacePlane) : CoordinateMatrix :=
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  LinearMap.toMatrix basis basis D.toLinearMap

/-- The closed core of a trimmed chart, written in its coordinates. -/
def RelativelyCompactSurfaceChart.coordinateCore (a : RelativelyCompactSurfaceChart M) :
    Set SurfacePlane :=
  a.chart.extend (𝓡∂ 2) '' closure a.source

/-- A positive contravariant tensor density on the surface. The matrix transforms by the
two contravariant Jacobian factors and the reciprocal determinant. -/
structure ConductivityDensity (c : ι → RelativelyCompactSurfaceChart M) where
  coeff : ι → SurfacePlane → CoordinateMatrix
  continuousOn : ∀ i, ContinuousOn (coeff i) (c i).coordinateCore
  posDef : ∀ i z, z ∈ (c i).coordinateCore → (coeff i z).PosDef
  covariant : ∀ i j z, z ∈ (c i).interiorOverlap (c j) →
    let J := coordinateJacobian (fderiv ℝ ((c i).coordinateChange (c j)) z)
    coeff j ((c i).coordinateChange (c j) z) = J.det⁻¹ • (J * coeff i z * Jᵀ)

variable {c : ι → RelativelyCompactSurfaceChart M}

def ConductivityDensity.IsSmooth (C : ConductivityDensity c) : Prop :=
  ∀ i k l, ContDiffOn ℝ ∞ (fun z ↦ C.coeff i z k l) (c i).coordinateCore

/-- A boundary-fixing isomorphism of the two positive densities also preserves orientation. -/
def ConductivityDensity.PullbackEq (Φ : M → M) (C₁ C₂ : ConductivityDensity c) : Prop :=
  ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
    let ei := (c i).chart.extend (𝓡∂ 2)
    let ej := (c j).chart.extend (𝓡∂ 2)
    let J := coordinateJacobian (fderiv ℝ (ej ∘ Φ ∘ ei.symm) (ei x))
    0 < J.det ∧ C₂.coeff j (ej (Φ x)) = J.det⁻¹ • (J * C₁.coeff i (ei x) * Jᵀ)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The bilinear pairing with a gradient in the test slot. -/
def linearFlux (C : ConductivityDensity c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (u w : LocalJets c 2) : ℝ :=
  ∑ i, ∫ z in (c i).domain,
    ρ i (((c i).chart.extend (𝓡∂ 2)).symm z) *
      (WithLp.ofLp (jetGradient (w i) z) ⬝ᵥ C.coeff i z *ᵥ WithLp.ofLp (jetGradient (u i) z))

/-- The weak DN pairings of the two harmonic lifts agree on every test lift. -/
def SameLinearBoundaryPairings (C₁ C₂ : ConductivityDensity c) : Prop :=
  ∃ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (_ : ρ.IsSubordinate (fun i ↦ (c i).source)),
    ∀ f : LocalJets c 2, CompatibleJets c f →
      ∃ u₁ u₂ : LocalJets c 2,
        CompatibleJets c u₁ ∧ CompatibleJets c u₂ ∧ SameTrace c u₁ f ∧ SameTrace c u₂ f ∧
        (∀ w : LocalJets c 2, CompatibleJets c w → SameTrace c w 0 → linearFlux C₁ ρ u₁ w = 0) ∧
        (∀ w : LocalJets c 2, CompatibleJets c w → SameTrace c w 0 → linearFlux C₂ ρ u₂ w = 0) ∧
        ∀ w : LocalJets c 2, CompatibleJets c w → linearFlux C₁ ρ u₁ w = linearFlux C₂ ρ u₂ w

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The anisotropic linear inverse theorem for smooth conductivity densities. -/
def TheoremA1 (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ z ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source z).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (_hroot : (c root).center.val 0 = 0)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : ConductivityDensity c) (_h₁ : C₁.IsSmooth) (_h₂ : C₂.IsSmooth) : Prop :=
  SameLinearBoundaryPairings C₁ C₂ ↔
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      C₁.PullbackEq Φ C₂

end PLaplaceGenus.MathlibOnly
