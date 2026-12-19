module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section
noncomputable section

open Set Function TopologicalSpace Matrix Metric Topology Bundle
open scoped Manifold ContDiff

namespace PLaplaceGenus.MathlibOnly

abbrev SurfacePlane := EuclideanSpace ℝ (Fin 2)

/-- An ambient chart trimmed to a relative ball with its closure inside the chart target. -/
structure RelativelyCompactSurfaceChart (M : Type*) [TopologicalSpace M] where
  chart : OpenPartialHomeomorph M (EuclideanHalfSpace 2)
  center : EuclideanHalfSpace 2
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset_target :
    (Subtype.val : EuclideanHalfSpace 2 → SurfacePlane) ⁻¹'
      closedBall center.val radius ⊆ chart.target

namespace RelativelyCompactSurfaceChart
variable {M : Type*} [TopologicalSpace M] (c d : RelativelyCompactSurfaceChart M)

/-- The half-radius chart domains cover the model surface. -/
def innerSource : Set M :=
  c.chart.symm '' ((Subtype.val : EuclideanHalfSpace 2 → SurfacePlane) ⁻¹'
    ball c.center.val (c.radius / 2))

/-- The ambient Euclidean expression for the transition between two charts. -/
abbrev coordinateChange : PartialEquiv SurfacePlane SurfacePlane :=
  (𝓡∂ 2).extendCoordChange c.chart d.chart
end RelativelyCompactSurfaceChart

/-- The coordinate vector density for the weighted (p)-Laplacian, before multiplying by the
weight: `√det(G) (vᵀG⁻¹v)^((p-2)/2) G⁻¹v`. -/
def fluxVector (p : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (Real.sqrt G.det * (v ⬝ᵥ G⁻¹ *ᵥ v) ^ ((p - 2) / 2)) • (G⁻¹ *ᵥ v)

/-- Divergence in the two ordinary Euclidean chart coordinates. -/
def coordinateDivergence (V : SurfacePlane → SurfacePlane) (x : SurfacePlane) : ℝ :=
  ∑ i : Fin 2, fderiv ℝ (fun y => V y i) x (EuclideanSpace.basisFun (Fin 2) ℝ i)

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- The Mathlib statement of Theorem 1.2, with the chart flux written explicitly. -/
def Theorem12
    (c : ι → RelativelyCompactSurfaceChart M)
    (_hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (_horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (_hcover : (⋃ i, (c i).innerSource) = univ)
    (_hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ} (_hp : 1 < p)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (_hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (_hσpos : ∀ x, 0 < σ x) : Prop :=
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : ChartedSpace SurfacePlane N)
      (_ : IsManifold (𝓡 2) ∞ N) (j : M → N),
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ j ∧ Topology.IsEmbedding j ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) j x)) ∧
      ∃ (U : Opens N) (hU : range j ⊆ U)
        (G : ContMDiffRiemannianMetric (𝓡 2) ∞ SurfacePlane (TangentSpace (𝓡 2) : U → Type))
        (S u : U → ℝ),
        let jU : M → U := fun x => ⟨j x, hU (mem_range_self x)⟩
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ S ∧ (∀ y, 0 < S y) ∧ (∀ x, S (jU x) = σ x) ∧
        (∀ (x : M) (v w : TangentSpace (𝓡∂ 2) x),
          G.inner (jU x) (mfderiv (𝓡∂ 2) (𝓡 2) jU x v) (mfderiv (𝓡∂ 2) (𝓡 2) jU x w) =
            g.inner x v w) ∧
        ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ y, mfderiv (𝓡 2) 𝓘(ℝ, ℝ) u y ≠ 0) ∧
        (∀ e ∈ atlas SurfacePlane U, ∀ z ∈ e.target,
          let Gz : SurfacePlane → Matrix (Fin 2) (Fin 2) ℝ := fun w => Matrix.of fun k l =>
            G.inner (e.symm w)
              (mfderiv (𝓡 2) (𝓡 2) e.symm w (EuclideanSpace.single k 1))
              (mfderiv (𝓡 2) (𝓡 2) e.symm w (EuclideanSpace.single l 1))
          coordinateDivergence (fun w => WithLp.toLp 2
            (S (e.symm w) • fluxVector p (Gz w) (WithLp.ofLp (gradient (u ∘ e.symm) w)))) z = 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : M, ∃ v : TangentSpace (𝓡∂ 2) x,
          g.inner x v v ≤ 1 ∧ ε ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (u ∘ jU) x v

end PLaplaceGenus.MathlibOnly
