import SingularRationalCapComparison
import SurfaceCapGenusConditional

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module Set Topology TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus

open RationalCochains

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Compact-support duality over the underlying integral module of the
rationals provides the degree-one rational cap injection on the
manifold with its actual chosen orientation. -/
theorem rationalSurfaceCapInjective_of_compactSupportDuality
    (o : Manifold.Orientation 𝓘(ℝ,E) X (Fin 2)) (hn : finrank ℝ E = 2)
    (hD : IsIso ((o.toHomologicalOrientation (n := 1) hn).dualityMap hn QZ 1 1 rfl)) :
    RationalSurfaceCapInjective o hn :=
  injective_rationalCap_of_compactSupportDuality
    (o.toHomologicalOrientation (n := 1) hn) hn 1 1 rfl hD

end PLaplaceGenus

#print axioms PLaplaceGenus.rationalSurfaceCapInjective_of_compactSupportDuality
