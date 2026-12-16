import BoundaryCapParametrizationDiffeomorph

noncomputable section

open Set Function TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "I₁" => 𝓡 1

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace E₁ N] [IsManifold I₁ ∞ N]

/-- Choose positive smooth circle parameters for the actual boundary
components, with the local inverses required by the measured current. -/
theorem exists_positiveBoundaryCircleFamily
    (o : Manifold.Orientation I₁ N (Fin 1)) :
    ∃ (_ : Fintype (ConnectedComponents N)) (e : ConnectedComponents N → C(Circle,N)),
      (∀ i, IsLocalDiffeomorph I₁ I₁ ∞ (e i)) ∧ (∀ i, Injective (e i)) ∧
      Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (⋃ i, range (e i)) = univ ∧
      ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation o
        (fun z : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate z))) y := by
  obtain ⟨finite,e,hInj,hDisjoint,hCover,hSmooth,hPositive⟩ :=
    exists_smooth_positive_boundaryComponentParametrizations o
  let E (i : ConnectedComponents N) : C(Circle,N) := ⟨e i,(hSmooth i).continuous⟩
  exact ⟨finite,E,fun i => isLocalDiffeomorph_of_positiveBoundaryParametrization o
    (hSmooth i) (hPositive i),hInj,hDisjoint,hCover,hPositive⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_positiveBoundaryCircleFamily
