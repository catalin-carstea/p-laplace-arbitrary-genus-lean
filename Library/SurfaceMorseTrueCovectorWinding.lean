import SurfaceMorseBoundaryReadout
import SurfaceMorseOrientedLocalWinding

noncomputable section

set_option maxHeartbeats 4500000

open Bundle Set Filter Function TauCeti MeasureTheory
open scoped Manifold ContDiff BigOperators Real Topology InnerProduct InnerProductSpace

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]
local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) := isManifold_boundary M


/-- The true signed defining covector, expressed in the common
orientation-preserving developing frame, has winding equal to the
homotopy-invariant Euler characteristic of the original surface. -/
theorem Data.exists_boundary_definingCovector_winding_eq_euler
    {κ : Type*} [Fintype κ]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (d : Data M) (k : M → E) (hk : ContMDiff HS (𝓡 2) ∞ k)
    (hko : ∀ x, Manifold.Orientation.IsOrientationPreservingAt o standardDevelopingOrientation k x)
    (e : κ → Circle → ((𝓡∂ 2).boundary M))
    (heinj : ∀ i, Function.Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (Set.range (e i)) (Set.range (e j))))
    (hecover : (⋃ i, Set.range (e i)) = Set.univ)
    (hesmooth : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (e i))
    (hpos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y) :
    ∃ (hCW : FiniteCWType M) (z : κ → Circle) (η : ∀ i, Path (z i) (z i)),
      (∀ i t, (η i t : ℂ) =
        (let X := surfaceDevelopingCovector k (fun y => -d.f y) (e i (standardBoundaryCircle t))
         X / ‖X‖)) ∧
      (∑ i, circleWinding (η i)) = @eulerChar M _ hCW := by
  apply d.exists_boundary_definingCovector_winding_eq_euler_of_local o lb hlb k hk
    (fun x => (hko x).isInvertible_mfderiv.injective) e heinj hedisj hecover hesmooth hpos
  intro g hg f x hx D hD hiso l hl r hr hrD z γ hγ
  exact d.oriented_local_winding_eq_morseSign g hg k hk l (hl ▸ hko) D hD hx hiso hr hrD γ hγ

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_boundary_definingCovector_winding_eq_euler
