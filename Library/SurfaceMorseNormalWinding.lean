import SurfaceMorseTrueCovectorWinding
import SurfaceDefiningCovectorNormalLine
import SurfaceMeasuredWindingComparison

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


/-- A unit normal to the boundary in the flat developing frame has
the total winding of the defining covector on the same circles. -/
theorem Data.exists_sum_normalWinding_eq_euler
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
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y)
    {n₀ : κ → Circle} (n : ∀ i, Path (n₀ i) (n₀ i))
    (hn : ∀ i (t : ↥unitInterval),
      let x := e i (standardBoundaryCircle t)
      ∀ v : TangentSpace (𝓡 1) x,
        ⟪(n i t : ℂ),euclideanTwoToComplex (mfderiv HS (𝓡 2) k x
          (mfderiv (𝓡 1) HS (Subtype.val : (𝓡∂ 2).boundary M → M) x v))⟫_ℝ = 0)
    : ∃ hCW : FiniteCWType M, (∑ i, circleWinding (n i)) = @eulerChar M _ hCW := by
  obtain ⟨hCW,z,η,hη,hW⟩ := d.exists_boundary_definingCovector_winding_eq_euler
    o lb hlb k hk hko e heinj hedisj hecover hesmooth hpos
  refine ⟨hCW, (Finset.sum_congr rfl fun i _ => ?_).trans hW⟩
  exact d.circleWinding_normal_eq_definingCovector k (fun x => (hko x).isInvertible_mfderiv)
    (fun t => e i (standardBoundaryCircle t)) (n i) (η i) (hn i) (hη i)

/-- The measured winding subtracts the surface Euler characteristic
from the sum of fixed-frame interior indices. The PDE readings and
index calculation enter through the boundary sign and field index identities. -/
theorem Data.exists_measuredWinding_eq_indexSum_sub_euler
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
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y)
    {n₀ : κ → Circle} (n : ∀ i, Path (n₀ i) (n₀ i))
    (hn : ∀ i (t : ↥unitInterval),
      let x := e i (standardBoundaryCircle t)
      ∀ v : TangentSpace (𝓡 1) x,
        ⟪(n i t : ℂ),euclideanTwoToComplex (mfderiv HS (𝓡 2) k x
          (mfderiv (𝓡 1) HS (Subtype.val : (𝓡∂ 2).boundary M → M) x v))⟫_ℝ = 0)
    {Z : Type*} [Fintype Z]
    (j a b : κ → C(↥unitInterval, ℝ))
    (hj : ∀ i, j i 0 = j i 1) (ha : ∀ i, a i 0 = a i 1) (hb : ∀ i, b i 0 = b i 1)
    (hsgn : ∀ i t, b i t ≠ 0 ∨ 0 < j i t * a i t)
    {x₀ v₀ m₀ : κ → Circle}
    (x : ∀ i, Path (x₀ i) (x₀ i)) (v : ∀ i, Path (v₀ i) (v₀ i))
    (m : ∀ i, Path (m₀ i) (m₀ i))
    (hx : ∀ i t, x i t = n i t * v i t)
    (hv : ∀ i t, (v i t : ℂ) =
      Complex.mk (a i t) (b i t) / ‖Complex.mk (a i t) (b i t)‖)
    (hm : ∀ i t, (m i t : ℂ) =
      Complex.mk (j i t) (b i t) / ‖Complex.mk (j i t) (b i t)‖)
    (index : Z → ℤ)
    (hindex : (∑ i, circleWinding (x i)) = ∑ z, index z) :
    ∃ hCW : FiniteCWType M, (∑ i, circleWinding (m i)) = (∑ z, index z) - @eulerChar M _ hCW := by
  obtain ⟨hCW,hχ⟩ := d.exists_sum_normalWinding_eq_euler
    o lb hlb k hk hko e heinj hedisj hecover hesmooth hpos n hn
  refine ⟨hCW, ?_⟩
  rw [← hχ]
  exact sum_measuredWinding_eq_sum_index_sub_normalWinding j a b hj ha hb hsgn
    n x v m hx hv hm index hindex

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_sum_normalWinding_eq_euler
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_measuredWinding_eq_indexSum_sub_euler
