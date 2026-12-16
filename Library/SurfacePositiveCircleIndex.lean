import SurfaceCircleComponentIndex
import BoundaryPositiveFrames
noncomputable section
set_option maxHeartbeats 8000000
open Bundle Set Filter TauCeti MeasureTheory Complex
open scoped Manifold ContDiff BigOperators Real Topology
namespace PLaplaceGenus
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
local instance : IsManifold 𝓘(ℝ, E₁) ∞ ((𝓡∂ 2).boundary M) := isManifold_boundary M
local instance : CompactSpace ((𝓡∂ 2).boundary M) := (isCompact_iff_compactSpace.mp ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact)

theorem surfaceAngular_positive_circle_components_index_offZero
    {κ : Type*} [Fintype κ]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (f : M → ℂ) (hfcont : Continuous f)
    (hf : ∀ x, f x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x)
    (hfin : {x | f x = 0}.Finite) (hint : {x | f x = 0} ⊆ (𝓡∂ 2).interior M)
    (e : κ → Circle → ((𝓡∂ 2).boundary M))
    (heinj : ∀ i, Function.Injective (e i))
    (hedisj : Pairwise (fun i j => Disjoint (Set.range (e i)) (Set.range (e j))))
    (hecover : (⋃ i, Set.range (e i)) = Set.univ)
    (hesmooth : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (e i))
    (hpos : ∀ i y, Manifold.Orientation.IsOrientationPreservingAt standardBoundaryModelOrientation
      (Manifold.Orientation.mk lb)
      (fun y : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))) y) :
    letI := hfin.fintype
    ∃ (F : κ → ℝ → Circle) (z : κ → Circle) (γ : ∀ i, Path (z i) (z i)),
      (∀ i, ContDiff ℝ 1 (fun t => (F i t : ℂ))) ∧
      (∀ i t, (F i t : ℂ) = f (e i (standardBoundaryCircle t)) /
        ‖f (e i (standardBoundaryCircle t))‖) ∧
      (∀ i (t : ↥unitInterval), γ i t = F i t) ∧
    ∃ (d : (x : {x | f x = 0}) → InteriorCoordinateDisk (x : M))
      (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
      (b : {x | f x = 0} → ℝ) (F' : {x | f x = 0} → ℝ → Circle)
      (z' : {x | f x = 0} → Circle) (γ' : ∀ i, Path (z' i) (z' i)),
      o = Manifold.Orientation.mk l ∧
      (∀ i, (d i).chart = chartAt (EuclideanHalfSpace 2) (i : M)) ∧
      (∀ i, 0 < b i ∧ b i < (d i).radius) ∧
      (∀ i, (d i).closedDisk ∩ {x | f x = 0} = {(i : M)}) ∧
      (∀ i t, (F' i t : ℂ) =
        (let J := extChartAt (𝓡∂ 2) (i : M)
         let G := fun w : ℂ => f (J.symm (euclideanTwoToComplex.symm w))
         let z₀ := euclideanTwoToComplex (J (i : M))
         G (circleMap z₀ (b i) ((2 * Real.pi) * t - Real.pi)) /
          ‖G (circleMap z₀ (b i) ((2 * Real.pi) * t - Real.pi))‖)) ∧
      (∀ i (t : ↥unitInterval), γ' i t = F' i t) ∧
      ∑ i, circleWinding (γ i) =
        ∑ i : {x | f x = 0},
          ((l.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
            (l.signAt (i : M) (i : M) : ℤ)) * circleWinding (γ' i) := by
  let Q : κ → E₁ → ((𝓡∂ 2).boundary M) := fun i y => e i (standardBoundaryCircle (surfaceBoundaryCoordinate y))
  have hQ : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (Q i) :=
    fun i => euclideanBoundaryCircleParam_contMDiff (e i) (hesmooth i)
  obtain ⟨frame, hd, ho⟩ := positiveBoundaryParametrization_exists_frames lb Q hQ hpos
  exact surfaceAngular_circle_components_winding_eq_integer_index_offZero o lb hlb f hfcont hf hfin hint
    e heinj hedisj hecover hesmooth frame (fun i t _ => hd i t) (fun i t _ => ho i t)

#print axioms surfaceAngular_positive_circle_components_index_offZero
end PLaplaceGenus
