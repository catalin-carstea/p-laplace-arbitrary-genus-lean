import WindingSumCancellation
import SurfaceBoundaryCurveIndexOffZero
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

theorem surfaceAngular_boundary_curve_winding_eq_integer_index_offZero
    {κ : Type*} [Fintype κ]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (lb : Manifold.OrientationLift 𝓘(ℝ, E₁) ((𝓡∂ 2).boundary M) (Fin 1))
    (hlb : boundaryOrientation o = Manifold.Orientation.mk lb)
    (f : M → ℂ) (hfcont : Continuous f)
    (hf : ∀ x, f x ≠ 0 → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f x)
    (hfin : {x | f x = 0}.Finite) (hint : {x | f x = 0} ⊆ (𝓡∂ 2).interior M)
    (Q : κ → E₁ → ((𝓡∂ 2).boundary M)) {Z : Set ((𝓡∂ 2).boundary M)} (hZ : Z.Finite)
    (himage : (⋃ i, Q i '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1)) = Zᶜ)
    (hQdisj : Pairwise (fun i j => Disjoint (Q i '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))
      (Q j '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))))
    (hinj : ∀ i, InjOn (Q i) (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))
    (e : ∀ i t, E₁ ≃L[ℝ] TangentSpace 𝓘(ℝ, E₁) (Q i t))
    (hd : ∀ i, ∀ t ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Q i) t
      ((e i t).toContinuousLinearMap.comp (NormedSpace.fromTangentSpace t).toContinuousLinearMap))
    (ho : ∀ i, ∀ t ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1,
      Orientation.map (Fin 1) (e i t).toLinearEquiv surfaceBoundaryBasis.orientation = lb.orientationAt (Q i t))
    (hQsmooth : ∀ i, ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) 2 (Q i))
    (hclosed : ∀ i, Q i (surfaceBoundaryCoordinate.symm 1) = Q i (surfaceBoundaryCoordinate.symm 0)) :
    letI := hfin.fintype
    ∃ (F : κ → ℝ → Circle) (z : κ → Circle) (γ : ∀ i, Path (z i) (z i)),
      (∀ i, ContDiff ℝ 1 (fun t => (F i t : ℂ))) ∧
      (∀ i t, (F i t : ℂ) = f (Q i (surfaceBoundaryCoordinate.symm t)) /
        ‖f (Q i (surfaceBoundaryCoordinate.symm t))‖) ∧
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
  classical
  let : Fintype {x | f x = 0} := hfin.fintype
  obtain ⟨F, z, γ, hF, hFnorm, hγ, d, l, b, F', z', γ', hl, hd', hb, hisol, hF', hγ', hsum⟩ :=
    surfaceAngular_boundary_curve_winding_eq_local_windings_offZero o lb hlb f hfcont hf hfin hint
      Q hZ himage hQdisj hinj e hd ho hQsmooth hclosed
  refine ⟨F, z, γ, hF, hFnorm, hγ, d, l, b, F', z', γ', hl, hd', hb, hisol, hF', hγ', ?_⟩
  apply winding_sum_cancel_two_pi (fun i => circleWinding (γ i))
    (fun (i : {x | f x = 0}) => (l.modelOrientation.signBasis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℤ) *
      (l.signAt (i : M) (i : M) : ℤ)) (fun (i : {x | f x = 0}) => circleWinding (γ' i))
  simpa only [Int.cast_mul] using hsum

#print axioms surfaceAngular_boundary_curve_winding_eq_integer_index_offZero
end PLaplaceGenus
