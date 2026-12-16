import BoundaryAngularOffZero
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

theorem surfaceAngular_boundary_normalized_winding_eq_local_windings_offZero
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
    (F : κ → ℝ → Circle) (hF : ∀ i, ContDiff ℝ 1 (fun t => (F i t : ℂ)))
    (z : κ → Circle) (γ : ∀ i, Path (z i) (z i))
    (hγ : ∀ i (t : ↥unitInterval), γ i t = F i t)
    (hFnorm : ∀ i (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      (F i t : ℂ) = f (Q i (surfaceBoundaryCoordinate.symm t)) /
        ‖f (Q i (surfaceBoundaryCoordinate.symm t))‖) :
    letI := hfin.fintype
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
      (2 * Real.pi) * ∑ i, (circleWinding (γ i) : ℝ) =
        ∑ i : {x | f x = 0}, (_root_.Orientation.signBasis l.modelOrientation (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis : ℝ) *
          (l.signAt (i : M) (i : M) : ℝ) * ((2 * Real.pi) * (circleWinding (γ' i) : ℝ)) := by
  have hread : ∀ i, ∀ y ∈ surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1,
      boundaryRestriction (surfaceAngularForm f) (Q i y) (fun j => e i y (surfaceBoundaryBasis j)) =
        planarAngularForm (F i (surfaceBoundaryCoordinate y))
          (fun _ => deriv (fun u => (F i u : ℂ)) (surfaceBoundaryCoordinate y)) := by
    intro i y hy
    let t := surfaceBoundaryCoordinate y
    have hyt : surfaceBoundaryCoordinate.symm t = y := surfaceBoundaryCoordinate.symm_apply_apply y
    have hQ := hd i (surfaceBoundaryCoordinate.symm t) (by simpa only [hyt] using hy)
    have hzero : f (Q i (surfaceBoundaryCoordinate.symm t)) ≠ 0 := by
      intro hz
      have hi := hint hz
      have hb := (Q i (surfaceBoundaryCoordinate.symm t)).property
      exact (Set.disjoint_left.mp ((𝓡∂ 2).disjoint_interior_boundary)) hi hb
    have hlocal : ∀ᶠ u in 𝓝 t, (F i u : ℂ) = f (Q i (surfaceBoundaryCoordinate.symm u)) /
        ‖f (Q i (surfaceBoundaryCoordinate.symm u))‖ := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with u hu
      exact hFnorm i u hu
    have h := boundaryParametrization_normalized_angular_readout_at f (Q i) t ((hf _ hzero).of_le (by norm_num))
      (e i (surfaceBoundaryCoordinate.symm t)) hQ
      (F i) ((hF i).differentiable (by norm_num) t) hzero hlocal
    rw [hyt] at h
    exact h
  exact surfaceAngular_boundary_winding_eq_local_windings_offZero o lb hlb f hfcont hf hfin hint
    Q hZ himage hQdisj hinj e hd ho F hF z γ hγ hread

#print axioms surfaceAngular_boundary_normalized_winding_eq_local_windings_offZero
end PLaplaceGenus
