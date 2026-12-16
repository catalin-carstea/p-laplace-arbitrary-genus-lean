import BoundaryCircleCover
import SurfaceBoundaryIntegerIndexOffZero
noncomputable section
open Set TauCeti
open scoped Manifold ContDiff Topology
namespace PLaplaceGenus
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-- The standard circle-component parametrizations, expressed in the actual
Euclidean boundary model, provide all set-theoretic integration data. -/
theorem euclideanBoundaryCircleCover_of_components
    {κ N : Type*} [Fintype κ]
    (e : κ → Circle → N) (hinj : ∀ i, Function.Injective (e i))
    (hdis : Pairwise (fun i j => Disjoint (Set.range (e i)) (Set.range (e j))))
    (hcover : (⋃ i, Set.range (e i)) = Set.univ) :
    let Q : κ → E₁ → N := fun i t => e i (standardBoundaryCircle (surfaceBoundaryCoordinate t))
    let Z : Set N := Set.range (fun i => e i 1)
    Z.Finite ∧ (⋃ i, Q i '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1)) = Zᶜ ∧
      Pairwise (fun i j => Disjoint (Q i '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))
        (Q j '' (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1))) ∧
      (∀ i, InjOn (Q i) (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1)) ∧
      (∀ i, Q i (surfaceBoundaryCoordinate.symm 0) = Q i (surfaceBoundaryCoordinate.symm 1)) := by
  classical
  obtain ⟨hfin, himage, hpair, hinj', hend⟩ := boundaryCircleCover_of_components e hinj hdis hcover
  have himg (i : κ) : (fun t : E₁ => e i (standardBoundaryCircle (surfaceBoundaryCoordinate t))) ''
      (surfaceBoundaryCoordinate ⁻¹' Ioo (0 : ℝ) 1) = (fun t : ℝ => e i (standardBoundaryCircle t)) '' Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨surfaceBoundaryCoordinate t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨surfaceBoundaryCoordinate.symm t, by simpa using ht, by simp⟩
  dsimp only
  refine ⟨hfin, ?_, ?_, ?_, ?_⟩
  · simp_rw [himg]
    exact himage
  · intro i j hij
    rw [himg, himg]
    exact hpair hij
  · intro i x hx y hy hxy
    apply surfaceBoundaryCoordinate.injective
    exact hinj' i hx hy hxy
  · intro i
    simpa using hend i

#print axioms euclideanBoundaryCircleCover_of_components
end PLaplaceGenus
