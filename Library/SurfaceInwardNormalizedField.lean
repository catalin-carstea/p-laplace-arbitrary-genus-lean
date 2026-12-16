import SurfaceBoundaryDefiningFunction
import TauCeti.Geometry.Manifold.Boundary.OutwardExistence
import TauCeti.Geometry.Manifold.VectorField.Normalized

noncomputable section

open Set Bundle
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M]

/-- An outward derivative criterion for a smooth defining function yields
a smooth global inward field with unit derivative throughout an open
neighborhood of the boundary. -/
theorem exists_surfaceInwardNormalizedField {f : M → ℝ}
    (hf : ContMDiff HS 𝓘(ℝ) ∞ f)
    (hneg : ∀ x (v : TangentSpace HS x), TauCeti.IsOutwardPointing (n := 1) x v →
      mvfderiv HS f x v < 0) :
    ∃ (X : ∀ x : M, TangentSpace HS x) (U : Set M),
      ContMDiff HS (𝓡∂ 2).tangent ∞ (T% X) ∧
      IsOpen U ∧ (𝓡∂ 2).boundary M ⊆ U ∧
      (∀ x ∈ U, mvfderiv HS f x (X x) = 1) ∧
      (∀ x, 0 ≤ mvfderiv HS f x (X x)) := by
  obtain ⟨Y, hY⟩ := TauCeti.exists_isOutwardPointingField (M := M) (n := 1)
  have hK : IsCompact ((𝓡∂ 2).boundary M) :=
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  obtain ⟨Z, hZ, _, hZnonpos, ⟨U, hU, hKU, hZU⟩, _⟩ :=
    TauCeti.exists_vectorField_eq_inv_smul_of_mvfderiv_lt_zero hf hY.1 hK
      (fun x hx => hneg x (Y x) (hY.2 x hx))
  refine ⟨-Z, U, hZ.neg_section, hU, hKU, ?_, ?_⟩
  · intro x hx
    obtain ⟨hy, hEq⟩ := hZU x hx
    change mvfderiv HS f x (-Z x) = 1
    rw [map_neg, hEq, map_smul, smul_eq_mul]
    field_simp [hy.ne]
  · intro x
    change 0 ≤ mvfderiv HS f x (-Z x)
    rw [map_neg, neg_nonneg]
    exact hZnonpos x

/-- The actual defining function and its normalized inward vector field
on a neighborhood of the boundary. -/
theorem exists_surfaceBoundaryDefiningFunction_inwardField :
    ∃ (f : M → ℝ) (X : ∀ x : M, TangentSpace HS x) (U : Set M),
      ContMDiff HS 𝓘(ℝ) ∞ f ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 < f x ↔ x ∈ (𝓡∂ 2).interior M) ∧
      ContMDiff HS (𝓡∂ 2).tangent ∞ (T% X) ∧
      IsOpen U ∧ (𝓡∂ 2).boundary M ⊆ U ∧
      (∀ x ∈ U, mvfderiv HS f x (X x) = 1) ∧
      (∀ x, 0 ≤ mvfderiv HS f x (X x)) := by
  obtain ⟨f, hf, hfn, hfi, hneg⟩ := exists_surfaceBoundaryDefiningFunction (M := M)
  obtain ⟨X, U, hX, hU, hBU, hdf, hdfn⟩ := exists_surfaceInwardNormalizedField hf hneg
  exact ⟨f, X, U, hf, hfn, hfi, hX, hU, hBU, hdf, hdfn⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceBoundaryDefiningFunction_inwardField
