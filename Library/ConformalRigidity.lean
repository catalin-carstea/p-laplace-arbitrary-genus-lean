import ConformalRigidityInterior
import ConformalRigidityBoundary

/-!
# Conformal rigidity (paper `lem:conf`)

An orientation-preserving smooth conformal self-diffeomorphism `Φ` of a connected
compact bordered surface that fixes the boundary pointwise is the identity.

The conformal structure is the determinant-one part `normalizedDensity C` of a
smooth conductivity density `C`, and conformality with orientation is
`SurfaceConductivityDensity.ConformalPullbackEq c Φ C C`.

Proof. Let `S` be the open set of points near which `Φ` is the identity. Boundary
points lie in `S` (`cr_eventuallyEq_id_of_boundary`: in a boundary isothermal
coordinate `Φ - id` is holomorphic on the interior side and vanishes on the boundary
arc), and interior points of the closure of `S` lie in `S`
(`cr_eventuallyEq_id_of_interior`: identity theorem in an interior isothermal
coordinate). So `S` is closed and nonempty, hence everything by connectedness.
-/

universe u

open Set Filter
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

omit [Fintype ι] in
-- `horient` (orientation of the atlas) is kept for the interface shape of the A.1
-- statements; the proof reads `Φ` in one chart at a time and does not need it.
set_option linter.unusedVariables false in
/-- **Conformal rigidity** (`lem:conf`). An orientation-preserving smooth conformal
self-diffeomorphism of a connected compact bordered surface fixing the boundary
pointwise is the identity. -/
theorem conformalRigidity_eq_id [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hconf : SurfaceConductivityDensity.ConformalPullbackEq c Φ C C) :
    (Φ : M → M) = id := by
  have hΦ1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ := Φ.contMDiff.of_le (by simp)
  have hsrc : ∀ x, ∃ i, x ∈ (c i).innerSource := fun x => by
    have hx : x ∈ ⋃ i, (c i).innerSource := hcover ▸ mem_univ x
    exact mem_iUnion.1 hx
  have hbdry : ∀ x ∈ (𝓡∂ 2).boundary M, (Φ : M → M) =ᶠ[𝓝 x] id := fun x hxB => by
    obtain ⟨i, hi⟩ := hsrc x
    exact cr_eventuallyEq_id_of_boundary C hC hc hΦ1 hconf hfix hi hxB
  let S : Set M := {x | (Φ : M → M) =ᶠ[𝓝 x] id}
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hfixS : closure S ⊆ {x | Φ x = x} :=
    closure_minimal (fun x hx => hx.eq_of_nhds) (isClosed_eq Φ.continuous continuous_id)
  have hSc : IsClosed S := by
    refine closure_subset_iff_isClosed.1 fun x hx => ?_
    by_cases hxB : x ∈ (𝓡∂ 2).boundary M
    · exact hbdry x hxB
    · have hint : x ∈ (𝓡∂ 2).interior M := by
        rw [← (𝓡∂ 2).compl_boundary]; exact hxB
      obtain ⟨i, hi⟩ := hsrc x
      refine cr_eventuallyEq_id_of_interior C hC hc hΦ1 hconf
        ((c i).innerSource_subset_source hi) hint (hfixS hx) fun U hU => ?_
      obtain ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.1 hx U hU
      exact ⟨y, hyU, hyS⟩
  obtain ⟨x₀, hx₀⟩ := hbd
  have hSu : S = univ :=
    (isClopen_iff.1 ⟨hSc, hSo⟩).resolve_left (nonempty_iff_ne_empty.1 ⟨x₀, hbdry x₀ hx₀⟩)
  funext x
  have hx : x ∈ S := hSu ▸ mem_univ x
  exact hx.eq_of_nhds

end PLaplaceGenus

#print axioms PLaplaceGenus.conformalRigidity_eq_id
