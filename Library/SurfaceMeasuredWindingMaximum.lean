import SurfaceMeasuredWindingGenus
import Proof.SurfaceCriticalCounting

noncomputable section

open AlgebraicTopology Filter Set Topology TauCeti
open scoped ContDiff Manifold BigOperators

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => (𝓡∂ 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- A single smooth admitted trace with no critical point gives the attained
maximum, with exact genus and a characterization of every maximizer. The
winding loops and signed local indices remain those of each trace. -/
theorem Data.measuredWinding_maximum_of_noncritical
    [Fintype (ConnectedComponents (Boundary M))]
    (d : Data M) (o : Manifold.Orientation HS M (Fin 2))
    (e : ConnectedComponents (Boundary M) → C(Circle, Boundary M))
    (he : ∀ i, Function.Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hc : (⋃ i, range (e i)) = univ)
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    {F κ : Type*} [Fintype κ] (solution : F → M → ℝ)
    (critical : F → Finset M) (index : F → M → ℤ)
    (hCritical : ∀ f x, x ∈ critical f ↔ mfderiv HS 𝓘(ℝ,ℝ) (solution f) x = 0)
    (hNeg : ∀ f x, x ∈ critical f → index f x < 0)
    (z : F → κ → Circle) (m : ∀ f i, Path (z f i) (z f i))
    (hWinding : ∀ f, ∃ hCW : FiniteCWType M,
      (∑ i, circleWinding (m f i)) = (∑ x ∈ critical f, index f x) - @eulerChar M _ hCW)
    (f₀ : F) (hSeed : ∀ x, mfderiv HS 𝓘(ℝ,ℝ) (solution f₀) x ≠ 0) :
    let w (f : F) := ∑ i, circleWinding (m f i)
    let g := (surfaceGenus (BoundaryCappedSpace capBoundaryInclusion e) : ℤ)
    let b := (Fintype.card (ConnectedComponents (Boundary M)) : ℤ)
    w f₀ = 2*g+b-2 ∧ (∀ f, w f ≤ w f₀) ∧
      (∀ f, w f = w f₀ ↔ ∀ x, mfderiv HS 𝓘(ℝ,ℝ) (solution f) x ≠ 0) := by
  classical
  intro w g b
  obtain ⟨_,hχ⟩ := d.exists_eulerChar_eq_genus_cappedSurface e he hd hc hl o
  let χ := 2 - 2*g - b
  have hCount (f : F) : w f = -χ - ∑ x ∈ critical f, -index f x := by
    obtain ⟨hCW,hW⟩ := hWinding f
    change w f = _ at hW
    rw [hW, hχ, Finset.sum_neg_distrib]
    change (∑ x ∈ critical f, index f x) - χ =
      -χ - -(∑ x ∈ critical f, index f x)
    ring
  have hEmpty (f : F) : critical f = ∅ ↔ ∀ x, mfderiv HS 𝓘(ℝ,ℝ) (solution f) x ≠ 0 := by
    simp only [Finset.eq_empty_iff_forall_notMem,hCritical]
  obtain ⟨hMax,hUpper,hIff⟩ := exists_winding_maximizer_of_indexCount w χ critical
    (fun f x => -index f x) (fun f x hx => neg_pos.mpr (hNeg f x hx)) hCount f₀ ((hEmpty f₀).2 hSeed)
  refine ⟨hMax.trans ?_,hUpper,fun f => (hIff f).trans (hEmpty f)⟩
  change -(2 - 2*g - b) = 2*g+b-2
  ring

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.measuredWinding_maximum_of_noncritical
