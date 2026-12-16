import SurfaceMeasuredWindingMaximum

noncomputable section

set_option maxHeartbeats 4100000
set_option backward.isDefEq.respectTransparency false

open AlgebraicTopology Function Set Topology TauCeti unitInterval
open scoped BigOperators ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "HS" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- Restrict the full measured voltage family to the traces whose
actual measured pair never vanishes. A globally noncritical voltage
attains the Euler and genus maxima in this exact family. -/
theorem Data.exists_measuredAdmissibleMaximum
    [Fintype (ConnectedComponents (Boundary M))]
    (d : Data M) (o : Manifold.Orientation HS M (Fin 2))
    (e : ConnectedComponents (Boundary M) → C(Circle, Boundary M))
    (he : ∀ i, Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hc : (⋃ i, range (e i)) = univ)
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    {F : Type*} (solution : F → M → ℝ)
    (j dt : F → ConnectedComponents (Boundary M) → C(I,ℝ))
    (hAdmitted : ∀ f, (∀ i (t : I), (j f i t,dt f i t) ≠ (0,0)) ↔
      ∀ x ∈ (HS).boundary M, mfderiv HS IR (solution f) x ≠ 0)
    (hCount : ∀ f, (∀ i (t : I), (j f i t,dt f i t) ≠ (0,0)) →
      ∃ (critical : Finset M) (index : M → ℤ) (hCW : FiniteCWType M)
        (z : ConnectedComponents (Boundary M) → Circle) (m : ∀ i, Path (z i) (z i)),
        (∀ x, x ∈ critical ↔ mfderiv HS IR (solution f) x = 0) ∧
        (∀ x ∈ critical, index x < 0) ∧
        (∀ i t, (m i t : ℂ) = Complex.mk (j f i t) (dt f i t) / ‖Complex.mk (j f i t) (dt f i t)‖) ∧
        (∑ i, circleWinding (m i)) = (∑ x ∈ critical, index x) - @eulerChar M _ hCW)
    (f₀ : F) (hSeed : ∀ x, mfderiv HS IR (solution f₀) x ≠ 0) :
    let A := {f : F // ∀ i (t : I), (j f i t,dt f i t) ≠ (0,0)}
    let g := (surfaceGenus (BoundaryCappedSpace capBoundaryInclusion e) : ℤ)
    let b := (Fintype.card (ConnectedComponents (Boundary M)) : ℤ)
    ∃ (hCW : FiniteCWType M) (b₀ : A)
      (z : A → ConnectedComponents (Boundary M) → Circle) (m : ∀ f i, Path (z f i) (z f i)),
      b₀.val = f₀ ∧
      (∀ (f : A) i t, (m f i t : ℂ) = Complex.mk (j f.val i t) (dt f.val i t) /
        ‖Complex.mk (j f.val i t) (dt f.val i t)‖) ∧
      let wind (f : A) := ∑ i, circleWinding (m f i)
      wind b₀ = -@eulerChar M _ hCW ∧ wind b₀ = 2*g+b-2 ∧
      (∀ f, wind f ≤ wind b₀) ∧
      (∀ f, wind f = wind b₀ ↔ ∀ x, mfderiv HS IR (solution f.val) x ≠ 0) := by
  classical
  intro A g b
  let b₀ : A := ⟨f₀,(hAdmitted f₀).mpr (fun x _ => hSeed x)⟩
  choose critical index hFinite z m hCritical hNeg hRead hWinding using
    fun f : A => hCount f.val f.property
  obtain ⟨hMax,hBound,hIff⟩ := d.measuredWinding_maximum_of_noncritical o e he hd hc hl
    (fun f : A => solution f.val) critical index hCritical hNeg z m
    (fun f => ⟨hFinite f,hWinding f⟩) b₀ hSeed
  obtain ⟨hCW,hChi⟩ := d.exists_eulerChar_eq_genus_cappedSurface e he hd hc hl o
  refine ⟨hCW,b₀,z,m,rfl,hRead,?_⟩
  intro wind
  refine ⟨hMax.trans ?_,hMax,hBound,hIff⟩
  rw [hChi]
  change 2*g+b-2 = -(2-2*g-b)
  ring

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_measuredAdmissibleMaximum
